#!/usr/bin/env node
// Independent replay of the pinned P13 certificate tables. No dependencies.
function audit(s) {
  "use strict";
  const pr=s["LiteralP13Presentation.lean"], data=s["LiteralP13HodgeData.lean"], rep=s["LiteralP13HodgeReplay.lean"], cert=s["LiteralP13HodgeCertificate.lean"];
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const arr=x=>[...x.matchAll(/-?\d+/g)].map(m=>Number(m[0]));
  const word=x=>[...x.matchAll(/\((\d+),\s*(true|false)\)/g)].map(m=>(Number(m[1])+1)*(m[2]==="true"?1:-1));
  const reduce=a=>{let r=[];for(const x of a){if(r.length&&r[r.length-1]===-x)r.pop();else r.push(x);}return r};
  const inverse=a=>a.slice().reverse().map(x=>-x);
  const key=a=>reduce(a).join(",");
  const eq=(a,b)=>key(a)===key(b);
  const rel=[...pr.matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\[[^\]]*\])/gm)].filter(m=>m[2].includes("true")||m[2].includes("false")).map(m=>[Number(m[1]),word(m[2])]);
  assert(rel.length===13&&rel.every(([i],j)=>i===j),"relators");
  const R=rel.map(x=>x[1]);
  const grabWords=(prefix,n)=>{let blocks=[...rep.matchAll(new RegExp("^private def "+prefix+"(Chunk\\\\d+|Final) :[^\\n]*\\n\\s*fun i ↦ \\(\\[(.*?)\\] : List \\(FreeGroup P13Generator\\)\\)\\.get i","gm"))]; // source regex uses literal newlines and lists
    return blocks;};
  // Individual chunk declarations are one line of literal word data.
  function words(prefix,n){
    const lines=rep.split("\n"),out=[];
    for(let i=0;i<lines.length;i++)if(new RegExp("^private def "+prefix+"(?:Chunk\\d+|Final) :").test(lines[i])){for(const m of lines[i+1].matchAll(/word (\[[^\]]*\])/g))out.push(word(m[1]));}
    assert(out.length===n,prefix+" count "+out.length);return out;
  }
  const support=words("supportFreeWord",22), cls=words("productClassFreeWord",293);
  assert(cls[201].length===0,"identity class");
  const pc=Array.from({length:22},()=>[]);
  for(const m of rep.matchAll(/^private def productClassIndexRow(\d+)(Chunk\d+|Final) :[^\n]*\n\s*fun i ↦ \(\[([^\]]*)\]/gm))pc[Number(m[1])].push(...arr(m[3]));
  assert(pc.every(row=>row.length===22&&row.every(c=>c>=0&&c<293)),"product map");
  const q=Array.from({length:102},()=>[]);
  for(const m of data.matchAll(/^def qNumeratorRow(\d+) :[^\n]*\n((?:\s*\|\s*\d+\s*=> integerBlock[^\n]+\n){6})/gm)){
    const i=Number(m[1]);for(const a of m[2].matchAll(/\|\s*(\d+)\s*=> integerBlock (\[[^\]]*\])/g))q[i][Number(a[1])]=arr(a[2]);
  }
  assert(q.every(row=>row.length===6&&row.every(r=>r.length===22)),"Q dimensions");
  const b=Array.from({length:13},()=>[]);
  const bs=rep.slice(rep.indexOf("def boundaryNumerator :"));
  for(const m of bs.matchAll(/^\s*\|\s*(\d+),\s*(\d+)\s*=> fun i ↦ (\[[^\]]*\])\.get i/gm))b[Number(m[1])][Number(m[2])]=arr(m[3]);
  assert(b.every(row=>row.length===6&&row.every(r=>r.length===22)),"B dimensions");
  // Independently check all normal-closure words, directly in the free group.
  const atomLists=new Map();
  for(const m of rep.matchAll(/^def reduction(\d+)Chunk(\d+)Atoms :[^\n]*\n\s*(\[[\s\S]*?\])\s*\n\s*\ndef reduction\1Chunk\2Word/gm)){
    const id=Number(m[1]),chunk=Number(m[2]),atoms=[...m[3].matchAll(/\{\s*conjugator := (\[[^\]]*\]),\s*relatorIndex := (\d+),\s*inverted := (true|false)\s*\}/g)].map(a=>({c:word(a[1]),r:Number(a[2]),i:a[3]==="true"}));
    assert(atoms.length>0,"empty atoms");atomLists.set(id+":"+chunk,atoms);
  }
  const chunkWords=new Map();
  for(const m of rep.matchAll(/^def reduction(\d+)Chunk(\d+)Word :[^\n]*\n\s*word (\[[^\]]*\])/gm))chunkWords.set(m[1]+":"+m[2],word(m[3]));
  assert(atomLists.size===448&&chunkWords.size===448,"chunk count "+atomLists.size+"/"+chunkWords.size);
  let atomCount=0,negativeAtom=null;
  const groups=new Map();
  for(const [id,atoms] of atomLists){
    const flatten=atoms.flatMap(a=>[...a.c,...(a.i?inverse(R[a.r]):R[a.r]),...inverse(a.c)]);
    assert(eq(flatten,chunkWords.get(id)),"chunk "+id);
    if(!negativeAtom&&atoms.length){const copy=atoms.map(a=>({...a}));copy[0].i=!copy[0].i;const bad=copy.flatMap(a=>[...a.c,...(a.i?inverse(R[a.r]):R[a.r]),...inverse(a.c)]);assert(!eq(bad,chunkWords.get(id)),"mutated relator inversion accepted");negativeAtom=id;}
    atomCount+=atoms.length;
    const [red,chunk]=id.split(":").map(Number);if(!groups.has(red))groups.set(red,[]);groups.get(red).push({chunk,w:reduce(flatten),cost:atoms.length});
  }
  const edges=new Map(), allReductions=[];
  const add=(a,b,c)=>{const ka=key(a),kb=key(b);if(!edges.has(ka))edges.set(ka,new Map());const m=edges.get(ka);m.set(kb,Math.min(m.get(kb)??Infinity,c))};
  for(const m of rep.matchAll(/^theorem reduction(\d+) :\s*\n\s*p13Word \(word (\[[^\]]*\])\) = p13Word \(word (\[[^\]]*\])\) := by/gm)){
    const id=Number(m[1]),a=word(m[2]),b=word(m[3]),parts=groups.get(id).sort((x,y)=>x.chunk-y.chunk);
    assert(parts.every((p,i)=>p.chunk===i),"chunk sequence "+id);
    assert(eq(parts.flatMap(p=>p.w),[...a,...inverse(b)]),"reduction "+id);
    const cost=parts.reduce((n,p)=>n+p.cost,0);add(a,b,cost);add(b,a,cost);allReductions.push({a,b,cost,id});
  }
  assert(allReductions.length===144,"reductions count");
  function distance(a,b){
    const ka=key(a),kb=key(b);if(ka===kb)return 0;
    const ds=new Map([[ka,0]]),seen=new Set();
    for(;;){let u=null,v=Infinity;for(const [k,d] of ds)if(!seen.has(k)&&d<v){u=k;v=d;}if(u===null)return Infinity;if(u===kb)return v;seen.add(u);for(const [k,w] of edges.get(u)||[])if(v+w<(ds.get(k)??Infinity))ds.set(k,v+w);}
  }
  const area=Array.from({length:22},()=>Array(22).fill(0));let nontrivial=0;
  for(let i=0;i<22;i++)for(let j=0;j<22;j++){
    const d=distance([...inverse(support[i]),...support[j]],cls[pc[i][j]]);
    assert(Number.isFinite(d),"unproved support pair "+i+","+j);area[i][j]=d;if(d)nontrivial++;
  }
  // Independently reconstruct Fox rows. Each signed word contributes its prefix;
  // a negative letter contributes minus the prefix including that letter.
  // Compare by signed matching, using checked word equalities and contextual
  // versions whose equal common prefix/suffix cancel in the free group.
  function distContext(a,b) {
    let d=distance(a,b);if(d===0)return 0;
    const aa=reduce(a),bb=reduce(b);
    for(let p=0;p<=Math.min(aa.length,bb.length);p++){
      if(p>0&&aa[p-1]!==bb[p-1])break;
      for(let t=0;t<=Math.min(aa.length-p,bb.length-p);t++){
        if(t>0&&aa[aa.length-t]!==bb[bb.length-t])break;
        d=Math.min(d,distance(aa.slice(p,aa.length-t),bb.slice(p,bb.length-t)));
      }
    }
    // An equality u=v implies u^-1=v^-1.
    d=Math.min(d,distance(inverse(a),inverse(b)));
    return d;
  }
  const foxArea=Array.from({length:13},()=>Array(6).fill(0));let foxPassed=0,foxFailures=[];
  function match(plus,minus) {
    if(plus.length!==minus.length)return Infinity;
    let best=Infinity;
    function go(i,used,sum){if(sum>=best)return;if(i===plus.length){best=sum;return;}for(let j=0;j<minus.length;j++)if(!(used&(1<<j))){const d=distContext(plus[i],minus[j]);if(Number.isFinite(d))go(i+1,used|(1<<j),sum+d);}}
    go(0,0,0);return best;
  }
  for(let r=0;r<13;r++){
    let prefix=[],terms=Array.from({length:6},()=>({p:[],m:[]}));
    for(const x of R[r]){const i=Math.abs(x)-1;if(x>0)terms[i].p.push(prefix.slice());prefix=reduce([...prefix,x]);if(x<0)terms[i].m.push(prefix.slice());}
    for(let i=0;i<6;i++){
      const plus=terms[i].p.slice(),minus=terms[i].m.slice();
      for(let j=0;j<22;j++){const c=b[r][i][j];for(let k=0;k<Math.abs(c);k++)(c>0?minus:plus).push(support[j]);}
      const d=match(plus,minus);if(Number.isFinite(d)){foxPassed++;foxArea[r][i]=d;}else foxFailures.push({r,i,plus,minus});
    }
  }
  const n=10000000000000000n,c0=n/250n;
  const D=Array.from({length:6},(_,i)=>Array.from({length:22},(_,j)=>j===i+6?1:j===12?-1:0));
  const residual=Array.from({length:6},()=>Array.from({length:6},()=>Array(293).fill(0n)));
  const expected=Array.from({length:6},()=>Array(6).fill(0n));
  const tab=cert.slice(cert.indexOf("private def residualBlockL1Numerator"),cert.indexOf("private theorem residual_block_natAbs"));
  for(const m of tab.matchAll(/\|\s*(\d+),\s*(\d+)\s*=>\s*(\d+)/g))expected[Number(m[1])][Number(m[2])]=BigInt(m[3]);
  const Q=q.map(row=>row.map(a=>a.map(BigInt))),B=b.map(row=>row.map(a=>a.map(BigInt))),A=D.map(a=>a.map(BigInt));
  let weightedRows=Array(6).fill(0n),weightedCols=Array(6).fill(0n);
  const abs=x=>x<0n?-x:x;
  for(let i=0;i<6;i++)for(let k=0;k<6;k++){
    const rr=residual[i][k];rr[201]=i===k?-c0:0n;
    let weighted=0n;
    for(let a=0;a<22;a++)for(let z=0;z<22;z++){
      let h=A[i][a]*A[k][z],g=0n;
      for(let r=0;r<13;r++)h+=B[r][i][a]*B[r][k][z];
      for(let r=0;r<102;r++)g+=Q[r][i][a]*Q[r][k][z];
      const v=h*n-g;rr[pc[a][z]]+=v;weighted+=abs(v)*BigInt(area[a][z]);
    }
    const sum=rr.reduce((a,z)=>a+abs(z),0n);assert(sum===expected[i][k],"residual block "+i+","+k+" "+sum+" vs "+expected[i][k]);
    weightedRows[i]+=weighted;weightedCols[k]+=weighted;
  }
  const row=expected.map(a=>a.reduce((x,y)=>x+y,0n)),col=Array.from({length:6},(_,k)=>expected.reduce((x,a)=>x+a[k],0n));
  const max=a=>a.reduce((x,y)=>x>y?x:y,0n);const rmax=max([...row,...col]),gap=c0-rmax;
  assert(gap>0n&&rmax===11670886519714n,"gap");
  // Safe rational rounded-down constants: k_rot=21/1000 and k_base=4/1000.
  // Stronger exact spectral theorem: k_rot^2<=gap/6.
  assert(6n*21n*21n*n<=gap*1000000n,"rot gap");
  // Orthogonality bound: k_base=1/sqrt(1/k_rot^2 +4(1+2/k_rot)^2).
  const affineDen=1000n*1000n+4n*2021n*2021n;
  assert(4n*4n*affineDen<=21n*21n*1000000n,"affine gap");
  // Test controls: mutate a Gram coefficient then recompute its affected block (0,0).
  const raw=Q[0][0][0];Q[0][0][0]=raw+100000000n;
  const mutated=residual[0][0].slice();
  for(let a=0;a<22;a++)for(let z=0;z<22;z++)if(a===0||z===0){
    const olda=a===0?raw:Q[0][0][a],oldz=z===0?raw:Q[0][0][z];
    mutated[pc[a][z]]-=Q[0][0][a]*Q[0][0][z]-olda*oldz;
  }
  assert(mutated.reduce((a,z)=>a+abs(z),0n)!==expected[0][0],"mutated gram factor accepted");
  // All 78 Fox entries must replay before deriving a uniform perturbation bound.
  assert(foxPassed===78,"Fox boundary incomplete");
  const schur=a=>[Math.max(...a.map(r=>r.reduce((x,y)=>x+y,0))),Math.max(...Array.from({length:6},(_,i)=>a.reduce((t,r)=>t+r[i],0)))];
  const [bRow,bCol]=schur(b.map(r=>r.map(a=>a.reduce((t,v)=>t+Math.abs(v),0))));
  const [fRow,fCol]=schur(foxArea);
  const weightedMax=max([...weightedRows,...weightedCols]);
  // Product constant <94.1 and cross term <180.7 => C=275.
  assert(10n*weightedMax<941n*n,"product defect bound");
  assert(4n*BigInt(bRow*bCol*fRow*fCol)*100n<1807n*1807n,"Fox cross bound");
  const C=275n;
  assert(gap*100000n>(C+8n)*n,"positive split at epsilon=1e-5");
  assert(6n*217n*217n*n<=gap*100000000n,"rotation 0.0217");
  assert(52n*52n*(10000n*10000n+4n*20217n*20217n)<=217n*217n*100000000n,"affine 0.0052");
  const gm=Number(gap)/Number(n),krot=Math.sqrt(gm/6),kbase=1/Math.sqrt(1/krot**2+4*(1+2/krot)**2);
  const bands=[1e-6,1e-5].map(epsilon=>{const g=gm-275*epsilon,beta=Math.sqrt(13)*epsilon,d=Math.sqrt(g*g-4*beta*beta),low=2*beta*beta/(g+d),high=(g+d)/2;return {epsilon,g,beta,low,high,low_band_generator_displacement:Math.sqrt(low)};});
  return {status:"EXACT_P13_ARITHMETIC_AND_WORD_REPLAY_PASS",relators:13,gram_entries:102*6*22,residual_coefficients:6*6*293,residual_blocks:36,free_group_chunks:chunkWords.size,normal_closure_reductions:allReductions.length,relator_atoms:atomCount,support_pairs:484,nontrivial_support_pairs:nontrivial,max_product_area:Math.max(...area.flat()),fox_entries_passed:foxPassed,fox_entries_total:78,fox_failures:foxFailures,fox_area:foxArea,product_area:area,weighted_product_defect_numerator:max([...weightedRows,...weightedCols]).toString(),residual_bound_numerator:rmax.toString(),gap_numerator:gap.toString(),denominator:n.toString(),row_sums:row.map(String),column_sums:col.map(String),gap:gm,k_rot_spectral:krot,k_base_orthogonal:kbase,certified_rational_lower_bounds:{rotation:"217/10000",affine:"52/10000"},fox_schur:{coordinate_row:bRow,coordinate_column:bCol,difference_area_row:fRow,difference_area_column:fCol},robust_p13:{coefficient:275,uniform_relator_defect_max:0.00001,bands},negative_controls:["inverted relator atom rejected","perturbed Gram entry rejected"],inverted_atom_control:negativeAtom};
}
if (typeof module !== 'undefined' && require.main === module) {
  const fs=require('fs'),path=require('path');
  const root=process.argv[2]||'.';
  const dir=path.join(root,'GroupApproximation','Sofic');
  const names=["LiteralP13Presentation.lean","LiteralP13HodgeData.lean","LiteralP13HodgeReplay.lean","LiteralP13HodgeCertificate.lean"];
  const source=Object.fromEntries(names.map(n=>[n,fs.readFileSync(path.join(dir,n),'utf8')]));
  console.log(JSON.stringify(audit(source),null,2));
}
