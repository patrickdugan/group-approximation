"use strict";
// GA11: original signed alphabet x,y,z,v1,v2,v3 = +/-1..6.
const assert=(x,m)=>{if(!x)throw Error(m)};
const inv=w=>w.slice().reverse().map(x=>-x);
const red=w=>{const a=[];for(const x of w){if(a.length&&a.at(-1)===-x)a.pop();else a.push(x)}return a};
const eq=(a,b)=>red(a).join(",")===red(b).join(",");
const rot=w=>[...w].map(c=>{const k="xyz".indexOf(c.toLowerCase())+1;assert(k>0,"rotation alphabet");return c===c.toLowerCase()?k:-k});
const encode=w=>w.map(x=>x>0?x-1:8-x);
const decode=w=>w.map(x=>x<9?x+1:8-x);
const dir="GroupApproximation/Sofic/";
const config={S123:[0,4],S132:[1,2],S213:[2,2],S231:[3,1],S312:[4,4],S321:[5,4],O12_13:[6,1],O12_32:[7,1],O13_23:[8,1],O21_23:[9,3],O21_31:[10,3],O31_32:[11,3],Torsion:[12,13]};
const rotRels=["xxx","yyy","zz","xzxzxz","yzyzyz","XzxyXzxy","YzyxYzyx","xyxyxyxyxyxy"].map(rot);
const comm=(a,b)=>[a,b,-a,-b];
const action=[[[6],[4],[5]],[[4],[-5,6],[4,-5]],[[5,-6],[4,-6],[-6]]];
const base=rotRels.concat([comm(4,5),comm(4,6),comm(5,6)]);
for(let g=1;g<=3;g++)for(let v=4;v<=6;v++)base.push([g,v,-g,...inv(action[g-1][v-4])]);
const atom=(i,n,h)=>[i,n,red(h)];
const atomWord=([i,n,h])=>[...h,...(n?inv(base[i]):base[i]),...inv(h)];
const inversePath=ps=>ps.slice().reverse().map(([i,n,h])=>[i,!n,h]);
const ctx=(ps,p)=>ps.map(([i,n,h])=>atom(i,n,[...p,...h]));
function verify(u,v,ps,cost){
  assert(ps.length===cost,"cost mismatch "+ps.length+" vs "+cost);
  assert(ps.every(([i,n,h])=>i>=0&&i<20&&typeof n==="boolean"&&h.every(x=>Math.abs(x)>=1&&Math.abs(x)<=6)),"atom range");
  assert(eq(ps.flatMap(atomWord),[...u,...inv(v)]),"word identity "+u+" -> "+v);
}
function inputs(get,g3){
  const p13=get(dir+"LiteralP13Presentation.lean"),q=get(dir+"LiteralBaseP13RotationQuotient.lean");
  const P=[...p13.matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\[[^\]]*\])/gm)].filter(m=>/true|false/.test(m[2])).map(m=>[+m[1],[...m[2].matchAll(/\((\d+),\s*(true|false)\)/g)].map(z=>(+z[1]+1)*(z[2]==="true"?1:-1))]);
  assert(P.length===13&&P.every(([i],j)=>i===j),"P13 roster");
  const im=[...q.matchAll(/^private def e(\d\d)Word :[^\n]*\n\s*word \(rotationSignedWord "([xXyYzZ]+)"\)/gm)].map(m=>({name:m[1],word:m[2]}));
  assert(im.map(x=>x.name).join(",")==="12,13,21,23,31,32","shear order");
  assert(JSON.stringify(im)===JSON.stringify(g3.rotation.shears.map(x=>({name:x.name,word:x.word}))),"shear source binding");
  const images=im.map(x=>rot(x.word)).concat([[4],[5],[6]]);
  const expand=w=>red(w.flatMap(x=>x>0?images[x-1]:inv(images[-x-1])));
  const src=get(dir+"LiteralNonMFPresentation.lean").replace(/\s+/g,"");
  const names=["XCube","YCube","ZSq","XZCube","YZCube","XInvZXY","YInvZYX","XYSix","V12","V13","V23","XV1","XV2","XV3","YV1","YV2","YV3","ZV1","ZV2","ZV3"].map(x=>"baseRel"+x);
  assert(src.includes(("def baseRelatorList : List (FreeGroup BaseGenerator) := ["+names.join(",")+"]").replace(/\s+/g,"")),"base list binding");
  return {P,im,images,expand,sub:P.map(x=>expand(x[1]))};
}
function tracePaths(names){return names.flatMap(n=>Array.from({length:config[n][1]},(_,j)=>dir+"LiteralBaseP13RotationReplay/"+n+"Trace"+(j+1)+".lean"))}
function rotations(get,g3,I,names,prior={}){
  const done={...prior},active=new Set(),refs=Object.fromEntries(Object.keys(config).map(n=>[n.toLowerCase()+"Image_eq_one",n]));
  for(const [n,d] of Object.entries(prior)){assert(eq(d.word,I.sub[config[n][0]]),"prior word");verify(d.word,[],d.atoms,d.cost)}
  function visit(n){
    if(done[n])return done[n];
    assert(!active.has(n)&&config[n],"cyclic consequence "+n);active.add(n);
    const [i,k]=config[n];let state=I.sub[i],ps=[],direct=0,derived=0;
    for(let f=1;f<=k;f++){
      const source=get(dir+"LiteralBaseP13RotationReplay/"+n+"Trace"+f+".lean");
      const hdr=source.match(/theorem \w+Trace\d+ :\s*rotationWord \(word \(rotationSignedWord "([xXyYzZ]*)"\)\) =\s*rotationWord \(word \(rotationSignedWord "([xXyYzZ]*)"\)\) := by/);
      assert(hdr&&eq(rot(hdr[1]),I.sub[i]),"trace header "+n);
      const steps=[...source.matchAll(/rotation(Step|ConsequenceStep) "([xXyYzZ]*)" "([xXyYzZ]*)" "([xXyYzZ]*)"\s+(?:(\d+) (true|false)|"([xXyYzZ]*)" (true|false)\s*\(hrelation := (\w+)\))/g)];
      assert(steps.length&&steps.length===[...source.matchAll(/rotation(?:Step|ConsequenceStep) "/g)].length,"trace parser");
      for(const m of steps){
        const a=rot(m[2]),b=rot(m[3]),h=rot(m[4]);assert(eq(a,state),"trace continuity");
        let w;
        if(m[1]==="Step"){assert(+m[5]<8,"rotation index");w=[atom(+m[5],m[6]==="true",h)];direct++}
        else{const d=visit(refs[m[9]]);assert(eq(rot(m[7]),d.word),"derived word");w=ctx(m[8]==="true"?inversePath(d.atoms):d.atoms,h);derived++}
        verify(a,b,w,w.length);ps.push(...w);state=red(b);
      }
      assert(eq(state,rot(hdr[2])),"trace endpoint");
    }
    assert(state.length===0,"trace did not close");
    const want=g3.rotation.traces.find(t=>t.name===n);
    assert(direct===want.direct&&derived===want.derived,"trace step counts");
    verify(I.sub[i],[],ps,want.area);active.delete(n);
    return done[n]={word:I.sub[i],atoms:ps,cost:want.area,direct,derived};
  }
  names.forEach(visit);return done;
}
function shears(I,g4){
  const signedSwap=(a,b,p)=>{
    for(let i=8;i<=10;i++)for(const neg of [false,true]){
      const w=neg?inv(base[i]):base[i];
      for(let j=0;j<w.length;j++){
        const z=atom(i,neg,inv(w.slice(0,j)));
        if(eq(atomWord(z),[a,b,-a,-b]))return ctx([z],p)[0];
      }
    }
    throw Error("missing signed swap");
  };
  const paths=[],table=[];
  for(let i=0;i<6;i++)for(const sign of [1,-1])for(let v=4;v<=6;v++)for(const vs of [1,-1]){
    const t=v*vs,[target,source]=I.im[i].name.split("").map(Number);
    const rhs=v-3===source?[(target+3)*sign*vs,t]:[t];
    const original=sign>0?I.images[i]:inv(I.images[i]),w0=[...original,t,...inv(original)];
    let ps=[],w=w0.slice(),p=0;const expanded=[];
    for(const g of original){
      if(g>0){expanded.push(g);p++;continue}
      const n=-g,k=n===3?1:2,rep=Array(k).fill(n);
      ps.push(atom(n-1,true,w.slice(0,p)));w.splice(p,1,...rep);expanded.push(...rep);p+=k;
    }
    p=expanded.length+1;
    for(const g of inv(original)){
      if(g<0){p++;continue}
      const k=g===3?1:2,rep=Array(k).fill(-g);
      ps.push(atom(g-1,false,w.slice(0,p)));w.splice(p,1,...rep);p+=k;
    }
    assert(eq(w,[...expanded,t,...inv(expanded)]),"inverse expansion");verify(w0,w,ps,ps.length);
    let cur=[t];
    for(let j=expanded.length-1;j>=0;j--){
      const g=expanded[j],prefix=expanded.slice(0,j);let b=[];
      const before=[...prefix,g,...cur,-g,...inv(prefix)],start=ps.length;
      for(const x of cur){
        const n=Math.abs(x),B=action[g-1][n-4],A=[g,n,-g],k=11+3*(g-1)+n-4;
        ps.push(atom(k,x<0,[...prefix,...b,...(x<0?inv(A):[])]));b.push(...(x<0?inv(B):B));
      }
      cur=red(b);verify(before,[...prefix,...cur,...inv(prefix)],ps.slice(start),ps.length-start);
    }
    for(let j=1;j<cur.length;j++){let k=j;while(k>0&&Math.abs(cur[k-1])>Math.abs(cur[k])){
      ps.push(signedSwap(cur[k-1],cur[k],cur.slice(0,k-1)));[cur[k-1],cur[k]]=[cur[k],cur[k-1]];k--;
    }}
    cur=red(cur);assert(eq(cur,rhs.slice().sort((a,b)=>Math.abs(a)-Math.abs(b))),"shear target");
    if(rhs.length===2&&Math.abs(rhs[0])>Math.abs(rhs[1])){ps.push(signedSwap(cur[0],cur[1],[]));cur=rhs.slice()}
    assert(eq(cur,rhs),"target first");
    const row=g4.results.covariance.actions.find(a=>a.shear===I.im[i].name&&a.sign===sign&&a.translation===(v-3)*vs);
    assert(row,"missing signed cost");
    const budget=row.cost+(rhs.length===2&&target>source?1:0);verify(w0,rhs,ps,budget);
    const s=(i+1)*sign,x=(v+3)*vs,ar=[s,x,-s,...inv(rhs.map(y=>(Math.abs(y)+3)*Math.sign(y)))];
    verify(I.expand(ar),[],ps,budget);table.push({word:encode(ar),cost:budget});paths.push(ps);
  }
  assert(paths.length===72,"shear roster");return {table,paths};
}
function finish(I,R,S){
  const paths=[],table=[];
  for(const n of Object.keys(config)){const d=R[n],i=config[n][0];verify(I.sub[i],[],d.atoms,d.cost);table.push({word:encode(I.P[i][1]),cost:d.cost});paths.push(d.atoms)}
  for(let i=7;i<=9;i++)for(let j=i+1;j<=9;j++){table.push({word:encode(comm(i,j)),cost:1});paths.push([atom(8+paths.length-13,false,[])])}
  table.push(...S.table);paths.push(...S.paths);assert(table.length===88&&paths.length===88,"primitive roster");
  for(let i=0;i<88;i++)verify(I.expand(decode(table[i].word)),[],paths[i],table[i].cost);
  const rsum=k=>Object.values(R).reduce((a,b)=>a+b[k],0);
  assert(rsum("direct")===454&&rsum("derived")===12&&rsum("cost")===893,"rotation totals");
  let rejected=0;
  const u=I.expand(decode(table[0].word));
  for(const bad of [paths[0].slice(1),paths[0].map((a,i)=>i===0?[a[0],!a[1],a[2]]:a)]){try{verify(u,[],bad,table[0].cost)}catch(e){rejected++}}
  assert(rejected===2,"mutation gate");
  const data={base:base.map(w=>({word:encode(w),cost:1})),images:I.images.concat(I.images.map(inv)).map(encode),table,
    proofs:paths.map(ps=>ps.map(([rel,negative,h])=>({rel,negative,conjugator:encode(h)})))};
  return {data,receipt:{status:"PASS_PRIMITIVE_FREE_WORD_EXPORT",original_relators:20,primitive_relators:88,rotation_relators:13,translation_commutators:3,signed_shears:72,direct:454,derived:12,rotation_atoms:893,shear_atoms:paths.slice(16).reduce((a,b)=>a+b.length,0),total_atoms:paths.reduce((a,b)=>a+b.length,0),max_atoms:Math.max(...paths.map(x=>x.length)),negative_controls:rejected}};
}
const list=xs=>"["+xs.join(", ")+"]",word=w=>list(w.map(String)),rel=r=>"⟨"+word(r.word)+", "+r.cost+"⟩",al=a=>"⟨"+a.rel+", "+a.negative+", "+word(a.conjugator)+"⟩";
function tableSource(d){return ["import GA10.PathKernel","namespace GA10.Table","open GA10.Path","def relators : Array Relator := #[",d.table.map(rel).join(",\n"),"]","theorem tableSize : relators.size = 88 := by decide +kernel","theorem tableOK : relators.toList.all relatorOK = true := by decide +kernel","end GA10.Table","#audit_closed_axioms GA10.Table.tableSize","#audit_closed_axioms GA10.Table.tableOK"].join("\n")+"\n"}
function dataSource(d){return ["import GA10.Table","namespace GA11.Data","open GA09.Gram GA10.Path","set_option maxRecDepth 100000","set_option maxHeartbeats 0","def original : Array Relator := #[",d.base.map(rel).join(",\n"),"]","def images : Array Word := #"+list(d.images.map(word)),"def proofs : Array (List Atom) := #[",d.proofs.map(ps=>list(ps.map(al))).join(",\n"),"]","end GA11.Data"].join("\n")+"\n"}
if(typeof module!=="undefined")module.exports={config,inputs,tracePaths,rotations,shears,finish,tableSource,dataSource};
if(typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),path=require("path"),crypto=require("crypto"),cp=require("child_process");
 const root=process.argv[2]||".",dest=process.argv[3],get=p=>fs.readFileSync(path.join(root,p),"utf8");
 const g3=JSON.parse(get("notes/ga-03/manifest.json")),g4=JSON.parse(get("notes/ga-04/manifest.json"));
 for(const b of g3.source_blobs)assert(cp.execFileSync("git",["-C",root,"hash-object",b.path],{encoding:"utf8"}).trim()===b.sha,"source drift "+b.path);
 const I=inputs(get,g3),R=rotations(get,g3,I,Object.keys(config)),S=shears(I,g4),a=finish(I,R,S);
 const t=tableSource(a.data),d=dataSource(a.data),sha=x=>crypto.createHash("sha256").update(x).digest("hex");
 assert(sha(t)===JSON.parse(get("notes/ga-10/final-export-receipt.json")).files["Table.lean"],"actual GA10 table mismatch");
 require("assert").deepStrictEqual(a.receipt,JSON.parse(get("notes/ga-11/primitive-receipt.json")));
 assert(d===get("notes/ga-11/PrimitiveData.lean")&&t===get("notes/ga-11/PrimitiveTable.lean"),"committed data drift");
 fs.mkdirSync(path.join(dest,"GA10"),{recursive:true});fs.mkdirSync(path.join(dest,"GA11"),{recursive:true});
 fs.writeFileSync(path.join(dest,"GA10/Table.lean"),t);fs.writeFileSync(path.join(dest,"GA11/Data.lean"),d);
 console.log(JSON.stringify({...a.receipt,table_sha256:sha(t),data_sha256:sha(d)},null,2));
}
