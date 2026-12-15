"use strict";
// Independent exact finite signed-permutation controls for the scaled SOS
// identity. These tests do not certify the Lean source or the group relators.
function controls(factor) {
  const assert=(p,m)=>{if(!p)throw Error(m)};
  const D=1000000n,D2=D*D,DEN=5n*D2;
  const {support,rows}=factor,N=support.length,R=rows.length;
  assert(N===241&&R===161&&factor.denominator===Number(D),"shape");
  const inv=a=>(a+9)%18,red=w=>{let a=[];for(const s of w){if(a.length&&inv(s)===a.at(-1))a.pop();else a.push(s)}return a;};
  const inverse=w=>w.slice().reverse().map(inv);
  const cols=Array.from({length:N},(_,i)=>rows.map(r=>BigInt(r[i])));
  const dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0n);
  const G=Array.from({length:N},()=>Array(N).fill(0n));
  for(let i=0;i<N;i++)for(let j=i;j<N;j++)G[i][j]=G[j][i]=dot(cols[i],cols[j]);
  const terms=[];
  for(let i=0;i<N;i++)for(let j=0;j<N;j++)
    terms.push([red(inverse(support[i]).concat(support[j])),-5n*G[i][j]]);
  terms.push([[],324n*DEN-18n*D2]);
  for(let i=0;i<18;i++)terms.push([[i],-36n*DEN+D2]);
  for(let i=0;i<18;i++)for(let j=0;j<18;j++)terms.push([red([i,j]),DEN]);
  assert(terms.length===58424,"terms");
  let state=131313;
  const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
  const results=[];
  for(let trial=0;trial<8;trial++){
    const n=2+trial,zero=()=>Array(n).fill(0n);
    const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),mul=(k,a)=>a.map(v=>k*v);
    const generators=[];
    for(let i=0;i<9;i++){
      const p=Array.from({length:n},(_,i)=>i);
      for(let j=n-1;j>0;j--){const k=rand(j+1);[p[j],p[k]]=[p[k],p[j]];}
      generators.push([p,p.map(()=>rand(2)?1n:-1n)]);
    }
    for(let i=0;i<9;i++){
      const [p,s]=generators[i],q=Array(n),t=Array(n);
      for(let j=0;j<n;j++){q[p[j]]=j;t[p[j]]=s[j];}
      generators.push([q,t]);
    }
    const apply=(i,x)=>generators[i][0].map((p,j)=>generators[i][1][j]*x[p]);
    const x=Array.from({length:n},()=>BigInt(rand(17)-8));
    const cache=new Map(),ev=w=>{const k=w.join(",");if(!cache.has(k))cache.set(k,w.reduceRight((v,i)=>apply(i,v),x));return cache.get(k);};
    const all=Array.from({length:18},(_,i)=>apply(i,x));
    for(let i=0;i<9;i++)assert(apply(i+9,all[i]).every((v,j)=>v===x[j]),"inverse");
    const A=sub(mul(18n,x),all.reduce(add,zero()));
    const energy=all.slice(0,9).map(v=>sub(v,x)).reduce((z,v)=>z+dot(v,v),0n);
    assert(dot(x,A)===energy,"energy");
    const q=rows.reduce((z,r)=>{
      const y=r.reduce((v,c,i)=>add(v,mul(BigInt(c),ev(support[i]))),zero());
      return z+dot(y,y);
    },0n);
    const raw=terms.reduce((z,[w,c])=>z+c*dot(x,ev(w)),0n);
    const expected=DEN*dot(A,A)-D2*energy-5n*q;
    assert(raw===expected,"scaled SOS");
    assert(raw+dot(x,x)!==expected || dot(x,x)===0n,"mutation");
    results.push({dimension:n,energy:String(energy),lapSq:String(dot(A,A)),rawInner:String(raw),squareFactorEnergy:String(q)});
  }
  // Independently exercise the row/column multiplicity argument including
  // a duplicate/omission with the same overall length.
  const grid=Array.from({length:43},()=>Array.from({length:58},()=>[]));
  for(let k=0;k<58424;k++)grid[rand(43)][Math.floor(k/1024)].push(k);
  const row=grid.flat(2),col=Array.from({length:58},(_,j)=>grid.flatMap(r=>r[j])).flat();
  const count=xs=>{const a=new Uint32Array(58424);for(const x of xs)a[x]++;return a;};
  const a=count(row),b=count(col);assert(a.every((v,i)=>v===1&&b[i]===1),"grid");
  const bad=col.slice();bad[0]=bad[1];assert(!count(bad).every(v=>v===1),"duplicate/omission");
  return {status:"PASS_EXACT_SOS_AND_ROSTER_CONTROLS",factor_rows:R,factor_columns:N,terms:terms.length,
    signed_permutation_trials:results.length,roster_cells:43*58,roster_terms:58424,negative_roster_controls:1,
    results,scope:"Exact integer synthetic operator checks; not the concrete Lean theorem or an approximate-representation gap test."};
}
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),path=require("path"),crypto=require("crypto"),root=process.argv[2]||".";
  const bytes=fs.readFileSync(path.join(root,"notes/ga-05/affine-factor.json"));
  if(crypto.createHash("sha256").update(bytes).digest("hex")!=="b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c")throw Error("factor drift");
  const result=controls(JSON.parse(bytes));
  require("assert").deepStrictEqual(result,JSON.parse(fs.readFileSync(path.join(root,"notes/ga-13/sos-controls-receipt.json"))));
  console.log(JSON.stringify(result,null,2));
}
