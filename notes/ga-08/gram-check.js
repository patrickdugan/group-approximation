"use strict";
// Independent exact Gram expansion from the committed rational factor.
// No numpy, normal-form partition, solver or prior coefficient table is used.
const assert=(x,m)=>{if(!x)throw Error(m)};
function reduceWord(w){
  const r=[];
  for(const x of w){
    assert(Number.isInteger(x)&&x>=0&&x<18,"letter");
    if(r.length&&(r.at(-1)+9)%18===x)r.pop();else r.push(x);
  }
  return r;
}
const inverse=w=>w.slice().reverse().map(x=>(x+9)%18);
function gramAudit(factor, sha256){
  assert(factor.schema==="GA05-rational-square-factor-v1"&&factor.denominator===1000000,"schema");
  const {support,rows}=factor,N=support.length,R=rows.length;
  assert(N===241&&R===161&&support[0].length===0,"shape");
  assert(new Set(support.map(w=>w.join(","))).size===N,"duplicate support");
  assert(support.every(w=>w.length<=2&&reduceWord(w).length===w.length),"word roster");
  const supportKeys=new Set(support.map(w=>w.join(",")));
  assert(Array.from({length:18},(_,i)=>String(i)).every(s=>supportKeys.has(s)),"all signed letters");
  const col=Array.from({length:N},()=>[]);
  let max=0n;
  for(const row of rows){
    assert(row.length===N&&row.every(Number.isSafeInteger),"integer row");
    let aug=0n;
    for(let i=0;i<N;i++){
      const v=BigInt(row[i]);aug+=v;col[i].push(v);const a=v<0n?-v:v;if(a>max)max=a;
    }
    assert(aug===0n,"factor augmentation");
  }
  assert(max===2302848n,"numerator max");
  const raw=new Map(),pairCounts=new Map();
  const add=(w,z)=>{const k=w.join(",");raw.set(k,(raw.get(k)??0n)+z);};
  for(let i=0;i<N;i++)for(let j=i;j<N;j++){
    let dot=0n;
    for(let k=0;k<R;k++)dot+=col[i][k]*col[j][k];
    const w=reduceWord(inverse(support[i]).concat(support[j]));
    add(w,-5n*dot);
    const key=w.join(",");pairCounts.set(key,(pairCounts.get(key)??0)+1);
    if(i!==j){
      const v=inverse(w);add(v,-5n*dot);
      const key2=v.join(",");pairCounts.set(key2,(pairCounts.get(key2)??0)+1);
    }
  }
  const D=1000000n,DEN=5n*D*D;
  add([],324n*DEN-18n*D*D);
  for(let i=0;i<18;i++)add([i],-36n*DEN+D*D);
  for(let i=0;i<18;i++)for(let j=0;j<18;j++)add(reduceWord([i,j]),DEN);
  assert(raw.size===51457&&pairCounts.size===raw.size,"raw roster");
  assert([...pairCounts.values()].reduce((a,b)=>a+b,0)===N*N,"pair coverage");
  let augmentation=0n,l1=0n,positive=0n,negative=0n,zeros=0;
  for(const v of raw.values()){
    augmentation+=v;l1+=v<0n?-v:v;if(v>0n)positive+=v;else if(v<0n)negative-=v;else zeros++;
  }
  assert(augmentation===0n&&positive===negative,"raw augmentation");
  // ASCII canonical format, including coefficients that happen to vanish.
  const canonical=[...raw.keys()].sort().map(k=>k+":"+raw.get(k).toString()+"\n").join("");
  return {status:"PASS_INDEPENDENT_GRAM_EXPANSION",factor_rows:R,factor_columns:N,
    ordered_products:N*N,unique_dot_products:N*(N+1)/2,
    raw_words:raw.size,raw_zero_coefficients:zeros,denominator:String(DEN),
    raw_augmentation:String(augmentation),raw_l1_numerator:String(l1),
    positive_mass:String(positive),negative_mass:String(negative),
    raw_sha256:sha256(canonical)};
}
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),path=require("path"),crypto=require("crypto"),root=process.argv[2]||".";
  const bytes=fs.readFileSync(path.join(root,"notes/ga-05/affine-factor.json"));
  const sha256=x=>crypto.createHash("sha256").update(x).digest("hex");
  assert(sha256(bytes)==="b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c","factor hash");
  const result=gramAudit(JSON.parse(bytes),sha256);
  const expected=JSON.parse(fs.readFileSync(path.join(root,"notes/ga-08/gram-receipt.json"),"utf8"));
  require("assert").deepStrictEqual(result,expected);
  console.log(JSON.stringify(result,null,2));
}
