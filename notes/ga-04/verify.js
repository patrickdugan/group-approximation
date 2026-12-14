"use strict";
// GA-04: exact signed shear covariance replay and rational weighted-filter budgets.
const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
const inv=w=>w.slice().reverse().map(x=>-x);
const red=w=>{const out=[];for(const x of w){if(out.length&&out.at(-1)===-x)out.pop();else out.push(x)}return out};
const invWord=w=>[...w].reverse().map(c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join("");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pow2=x=>2n**BigInt(x);
function checkInput(g2,g3,src,quotient){
  assert(g2.gap_numerator==="28329113480286"&&g2.denominator==="10000000000000000"&&g2.robust_p13.coefficient===275&&g2.fox_entries_passed===78,"GA-02 certificate");
  assert(g3.bounds.full_relator_defect_exponent===14509&&g3.rotation.traces.length===13&&g3.rotation.traces.every(r=>r.area<=256),"GA-03 replay");
  const compact=x=>x.replace(/\s+/g,"");
  const clauses=[
    "baseRelXCube : FreeGroup BaseGenerator := bx ^ 3",
    "baseRelYCube : FreeGroup BaseGenerator := bY ^ 3",
    "baseRelZSq : FreeGroup BaseGenerator := bz ^ 2",
    "baseRelV12 : FreeGroup BaseGenerator := commutatorWord bv1 bv2",
    "baseRelV13 : FreeGroup BaseGenerator := commutatorWord bv1 bv3",
    "baseRelV23 : FreeGroup BaseGenerator := commutatorWord bv2 bv3",
    "baseRelXV1 : FreeGroup BaseGenerator := bx * bv1 * bx⁻¹ * bv3⁻¹",
    "baseRelXV2 : FreeGroup BaseGenerator := bx * bv2 * bx⁻¹ * bv1⁻¹",
    "baseRelXV3 : FreeGroup BaseGenerator := bx * bv3 * bx⁻¹ * bv2⁻¹",
    "baseRelYV1 : FreeGroup BaseGenerator := bY * bv1 * bY⁻¹ * bv1⁻¹",
    "baseRelYV2 : FreeGroup BaseGenerator := bY * bv2 * bY⁻¹ * (bv2⁻¹ * bv3)⁻¹",
    "baseRelYV3 : FreeGroup BaseGenerator := bY * bv3 * bY⁻¹ * (bv1 * bv2⁻¹)⁻¹",
    "baseRelZV1 : FreeGroup BaseGenerator := bz * bv1 * bz⁻¹ * (bv2 * bv3⁻¹)⁻¹",
    "baseRelZV2 : FreeGroup BaseGenerator := bz * bv2 * bz⁻¹ * (bv1 * bv3⁻¹)⁻¹",
    "baseRelZV3 : FreeGroup BaseGenerator := bz * bv3 * bz⁻¹ * (bv3⁻¹)⁻¹"
  ];
  for(const c of clauses)assert(compact(src).includes(compact(c)),"source contract "+c);
  const words=[...quotient.matchAll(/^private def e(\d\d)Word :[^\n]*\n\s*word \(rotationSignedWord "([xXyYzZ]+)"\)/gm)].map(m=>({name:m[1],word:m[2]}));
  assert(eq(words,g3.rotation.shears.map(x=>({name:x.name,word:x.word}))),"shear word binding");
  return {words,source_contracts:clauses.length};
}
// These are the actual nine positive conjugation relators, checked above.
const sub={x:[[3],[1],[2]],y:[[1],[-2,3],[1,-2]],z:[[2,-3],[1,-3],[-3]]};
function covariance(words) {
  assert(words.map(x=>x.name).join(",")==="12,13,21,23,31,32","shear roster");
  const actions=[];
  for(const s of words)for(const sign of [1,-1])for(const j of [1,-1,2,-2,3,-3]){
    const word=sign===1?s.word:invWord(s.word);
    let exp="",inverseReplacements=0;
    for(const c of word){
      const x=c.toLowerCase();assert(sub[x],"invalid rotation");
      if(c!==x){exp+=x.repeat(x==="z"?1:2);inverseReplacements++}else exp+=x;
    }
    let a=[j],conjugationCost=0,peak=a.length;
    const lengths=[];
    // Conjugation by a word acts from right to left.
    for(const c of [...exp].reverse()){
      lengths.push(a.length);conjugationCost+=a.length;
      a=red(a.flatMap(k=>k>0?sub[c][k-1]:inv(sub[c][-k-1])));
      peak=Math.max(peak,a.length);
    }
    let swaps=0;
    for(let i=0;i<a.length;i++)for(let k=i+1;k<a.length;k++)
      if(Math.abs(a[i])>Math.abs(a[k]))swaps++;
    const canonical=red(a.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)));
    const [i,l]=s.name.split("").map(Number);
    const want=[0,0,0];want[Math.abs(j)-1]=Math.sign(j);
    if(Math.abs(j)===l)want[i-1]+=sign*Math.sign(j);
    const actual=[0,0,0];for(const x of canonical)actual[Math.abs(x)-1]+=Math.sign(x);
    assert(eq(want,actual),"wrong signed shear "+s.name+" "+sign+" "+j);
    // Each changed rotation letter costs twice its unitary error in conjugation.
    const cost=2*inverseReplacements+conjugationCost+swaps;
    // For a moved positive translation, the power induction needs V_i^sign V_j
    // rather than canonical sorted order. One swap if i>j.
    const orderedCost=cost+(j===l&&i>l?1:0);
    actions.push({shear:s.name,sign,translation:j,word,expanded:exp,inverseReplacements,
      lengths,conjugationCost,swaps,peak,canonical,cost,orderedCost});
  }
  assert(actions.length===72,"signed action count");
  const max=(s,j,signs)=>Math.max(...actions.filter(a=>a.shear===s&&a.translation===j&&signs.includes(a.sign)).map(a=>a.orderedCost));
  const box={
    e32Fixed:max("32",3,[1,-1]),e32Moved:max("32",2,[1,-1]),
    e12Fixed:max("12",1,[1]),e12Moved:max("12",2,[1]),e12Other:max("12",3,[1]),
    e23Fixed:max("23",2,[1,-1]),e23Moved:max("23",3,[1,-1])
  };
  const quadraticTwice=box.e32Fixed+box.e12Fixed+box.e23Fixed+2*box.e12Other+4;
  const linear=box.e32Moved+box.e12Moved+box.e23Moved;
  return {actions,maximum:Math.max(...actions.map(x=>x.cost)),peak:Math.max(...actions.map(x=>x.peak)),
    box:{...box,quadraticTwice,linear}};
}
function polynomials(k){
  const d=8639n;
  const recurrence=(b,sign)=>{let u=1n,v=b;for(let j=1;j<k;j++){const w=2n*b*v+sign*d*d*u;u=v;v=w}return v};
  return {den:d**BigInt(k),P:recurrence(8641n,-1n),L1:recurrence(8641n,1n),L2:recurrence(17281n,1n),L4:recurrence(34561n,1n)};
}
function evaluate(k,n,e,p,cov){
  const N=pow2(n),D=N*N*pow2(e),K=256n,W=pow2(36),C=pow2(22),Q=10000000000000000n,G=28329113480286n;
  const {den,P,L1,L2,L4}=p;
  const tests={};
  const ck=(name,ok)=>{tests[name]=ok};
  ck("signed shear cost bound",cov.maximum<=102);
  ck("iterated covariance bound",BigInt(cov.maximum)+1n<=128n);
  ck("quadratic finite box",N>=100n&&BigInt(cov.box.quadraticTwice)*N+2n*BigInt(cov.box.linear)<=256n*N);
  ck("P13 small defect",K*100000000n<=D);
  // gamma-275*K/D >= 1/360 + 1/20000, and t*(g-t)>13*(K/D)^2.
  ck("P13 gap margin",(G*D-275n*K*Q)*360n*20000n>=Q*D*(20000n+360n));
  ck("P13 spectral split",D*D>13n*K*K*360n*20000n);
  ck("rotation low-band displacement",70n*70n>=13n*360n);
  ck("weighted rotation projection",360n*10000n*10000n<=W);
  ck("box remainder",(6n*N*70n*K+128n*N*N)*400n<D);
  ck("Chebyshev denominator",P>=den);
  ck("Chebyshev low-band deviation",L1*BigInt(k)*4680n*K*K<=12n*den*D*D);
  // L2/P and L4/P bound the weighted word l1 norms of the normalized polynomial.
  const transNum=L2*(2n*D+2n*N*N)+128n*L4*N+2n*den*N*D;
  const transDen=P*N*D;
  ck("filtered translation",60n*transNum<transDen);
  ck("weighted rotation displacement",pow2(18)*70n*K*2000n<D);
  ck("tuple displacement", (3n*2000n**2n+6n*60n**2n)*1000n**2n<29n**2n*60n**2n*2000n**2n);
  // 29/1000 divided by 10/171 < 1-(4001/2000)/4-1/400.
  ck("eigenvector pairing contradiction",29n*171n*8000n<(8000n-4001n-20n)*10000n);
  ck("weighted stable transport",6n*36n*W+3n<C*C);
  ck("corner relator inflation",1n+7n*34n<=240n);
  ck("adjoint inflation",2n*240n<=512n);
  ck("negative-corner correction",5n+7n*16n===117n&&512n*D>=36n);
  // 34*(10/171)+32*C/D < 199/100 < 2-117/(512D).
  ck("marked commutator upper bound",100n*(340n*D+32n*C*171n)<199n*171n*D);
  ck("negative-corner lower bound",100n*117n<512n*D);
  return {tests,all:Object.values(tests).every(Boolean),denominatorFloor:String(P/den),
    translationNumerator:transNum,translationDenominator:transDen};
}
function verify(g2,g3,src,quo){
  const input=checkInput(g2,g3,src,quo);
  const cov=covariance(input.words);
  assert(cov.maximum===102&&cov.peak===15&&cov.box.quadraticTwice===253&&cov.box.linear===140,"covariance totals");
  const k=255,n=538,e=16,p=polynomials(k),r=evaluate(k,n,e,p,cov);
  assert(r.all,JSON.stringify(r.tests));
  // Finite grid: keep the weighted gap/geometry choices fixed and optimize only
  // k,n,e on a declared bounded integer domain; no global optimality claim.
  const candidates=[];
  for(let k0=250;k0<=260;k0++){
    const p0=polynomials(k0);
    for(let e0=14;e0<=20;e0++){
      for(let n0=530;n0<=550;n0++){
        if(evaluate(k0,n0,e0,p0,cov).all){candidates.push({k:k0,n:n0,e:e0,exponent:2*n0+e0+9});break}
      }
    }
  }
  candidates.sort((a,b)=>a.exponent-b.exponent||a.k-b.k||a.n-b.n||a.e-b.e);
  assert(candidates.length&&candidates[0].exponent===1101,"grid result");
  const negatives=[];
  for(const [name,k0,n0,e0,gate] of [
    ["short filter",254,538,16,"filtered translation"],
    ["smaller box",255,537,16,"filtered translation"],
    ["larger defect",255,538,15,"box remainder"]
  ]){
    const v=evaluate(k0,n0,e0,polynomials(k0),cov);
    assert(v.tests[gate]===false,"mutation "+name);negatives.push({name,gate});
  }
  let rejected=false;try{covariance(input.words.map((x,i)=>i===0?{...x,word:invWord(x.word)}:x))}
  catch(e){rejected=/wrong signed shear/.test(String(e))}
  assert(rejected,"inverse shear mutation not rejected");negatives.push({name:"reversed shear",gate:"signed exponent action"});
  rejected=false;try{checkInput(g2,g3,src.replace("bx * bv1 * bx⁻¹ * bv3⁻¹","bx * bv1 * bx⁻¹ * bv2⁻¹"),quo)}
  catch(e){rejected=/source contract/.test(String(e))}
  assert(rejected,"source mutation not rejected");negatives.push({name:"changed literal conjugation",gate:"source contract"});
  return {status:"PASS_EXACT_WEIGHTED_FILTER_BUDGETS",source_contracts:input.source_contracts,
    covariance:cov,filter:{degree:k,box_exponent:n,box_slack_exponent:e,denominator_floor:r.denominatorFloor},
    weighted_rotation:2**36,base_defect_exponent:2*n+e,full_defect_exponent:2*n+e+9,
    affine_low_ceiling:"100/29241",affine_high_floor:"1/16",negative_corner_HS_upper:"199/100",
    tests:r.tests,negative_controls:negatives,grid:{k:[250,260],n:[530,550],e:[14,20],passing_combinations:candidates.length,
      best:candidates.slice(0,5)},previous_exponent:14509,improvement_bits:14509-(2*n+e+9)};
}
if(typeof module!=="undefined")module.exports={verify,covariance,polynomials,evaluate};
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),path=require("path"),root=process.argv[2]||".";
  const read=p=>fs.readFileSync(path.join(root,p),"utf8");
  console.log(JSON.stringify(verify(JSON.parse(read("notes/ga-02/p13-manifest.json")).results,
    JSON.parse(read("notes/ga-03/manifest.json")),
    read("GroupApproximation/Sofic/LiteralNonMFPresentation.lean"),
    read("GroupApproximation/Sofic/LiteralBaseP13RotationQuotient.lean")),null,2));
}
