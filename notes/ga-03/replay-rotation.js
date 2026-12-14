"use strict";
// GA-03: direct free-group replay of the P13-to-rotation substitutions.
// All data come from the pinned upstream source in the working tree.
// The abstract rotation relators are in the same indexed order as
// LiteralBaseRotationRetract.lean.
const config={
  S123:[0,4],S132:[1,2],S213:[2,2],S231:[3,1],S312:[4,4],S321:[5,4],
  O12_13:[6,1],O12_32:[7,1],O13_23:[8,1],O21_23:[9,3],O21_31:[10,3],
  O31_32:[11,3],Torsion:[12,13]
};
const rotRoot="GroupApproximation/Sofic/LiteralBaseP13RotationReplay/";
const rel=["xxx","yyy","zz","xzxzxz","yzyzyz","XzxyXzxy","YzyxYzyx","xyxyxyxyxyxy"];
const signed=word=>Array.from(word,c=>{
  const i="xyz".indexOf(c.toLowerCase());
  if(i<0)throw Error("bad rotation letter: "+c);
  return (i+1)*(c===c.toLowerCase()?1:-1);
});
const inv=w=>w.slice().reverse().map(x=>-x);
const red=w=>{const s=[];for(const x of w){if(s.length&&s.at(-1)===-x)s.pop();else s.push(x)}return s};
const eq=(a,b)=>red(a).join(",")===red(b).join(",");
const assert=(x,m)=>{if(!x)throw Error(m)};
const rels=rel.map(signed);
const wordList=s=>[...s.matchAll(/\((\d+),\s*(true|false)\)/g)].map(m=>(+m[1]+1)*(m[2]==="true"?1:-1));
function parseInputs(p13,quotient,base) {
  const P=[...p13.matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\[[^\]]*\])/gm)].filter(m=>m[2].includes("true")||m[2].includes("false")).map(m=>[+m[1],wordList(m[2])]);
  assert(P.length===13&&P.every(([i],j)=>i===j),"P13 roster");
  const im=[...quotient.matchAll(/^private def e(\d\d)Word :[^\n]*\n\s*word \(rotationSignedWord "([xXyYzZ]+)"\)/gm)].map(m=>[m[1],m[2]]);
  assert(im.map(x=>x[0]).join(",")==="12,13,21,23,31,32","shear order");
  // Validate the eight literal rotation relators against the source.
  const expected=[
    ["relXCube",/rx \^ 3/],["relYCube",/ry \^ 3/],["relZSq",/rz \^ 2/],
    ["relXZCube",/\(rx \* rz\) \^ 3/],["relYZCube",/\(ry \* rz\) \^ 3/],
    ["relXInvZXY",/\(rx⁻¹ \* rz \* rx \* ry\) \^ 2/],
    ["relYInvZYX",/\(ry⁻¹ \* rz \* ry \* rx\) \^ 2/],["relXYSix",/\(rx \* ry\) \^ 6/]
  ];
  for(const [i,[name,pattern]] of expected.entries()){
    const m=base.match(new RegExp("abbrev "+name+" :[^=]*:=\\s*([^\\n]+)"));
    assert(m&&pattern.test(m[1]),"rotation source "+name);
    assert(new RegExp("\\| "+i+" => "+name+"\\b").test(base),"rotation index "+i);
  }
  const R=P.map(x=>x[1]), images=im.map(x=>signed(x[1]));
  const substituted=R.map(w=>red(w.flatMap(x=>x>0?images[x-1]:inv(images[-x-1]))));
  return {R,im,images,substituted};
}
// Each step is checked as an equality in the free group, not by matrices.
// The consequence map holds previously verified relation words and their areas.
function auditTrace(name, files, inputs, consequence={}) {
  const [index,n]=config[name];
  assert(files.length===n,"trace file count "+name);
  let state=inputs.substituted[index], area=0, direct=0, derived=0, maxWord=state.length;
  for(const [i,source] of files.entries()){
    const hdr=source.match(/theorem \w+Trace\d+ :\s*rotationWord \(word \(rotationSignedWord "([xXyYzZ]*)"\)\) =\s*rotationWord \(word \(rotationSignedWord "([xXyYzZ]*)"\)\) := by/);
    assert(hdr&&eq(signed(hdr[1]),inputs.substituted[index]),"trace header "+name+":"+(i+1));
    const steps=[...source.matchAll(/rotation(Step|ConsequenceStep) "([xXyYzZ]*)" "([xXyYzZ]*)" "([xXyYzZ]*)"\s+(?:(\d+) (true|false)|"([xXyYzZ]*)" (true|false)\s*\(hrelation := (\w+)\))/g)];
    assert(steps.length>0,"empty trace "+name);
    // Require every invocation to have parsed and be part of the chain.
    assert(steps.length===[...source.matchAll(/rotation(?:Step|ConsequenceStep) "/g)].length,"unparsed step");
    for(const m of steps){
      const a=signed(m[2]),b=signed(m[3]),c=signed(m[4]);
      assert(eq(a,state),"noncontinuous trace "+name);
      let r,negative,cost;
      if(m[1]==="Step"){
        r=rels[+m[5]];negative=m[6]==="true";cost=1;direct++;
        assert(r,"relator index");
      } else {
        const d=consequence[m[9]];
        assert(d&&eq(signed(m[7]),d.word),"uncertified consequence "+m[9]);
        r=d.word;negative=m[8]==="true";cost=d.area;derived++;
      }
      assert(eq([...a,...inv(b)],[...c,...(negative?inv(r):r),...inv(c)]),"free-group atom "+name+":"+direct);
      state=red(b);area+=cost;maxWord=Math.max(maxWord,a.length,b.length);
    }
    assert(eq(state,signed(hdr[2])),"trace end "+name+":"+(i+1));
  }
  assert(state.length===0,"nonempty final word "+name);
  return {name,index,files:n,direct,derived,area,maxWord};
}
function auditAll(get, selected=Object.keys(config), prior={}) {
  const dir="GroupApproximation/Sofic/";
  const i=parseInputs(get(dir+"LiteralP13Presentation.lean"),get(dir+"LiteralBaseP13RotationQuotient.lean"),get(dir+"LiteralBaseRotationRetract.lean"));
  const done={},consequence={},active=new Set();
  const lookup=Object.fromEntries(Object.keys(config).map(n=>[n.toLowerCase()+"Image_eq_one",n]));
  for(const [name,r] of Object.entries(prior)){
    assert(config[name]&&r.name===name&&r.index===config[name][0],"invalid prior");
    done[name]=r;consequence[name.toLowerCase()+"Image_eq_one"]={word:i.substituted[r.index],area:r.area};
  }
  function visit(name){
    if(done[name])return done[name];
    assert(!active.has(name)&&config[name],"cycle or unknown trace "+name);
    active.add(name);
    const [index,n]=config[name];
    const files=Array.from({length:n},(_,j)=>get(rotRoot+name+"Trace"+(j+1)+".lean"));
    for(const file of files)for(const m of file.matchAll(/hrelation := (\w+)/g)){
      assert(lookup[m[1]],"unknown consequence "+m[1]);visit(lookup[m[1]]);
    }
    const r=auditTrace(name,files,i,consequence);
    done[name]=r;consequence[name.toLowerCase()+"Image_eq_one"]={word:i.substituted[index],area:r.area};
    active.delete(name);return r;
  }
  for(const name of selected)visit(name);
  return Object.keys(config).filter(n=>done[n]&&!prior[n]).map(n=>done[n]);
}
function checkShears(inputs,source) {
  // These three columns are the exponent vectors of the *literal* nine
  // conjugation relations, independently checked against their source.
  const expected=[
    ["baseRelXV1","bx * bv1 * bx⁻¹ * bv3⁻¹"],["baseRelXV2","bx * bv2 * bx⁻¹ * bv1⁻¹"],["baseRelXV3","bx * bv3 * bx⁻¹ * bv2⁻¹"],
    ["baseRelYV1","bY * bv1 * bY⁻¹ * bv1⁻¹"],["baseRelYV2","bY * bv2 * bY⁻¹ * (bv2⁻¹ * bv3)⁻¹"],["baseRelYV3","bY * bv3 * bY⁻¹ * (bv1 * bv2⁻¹)⁻¹"],
    ["baseRelZV1","bz * bv1 * bz⁻¹ * (bv2 * bv3⁻¹)⁻¹"],["baseRelZV2","bz * bv2 * bz⁻¹ * (bv1 * bv3⁻¹)⁻¹"],["baseRelZV3","bz * bv3 * bz⁻¹ * (bv3⁻¹)⁻¹"]
  ];
  const compact=s=>s.replace(/\s+/g,"");
  for(const [name,w] of expected){
    const m=source.match(new RegExp("abbrev "+name+" :[^=]*:=\\s*([^\\n]+)"));
    assert(m&&compact(m[1])===compact(w),"translation source "+name);
  }
  const I=[[1,0,0],[0,1,0],[0,0,1]];
  const X=[[0,1,0],[0,0,1],[1,0,0]],Y=[[1,0,1],[0,-1,-1],[0,1,0]],Z=[[0,1,0],[1,0,0],[-1,-1,-1]];
  const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((t,v,k)=>t+v*b[k][j],0)));
  const eqM=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pos=[X,Y,Z], neg=[mul(X,X),mul(Y,Y),Z];
  for(let i=0;i<3;i++)assert(eqM(mul(pos[i],neg[i]),I),"inverse action "+i);
  const mats=inputs.images.map((w,i)=>{
    const m=w.reduce((a,x)=>mul(a,x>0?pos[x-1]:neg[-x-1]),I);
    const [r,c]=inputs.im[i][0].split("").map(x=>+x-1);
    const want=I.map(row=>row.slice());want[r][c]++;
    assert(eqM(m,want),"wrong shear "+inputs.im[i][0]);
    assert(w.length<=6,"long shear");
    return {name:inputs.im[i][0],word:inputs.im[i][1],matrix:m};
  });
  return mats;
}

function checkPresentation(source){
  const s=source.replace(/\s+/g,"");
  const required=[
    "abbrev baseRelXCube : FreeGroup BaseGenerator := bx ^ 3",
    "abbrev baseRelYCube : FreeGroup BaseGenerator := bY ^ 3",
    "abbrev baseRelZSq : FreeGroup BaseGenerator := bz ^ 2",
    "abbrev baseRelXZCube : FreeGroup BaseGenerator := (bx * bz) ^ 3",
    "abbrev baseRelYZCube : FreeGroup BaseGenerator := (bY * bz) ^ 3",
    "abbrev baseRelXInvZXY : FreeGroup BaseGenerator := (bx⁻¹ * bz * bx * bY) ^ 2",
    "abbrev baseRelYInvZYX : FreeGroup BaseGenerator := (bY⁻¹ * bz * bY * bx) ^ 2",
    "abbrev baseRelXYSix : FreeGroup BaseGenerator := (bx * bY) ^ 6",
    "abbrev baseRelV12 : FreeGroup BaseGenerator := commutatorWord bv1 bv2",
    "abbrev baseRelV13 : FreeGroup BaseGenerator := commutatorWord bv1 bv3",
    "abbrev baseRelV23 : FreeGroup BaseGenerator := commutatorWord bv2 bv3",
    "def commutatorWord {G : Type*} [Group G] (g h : G) : G := g * h * g⁻¹ * h⁻¹",
    "def compressedBaseWord (i : BaseGenerator) : FreeGroup BaseGenerator := if i = v1Index then bv1 ^ 2 else if i = v2Index then bv2 ^ 2 else if i = v3Index then bv3 ^ 2 else if i = xIndex then bx else if i = yIndex then bY else bz",
    "def compressedGeneratorWord (i : BaseGenerator) : FreeGroup Generator := embedBaseWord (compressedBaseWord i)",
    "def stableRelator (i : BaseGenerator) : FreeGroup Generator := stableWord * vertexLetter i * stableWord⁻¹ * (compressedGeneratorWord i)⁻¹",
    "abbrev displacedLampWord : FreeGroup Generator := stableWord * lampWord * stableWord⁻¹",
    "abbrev markedWord : FreeGroup Generator := commutatorWord displacedLampWord (v1Word * displacedLampWord * v1Word⁻¹)",
    "noncomputable def baseRelators : Finset (FreeGroup BaseGenerator) := [baseRelXCube, baseRelYCube, baseRelZSq, baseRelXZCube, baseRelYZCube, baseRelXInvZXY, baseRelYInvZYX, baseRelXYSix, baseRelV12, baseRelV13, baseRelV23, baseRelXV1, baseRelXV2, baseRelXV3, baseRelYV1, baseRelYV2, baseRelYV3, baseRelZV1, baseRelZV2, baseRelZV3].toFinset",
    "noncomputable def transportedBaseRelators : Finset (FreeGroup Generator) := baseRelators.image embedBaseWord",
    "noncomputable def stableRelators : Finset (FreeGroup Generator) := Finset.univ.image stableRelator",
    "noncomputable def lampRelators : Finset (FreeGroup Generator) := {lampWord ^ 2} ∪ Finset.univ.image (fun i : BaseGenerator ↦ commutatorWord lampWord (vertexLetter i))",
    "noncomputable def markedRelators : Finset (FreeGroup Generator) := Finset.univ.image (fun i : Generator ↦ commutatorWord markedWord (FreeGroup.of i))",
    "noncomputable def relators : Finset (FreeGroup Generator) := transportedBaseRelators ∪ stableRelators ∪ lampRelators ∪ markedRelators"
  ];
  for(const fragment of required)assert(s.includes(fragment.replace(/\s+/g,"")),"literal presentation contract: "+fragment);
  return required.length;
}
function runReplay(get,selected=Object.keys(config)){
  const dir="GroupApproximation/Sofic/";
  const inputs=parseInputs(get(dir+"LiteralP13Presentation.lean"),get(dir+"LiteralBaseP13RotationQuotient.lean"),get(dir+"LiteralBaseRotationRetract.lean"));
  const source=get(dir+"LiteralNonMFPresentation.lean");
  const traces=auditAll(get,selected),shears=checkShears(inputs,source),presentation_checks=checkPresentation(source);
  // Two explicit negative controls.
  let rejected1=false,rejected2=false;
  try{
    const p=rotRoot+"S123Trace1.lean",bad=get(p).replace("0 true","0 false");
    auditAll(k=>k===p?bad:get(k),["S123"]);
  }catch(e){rejected1=/free-group atom/.test(String(e))}
  try{checkPresentation(source.replace("commutatorWord displacedLampWord","commutatorWord lampWord"))}
  catch(e){rejected2=/presentation contract/.test(String(e))}
  assert(rejected1&&rejected2,"mutation unexpectedly accepted");
  return {traces,shears,presentation_checks,negative_controls:["relator inversion","changed marked word"]};
}
if(typeof module!=="undefined")module.exports={config,parseInputs,auditTrace,auditAll,checkShears,checkPresentation,runReplay};
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),path=require("path"),root=process.argv[2]||".";
  const get=p=>fs.readFileSync(path.join(root,p),"utf8");
  console.log(JSON.stringify(runReplay(get),null,2));
}
