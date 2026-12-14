"use strict";
// Every numerical budget below is certified by integer arithmetic.  The
// accompanying REPORT supplies the mathematical implications.
function verify(traceRows,ga02) {
  const tests=[];
  const check=(name,ok)=>{if(!ok)throw Error(name);tests.push(name)};
  const p2=x=>2n**BigInt(x);
  const k=900n,e=4n*k+25n,N=p2(e),D=N**4n,E=512n*D,K=256n,C=p2(26);
  check("trace roster",traceRows.length===13&&traceRows.every((x,i)=>x.index===i));
  check("rotation defect budget",traceRows.every(x=>BigInt(x.area)<=K));
  check("GA-02 arithmetic binding",ga02.gap_numerator==="28329113480286"&&ga02.denominator==="10000000000000000"&&ga02.robust_p13.coefficient===275&&ga02.fox_entries_passed===78);
  const den=10000000000000000n,gap=28329113480286n;
  check("P13 small-defect condition",K*1000000n<=D);
  // g >= 1/400 and 1/500 lies in the excluded band when K delta<=1e-6.
  check("rotation Hodge floor",(gap*1000000n-275n*den)*400n>=den*1000000n);
  check("rotation spectral gap", (100n*1000000000000n)>13n*500n*400n); // t=1/500, g-t>=1/2000
  // ell_R=beta^2/h_R <=6500(K delta)^2 <100^2(K delta)^2.
  check("rotation low-band generator displacement",13n*500n<=100n**2n);
  check("rotation fixed projection distance",23n**2n>=500n);
  check("basis displacement",1n+2n*23n===47n);
  check("elementary covariance",12n+p2(12)+p2(24)<=C);
  check("box size",N>=C&&N>=2n);
  check("box covariance bound",9n*C*N*N+54n*N**3n+9n*N*N<=100n*N**3n);
  check("box displacement remainder",(600n*K*N+100n*N**3n)*1000n<D);
  // Chebyshev: x0=(12001/11999).  Scaled recurrence is exact.
  let u=1n,v=12001n;const b=11999n;
  for(let j=1n;j<k;j++){const w=2n*12001n*v-b*b*u;u=v;v=w;}
  const bd=b**k;
  check("Chebyshev denominator lower bound",v>=p2(22)*bd);
  // x(H)=2H/(1-1/12000)-1; word-coefficient l1 < 301/100.
  check("affine polynomial coefficient bound",100n*(24000n+11999n)<301n*11999n);
  check("Chebyshev l1 recurrence",2n*301n*7n+100n<100n*49n);
  const W=7n**k;
  check("low rotation band filter error",W*k*10000n*K*K*p2(22)<=24n*D*D);
  // Filter translation error plus twice filter discrepancy <2^-20.
  const moveNumerator=W*(p2(k)*(2n*N**3n+2n*N)+p2(27)*p2(2n*k));
  check("averaging-filter translation error",moveNumerator*p2(21)<D);
  check("low rotation displacement on filtered vector",100n*K*p2(20)<D);
  // For lambda in [1e-10,1e-6], closeness is <=118/1000;
  // but the eigenvector pairing is <=3*1e5/2^20.
  check("affine forbidden spectral band",3n*100000n*1000n<882n*p2(20));
  // Negative corner rounding, polar correction, and relator length.
  check("corner polar threshold",E>36n);
  check("corner relator inflation",1n+7n*34n<=240n);
  check("adjoint inflation",2n*240n<=512n);
  check("marked word discrepancy",5n+7n*16n===117n);
  // HS commutator <=0.24002+144000 delta < 1/4.
  check("marked commutator contradiction upper",24002n*D+144000n*100000n<25000n*D);
  check("negative corner contradiction lower",2n*E-117n>E);
  // Calibration: a much shorter filter and too small box fail the same
  // exact numerical inequalities; do not silently accept a bad budget.
  let u0=1n,v0=12001n;
  for(let j=1;j<100;j++){const w=2n*12001n*v0-b*b*u0;u0=v0;v0=w;}
  check("negative control short Chebyshev filter",v0<p2(22)*b**100n);
  const N0=p2(10);
  check("negative control undersized box",N0<C);
  return {status:"EXPLICIT_FINITE_MARK_OBSTRUCTION_BOUNDS_PASS",checks:tests.length,tests,
    trace_files:traceRows.reduce((a,x)=>a+x.files,0),direct_steps:traceRows.reduce((a,x)=>a+x.direct,0),
    consequence_steps:traceRows.reduce((a,x)=>a+x.derived,0),expanded_area_sum:traceRows.reduce((a,x)=>a+x.area,0),
    max_rotation_area:Math.max(...traceRows.map(x=>x.area)),rotation_defect_factor:Number(K),
    filter_degree:Number(k),chebyshev_denominator_floor:String(v/bd),box_exponent:Number(e),
    base_relator_defect_exponent:Number(4n*e),full_relator_defect_exponent:Number(4n*e+9n),
    affine_low_ceiling:"1/10000000000",affine_high_floor:"1/1000000",
    corner_mark_HS_upper:"1/4",negative_corner_mark_HS_lower:"1",marked_word_operator_bound:"5*eta"};
}
if(typeof module!=="undefined")module.exports={verify};
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),path=require("path"),root=process.argv[2]||".";
  const ga02=JSON.parse(fs.readFileSync(path.join(root,"notes/ga-02/p13-manifest.json"))).results;
  const traces=JSON.parse(fs.readFileSync(path.join(root,"notes/ga-03/manifest.json"))).rotation.traces;
  console.log(JSON.stringify(verify(traces,ga02),null,2));
}
