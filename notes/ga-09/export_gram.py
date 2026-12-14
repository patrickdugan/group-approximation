"""Generate GA-09 Gram arithmetic and term-roster proofs from the pinned factor.
The raw coefficient checks reference the literal GA-08 class declarations.
No approximate numeric search is used. All candidate arithmetic is integer.
"""
import argparse, hashlib, json, sys
from collections import defaultdict
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "notes/ga-08"))
import export_ledger as prior
import transport_export as t

N=241
R=161
PAIR=N*N
TERMS=PAIR+1+18+18*18
DEN=5*10**12
D2=10**12
COL_BLOCK=8
GRAM_SHARD=8
CLASS_SHARD=512
CLASS_BATCH=32
BUCKET=1024
NB=(TERMS+BUCKET-1)//BUCKET
FACTOR_HASH="b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c"

def lit(x):
    x=int(x)
    return f"({x})" if x<0 else str(x)

def arr(xs):
    return "["+", ".join(xs)+"]"

def array(xs):
    return "#"+arr(xs)

def write(folder,name,lines):
    (folder/(name+".lean")).write_text("\n".join(lines)+"\n")

def prelude(imports,ns):
    return [*(f"import {x}" for x in imports),"set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0",f"namespace GA09.{ns}","open GA09.Gram"]

def footer(lines,ns,gates):
    lines += [f"end GA09.{ns}",*(f"#audit_closed_axioms GA09.{ns}.{g}" for g in gates)]
    return lines

def columns(folder,factor,support):
    lines=prelude(["GA09.GramKernel","GA08.Factors"],"Columns")
    rnames=[f"GA08.Factors.r{i}" for i in range((R+7)//8)]
    lines += [f"def rows : List (List Int) := ({arr(rnames)} : List (List (List Int))).flatten"]
    names=[];checks=[]
    for i in range(0,N,COL_BLOCK):
        cols=factor[:,i:i+COL_BLOCK].T
        name=f"c{len(names)}"; names.append(name)
        source = "rows" if i == 0 else f"(rows.map fun r => r.drop {i})"
        eq=f"transposeN {len(cols)} {source} = {name}"
        lines += [f"def {name} : List (List Int) := [",
                  ",\n".join(arr(map(lit,col)) for col in cols),"]",
                  f"theorem {name}_eq : {eq} := by decide +kernel"]
        checks.append(f"decide ({eq})")
    lines += [f"def columns : List (List Int) := ({arr(names)} : List (List (List Int))).flatten",
              f"def columnChecks : Bool := ({arr(checks)} : List Bool).all id",
              "theorem columnsChecked : columnChecks = true := by",
              "  simp [columnChecks, "+", ".join(n+"_eq" for n in names)+"]",
              f"def support : Array Word := {array(arr(map(str,w)) for w in support)}",
              "theorem supportSize : support.size = 241 := by decide +kernel",
              "theorem columnShape : columns.length = 241 ∧ columns.all (fun c => c.length == 161) = true := by decide +kernel"]
    write(folder,"Columns",footer(lines,"Columns",["columnsChecked","supportSize","columnShape"]))

def gram_data(folder,G):
    lines=prelude(["GA09.GramKernel"],"Data");names=[]
    for i in range(N):
        name=f"r{i}";names.append(name)
        lines += [f"def {name} : List Int := {arr(map(lit,G[i,i:]))}"]
    lines += [f"def gram : Array (Array Int) := {array(n+'.toArray' for n in names)}",
              "theorem gramShape : gram.size = 241 := by decide +kernel"]
    write(folder,"GramData",footer(lines,"Data",["gramShape"]))

def gram_proofs(folder):
    names=[]
    for start in range(0,N,GRAM_SHARD):
        ns=f"GramProof{len(names):03d}"; names.append(ns)
        lines=prelude(["GA09.Columns","GA09.GramData"],ns);checks=[];ths=[]
        for i in range(start,min(N,start+GRAM_SHARD)):
            eq=f"gramRow GA09.Columns.columns {i} = GA09.Data.r{i}"
            th=f"r{i}_ok";ths.append(th);checks.append(f"decide ({eq})")
            lines += [f"theorem {th} : {eq} := by decide +kernel"]
        lines += [f"def shardOK : Bool := ({arr(checks)} : List Bool).all id",
                  "theorem shardChecked : shardOK = true := by",
                  "  simp [shardOK, "+", ".join(ths)+"]"]
        write(folder,ns,footer(lines,ns,["shardChecked"]))
    return names

def term_map(support,G):
    words=defaultdict(list); sums=defaultdict(int)
    def add(w,k,v):
        w=t.red(tuple(w));words[w].append(k);sums[w]+=int(v)
    for i,a in enumerate(support):
        for j,b in enumerate(support):
            add(t.inv(a)+b,i*N+j,-5*int(G[i,j]))
    add((),PAIR,324*DEN-18*D2)
    for i in range(18):add((i,),PAIR+1+i,-36*DEN+D2)
    for i in range(18):
        for j in range(18):add((i,j),PAIR+19+18*i+j,DEN)
    assert sorted(k for ids in words.values() for k in ids)==list(range(TERMS))
    return words,sums

def raw_shard(folder,idx,groups,term_ids):
    ns=f"Raw{idx:03d}"
    lines=prelude([f"GA08.Shard{idx:03d}","GA09.Columns","GA09.GramData"],ns)
    names=[];checks=[];ths=[];roster=[]
    for start in range(0,len(groups),CLASS_BATCH):
        b=len(names);n=f"w{b}";names.append(n)
        part=groups[start:start+CLASS_BATCH]
        ids=[[term_ids[w] for w in c] for c in part]
        roster.extend(k for c in ids for w in c for k in w)
        lines += [f"def {n} : List (List (List Nat)) := [",
                  ",\n".join(arr(arr(map(str,w)) for w in c) for c in ids),"]"]
        expr=f"checkBatch GA09.Columns.support GA09.Data.gram GA08.Shard{idx:03d}.b{b} {n}"
        th=f"{n}_ok";ths.append(th);checks.append(expr)
        lines += [f"theorem {th} : {expr} = true := by decide +kernel"]
    lines += [f"def shardOK : Bool := ({arr(checks)} : List Bool).all id",
              "theorem shardChecked : shardOK = true := by",
              "  simp [shardOK, "+", ".join(ths)+"]"]
    roster.sort();bucket_names=[]
    for j in range(NB):
        name=f"bucket{j:03d}";bucket_names.append(name)
        ids=[k for k in roster if BUCKET*j<=k<BUCKET*(j+1)]
        lines += [f"def {name} : List Nat := {arr(map(str,ids))}"]
    lines += [f"def roster : List Nat := ({arr('batchRoster '+n for n in names)} : List (List Nat)).flatten",
              f"def buckets : List (List Nat) := {arr(bucket_names)}",
              "theorem roster_eq : rosterSort roster = buckets.flatten := by decide +kernel"]
    write(folder,ns,footer(lines,ns,["shardChecked","roster_eq"]))
    return ns,len(names)

def totals(folder,gram_names,raw_names):
    qualified=["GA09."+n for n in gram_names+raw_names]
    lines=prelude(qualified,"Total")
    checks=[q+".shardOK" for q in qualified]
    lines += [f"def allChecks : Bool := ({arr(checks)} : List Bool).all id",
              "theorem allChecked : allChecks = true := by",
              "  simp [allChecks, "+", ".join(q+".shardChecked" for q in qualified)+"]"]
    ths=[];exprs=[]
    for j in range(NB):
        start=j*BUCKET;count=min(BUCKET,TERMS-start)
        vals=arr("GA09."+n+f".bucket{j:03d}" for n in raw_names)
        expr=f"rosterBucket {start} {count} {vals}"
        th=f"bucket{j:03d}_checked";ths.append(th);exprs.append(expr)
        lines += [f"theorem {th} : {expr} = true := by decide +kernel"]
    lines += [f"def coverage : Bool := ({arr(exprs)} : List Bool).all id",
              "theorem coverageChecked : coverage = true := by",
              "  simp [coverage, "+", ".join(ths)+"]"]
    write(folder,"Total",footer(lines,"Total",["allChecked","coverageChecked"]))

def main():
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);a=p.parse_args()
    out=a.out.resolve();ga08=out/"GA08";folder=out/"GA09";folder.mkdir(parents=True,exist_ok=True)
    expected=json.loads((ROOT/"notes/ga-08/gram-bound-export-receipt.json").read_text())
    assert len(expected["files"])==46
    for name,digest in expected["files"].items():
        assert hashlib.sha256((ga08/name).read_bytes()).hexdigest()==digest, name
    factor_path=ROOT/"notes/ga-05/affine-factor.json"
    assert hashlib.sha256(factor_path.read_bytes()).hexdigest()==FACTOR_HASH
    data=t.build();factor=t.read_factor(factor_path,data)
    assert factor.shape==(R,N)
    maxabs=max(abs(int(x)) for x in factor.flat)
    assert R*maxabs*maxabs<2**63
    G=factor.T@factor
    support=data[0]
    ids,raw=term_map(support,G)
    oldraw=t.raw_coefficients(data,factor)
    assert raw==oldraw and len(raw)==51457 and sum(raw.values())==0
    meta=data[3];groups=[[] for _ in data[2]]
    for w,(j,_) in meta.items():groups[j].append(w)
    for c in groups:c.sort()
    assert len(groups)==21591 and sum(map(len,groups))==51457
    (folder/"GramKernel.lean").write_text((ROOT/"notes/ga-09/GramKernel.lean").read_text())
    columns(folder,factor,support);gram_data(folder,G)
    gram_names=gram_proofs(folder);raw_names=[];batches=0
    for idx,start in enumerate(range(0,len(groups),CLASS_SHARD)):
        name,n=raw_shard(folder,idx,groups[start:start+CLASS_SHARD],ids)
        raw_names.append(name);batches+=n
    totals(folder,gram_names,raw_names)
    receipt=dict(status="PASS_EXPORT_GA09",factor_sha256=FACTOR_HASH,
        ga08_files_verified=len(expected["files"]),columns=N,rows=R,
        upper_triangle_dot_products=N*(N+1)//2,ordered_products=PAIR,
        target_terms=TERMS-PAIR,total_terms=TERMS,raw_words=len(raw),
        gram_shards=len(gram_names),raw_shards=len(raw_names),raw_batches=batches,
        coverage_buckets=NB,files={f.name:hashlib.sha256(f.read_bytes()).hexdigest()
            for f in sorted(folder.glob("*.lean"))},
        scope="Exact integer Gram, free reduction and term allocation. Operator semantics and word paths remain separate.")
    (out/"ga09-export-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":main()
