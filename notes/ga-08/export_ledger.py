"""Export the exact GA-06 factor and transport as sharded Lean data.
Discovery is disabled. The parent source-bound verifier is the path oracle.
"""
import argparse, hashlib, json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "notes/ga-06"))
import transport_export as t

def lit(x):
    return f"({x})" if x < 0 else str(x)

def arr(xs):
    return "[" + ", ".join(xs) + "]"

def clit(c):
    words, raw, root, net, arcs = c
    return "⟨" + ", ".join([
        arr(arr(map(str,w)) for w in words), arr(lit(v) for v in raw),
        str(root), lit(net),
        arr("⟨" + ", ".join(map(str,a)) + "⟩" for a in arcs)]) + "⟩"

def summary(cs):
    charges = [0]*9
    for words, raw, root, net, arcs in cs:
        w = words[root]
        for s in w:
            charges[s%9] += max(net,0)*len(w)
    return (len(cs), sum(len(c[1]) for c in cs), sum(len(c[4]) for c in cs),
            sum(c[3] for c in cs), sum(m*d for c in cs for i,j,m,d in c[4]), charges)

def slit(s):
    return "⟨" + ", ".join([*(lit(v) for v in s[:5]), arr(map(str,s[5]))]) + "⟩"

def head(name):
    return ["import GA08.LedgerKernel", "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0", f"namespace GA08.{name}", "open GA08.Ledger"]

def shard(folder, idx, cs):
    name=f"Shard{idx:03d}"
    lines=head(name)
    names, sums=[], []
    for start in range(0,len(cs),32):
        part=cs[start:start+32]; n=f"b{len(names)}"; names.append(n)
        s=slit(summary(part)); sums.append(s)
        lines += [f"def {n} : List FlowClass := [",
                  ",\n".join(clit(c) for c in part), "]",
                  f"theorem {n}_ok : {n}.all checkFlow = true := by decide +kernel",
                  f"theorem {n}_sum : summarize {n} = {s} := by decide +kernel"]
    lines += [
        f"def shardOK : Bool := ({arr(names)} : List (List FlowClass)).all (fun c => c.all checkFlow)",
        "theorem shardChecked : shardOK = true := by",
        "  simp [shardOK, "+", ".join(n+"_ok" for n in names)+"]",
        f"def shardSummary : Summary := merge {arr('summarize '+n for n in names)}",
        f"theorem shardSummary_eq : shardSummary = {slit(summary(cs))} := by",
        "  calc",
        f"    shardSummary = merge ({arr(sums)} : List Summary) := by",
        "      simp only [shardSummary, "+", ".join(n+"_sum" for n in names)+"]",
        "    _ = _ := by decide +kernel",
        f"end GA08.{name}",
        f"#audit_closed_axioms GA08.{name}.shardSummary_eq",
        f"#audit_closed_axioms GA08.{name}.shardChecked"]
    (folder/(name+".lean")).write_text("\n".join(lines)+"\n")
    return name,len(names)

def factors(folder, factor):
    lines=head("Factors"); names=[]
    for start in range(0,len(factor),8):
        n=f"r{len(names)}"; names.append(n)
        lines += [f"def {n} : List (List Int) := [",
                  ",\n".join(arr(lit(int(v)) for v in row) for row in factor[start:start+8]), "]",
                  f"theorem {n}_ok : {n}.all factorRowOK = true := by decide +kernel"]
    lines += [f"theorem allRows : ({arr(names)} : List (List (List Int))).all (fun rs => rs.all factorRowOK) = true := by",
              "  simp ["+", ".join(n+"_ok" for n in names)+"]",
              f"theorem rowCount : (({arr(names)} : List (List (List Int))).map List.length).sum = 161 := by decide +kernel",
              "end GA08.Factors", "#audit_closed_axioms GA08.Factors.allRows", "#audit_closed_axioms GA08.Factors.rowCount"]
    (folder/"Factors.lean").write_text("\n".join(lines)+"\n")

def main():
    p=argparse.ArgumentParser(); p.add_argument("out",type=Path); a=p.parse_args()
    out=a.out.resolve(); folder=out/"GA08"; folder.mkdir(parents=True,exist_ok=True)
    factor_path=ROOT/"notes/ga-05/affine-factor.json"
    receipt=json.loads((ROOT/"notes/ga-06/transport-receipt.json").read_text())
    assert hashlib.sha256(factor_path.read_bytes()).hexdigest()==receipt["factor_sha256"]
    assert t.bind(ROOT)==receipt["source_binding"]
    data=t.build(); factor=t.read_factor(factor_path,data); old=t.cert_stats(data,factor)
    assert old==receipt["old"] and old["pass"]
    raw=t.raw_coefficients(data,factor); classes=[]
    # Bind every raw integer coefficient to the independently expanded JS Gram.
    keys={",".join(map(str,w)): int(c) for w,c in raw.items()}
    canonical="".join(k+":"+str(keys[k])+"\n" for k in sorted(keys))
    digest=hashlib.sha256(canonical.encode("ascii")).hexdigest()
    expected=json.loads((ROOT/"notes/ga-08/gram-receipt.json").read_text())
    assert digest==expected["raw_sha256"] and len(keys)==expected["raw_words"]
    print("PASS_INDEPENDENT_GRAM_BINDING", digest, flush=True)
    def observe(j,words,root,net,coeff,arcs):
        assert j==len(classes)
        original=[int(raw[w]) for w in words]; assert sum(original)==net
        b=original[:]; b[root]-=net; assert b==coeff
        for i,k,m,d in arcs:
            assert i!=k and m>0 and d>=0
            b[i]-=m; b[k]+=m
        assert not any(b)
        classes.append((list(words),original,int(root),int(net),arcs))
    cost,star,residual,stats=t.transport(data,raw,observer=observe)
    assert cost==receipt["area_numerator"] and star==old["area_numerator"] and stats==receipt["transport"]
    s=summary(classes)
    assert s==(21591,51457,29905,0,cost,old["absorption_numerators"]),s
    assert len({w for c in classes for w in c[0]})==len(raw)
    assert [c[3] for c in classes]==residual
    names=[]; sums=[]; batches=0
    for i,start in enumerate(range(0,len(classes),512)):
        part=classes[start:start+512]
        n,b=shard(folder,i,part); names.append(n); sums.append(slit(summary(part))); batches+=b
    factors(folder,factor)
    qualified=["GA08."+n for n in names]
    lines=[*(f"import {n}" for n in qualified),"import GA08.Factors",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
           "namespace GA08.Total","open GA08.Ledger",
           f"def fullSummary : Summary := merge {arr(n+'.shardSummary' for n in qualified)}",
           f"theorem fullSummary_eq : fullSummary = {slit(s)} := by",
           "  calc",
           f"    fullSummary = merge ({arr(sums)} : List Summary) := by",
           "      simp only [fullSummary, "+", ".join(n+".shardSummary_eq" for n in qualified)+"]",
           "    _ = _ := by decide +kernel",
           f"def ledgerOK : Bool := ({arr(n+'.shardOK' for n in qualified)} : List Bool).all id",
           "theorem ledgerChecked : ledgerOK = true := by",
           "  simp [ledgerOK, "+", ".join(n+".shardChecked" for n in qualified)+"]",
           "theorem gateChecked : gate fullSummary = true := by",
           "  rw [fullSummary_eq]",
           "  decide +kernel",
           "end GA08.Total","#audit_closed_axioms GA08.Total.fullSummary_eq",
           "#audit_closed_axioms GA08.Total.ledgerChecked","#audit_closed_axioms GA08.Total.gateChecked"]
    (folder/"Total.lean").write_text("\n".join(lines)+"\n")
    (folder/"LedgerKernel.lean").write_text((ROOT/"notes/ga-08/LedgerKernel.lean").read_text())
    manifest={"source_factor_sha256":receipt["factor_sha256"],"summary":list(s),"shards":names,"batches":batches,"raw_sha256":digest,
              "files":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(folder.glob("*.lean"))},
              "scope":"Kernel arithmetic only; source-bound Python supplies Gram and paths."}
    (out/"export-receipt.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps(manifest,indent=2))
if __name__=="__main__": main()
