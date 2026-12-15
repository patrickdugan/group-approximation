"""Concrete global roster permutation using the already verified GA09 shards.

No coefficients are regenerated here. Verify the complete generated-source
manifest, then refer to the actual row/bucket declarations and their proofs.
"""
import argparse,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
M,N=43,58
TERMS=58424
WIDTH=1024
def arr(xs):return "["+", ".join(xs)+"]"
def array(xs):return "#"+arr(xs)
def write(folder,name,lines):
    p=folder/(name+".lean")
    p.write_text("\n".join(lines)+"\n")
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);a=p.parse_args()
    out=a.out.resolve();folder=out/"GA13";folder.mkdir(parents=True,exist_ok=True)
    m=json.loads((ROOT/"notes/ga-13/inherited-ga09-export.json").read_text())
    assert m["raw_shards"]==M and m["coverage_buckets"]==N and m["total_terms"]==TERMS
    for n,d in m["files"].items():
        assert hashlib.sha256((out/"GA09"/n).read_bytes()).hexdigest()==d,n
    raw=[f"GA09.Raw{i:03d}" for i in range(M)]
    total=(out/"GA09/Total.lean").read_text()
    assert re.findall(r"^theorem bucket(\d{3})_checked :",total,re.M)==[f"{j:03d}" for j in range(N)]
    for i in range(M):
        src=(out/"GA09"/f"Raw{i:03d}.lean").read_text()
        assert re.findall(r"^def bucket(\d{3}) : List Nat",src,re.M)==[f"{j:03d}" for j in range(N)]
        assert "theorem roster_eq : rosterSort roster = buckets.flatten" in src
    lines=["import GA09.Total","import GA13.RosterGrid",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 8000000",
           "namespace GA13.ConcreteRoster","open GA09.Gram GA13.RosterGrid",
           f"def cells : Array (Array (List Nat)) := {array(array(q+f'.bucket{j:03d}' for j in range(N)) for q in raw)}",
           f"def grid (i : Fin {M}) (j : Fin {N}) : List Nat := ((cells[i.val]?.getD #[])[j.val]?.getD [])",
           f"def rawRows : Array (List Nat) := {array(q+'.roster' for q in raw)}",
           f"def rows (i : Fin {M}) : List Nat := rawRows[i.val]?.getD []",
           f"def cols (j : Fin {N}) : List Nat := List.range' (j.val * {WIDTH}) (min {WIDTH} ({TERMS} - j.val * {WIDTH}))"]
    row_ths=[];col_ths=[]
    for i,q in enumerate(raw):
        rn=f"row{i:03d}"
        row_ths.append(rn)
        lines += [
          f"theorem {rn}_eq : List.ofFn (grid ({i} : Fin {M})) = {q}.buckets := by rfl",
          f"theorem {rn} : (rows ({i} : Fin {M})).Perm (List.ofFn (grid ({i} : Fin {M}))).flatten := by",
          f"  rw [{rn}_eq]",
          f"  exact checked_shard_perm {q}.roster {q}.buckets {q}.roster_eq"]
    for j in range(N):
        cn=f"column{j:03d}";col_ths.append(cn)
        vals=arr(q+f".bucket{j:03d}" for q in raw)
        start=j*WIDTH;count=min(WIDTH,TERMS-start)
        lines += [
          f"theorem {cn}_eq : List.ofFn (fun i => grid i ({j} : Fin {N})) = {vals} := by rfl",
          f"theorem {cn} : ((List.ofFn fun i => grid i ({j} : Fin {N})).flatten).Perm (cols ({j} : Fin {N})) := by",
          f"  rw [{cn}_eq]",
          f"  exact checked_column_range {start} {count} {vals} GA09.Total.bucket{j:03d}_checked"]
    lines += [
      f"theorem rowPerm (i : Fin {M}) : (rows i).Perm (List.ofFn (grid i)).flatten := by",
      "  fin_cases i", *("  · exact "+n for n in row_ths),
      f"theorem colPerm (j : Fin {N}) : ((List.ofFn fun i => grid i j).flatten).Perm (cols j) := by",
      "  fin_cases j", *("  · exact "+n for n in col_ths),
      f"theorem colRanges_eq : List.ofFn cols = chunkRanges 0 {WIDTH} 57 ++ [List.range' 58368 56] := by rfl",
      "theorem columnCoverage : (List.ofFn cols).flatten = List.range nTerms := by",
      "  rw [colRanges_eq, List.flatten_append, chunkRanges_flatten]",
      "  change List.range' 0 58368 ++ List.range' 58368 56 = List.range nTerms",
      "  rw [List.range_eq_range']",
      "  exact List.range'_append_1 (s := 0) (m := 58368) (n := 56)",
      "def fullRoster : List Nat := (List.ofFn rows).flatten",
      "theorem fullRoster_perm : fullRoster.Perm (List.range nTerms) := by",
      "  have h := grid_roster_perm grid rows cols rowPerm colPerm",
      "  rw [columnCoverage] at h",
      "  exact h",
      "end GA13.ConcreteRoster",
      "#audit_closed_axioms GA13.ConcreteRoster.columnCoverage",
      "#audit_closed_axioms GA13.ConcreteRoster.fullRoster_perm"]
    files={"ConcreteRoster.lean":write(folder,"ConcreteRoster",lines)}
    receipt={"status":"PASS_GA13_ROSTER_SOURCE_EXPORT","ga09_file_hashes_verified":len(m["files"]),
             "rows":M,"columns":N,"cells":M*N,"terms":TERMS,
             "row_proofs":M,"column_proofs":N,"generated_files":files,
             "scope":"Generator checks inherited source bindings; Lean must still qualify the generated proof."}
    (out/"ga13-roster-export.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":main()
