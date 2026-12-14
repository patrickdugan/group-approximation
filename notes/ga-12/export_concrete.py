"""Bind GA08's exact classes and GA10's explicit paths to GA12.Aggregate.

The exporter emits no new coefficient values or path witnesses. Every batch
references the actual inherited Lean declarations, and every proof uses their
checked equations. The two inherited source manifests must match byte-for-byte.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXPECTED = [21591, 51457, 29905, 0, 493077219295520205,
            [277923221250, 277942128055, 277268090790,
             275526879525, 275773567550, 274705100320,
             91858195280, 92259593540, 92014386700]]

def arr(xs):
    return "[" + ", ".join(xs) + "]"

def lit(n):
    return f"({n})" if n < 0 else str(n)

def summary_lit(s):
    return "⟨" + ", ".join([*(lit(n) for n in s[:5]), arr(map(str, s[5]))]) + "⟩"

def write(folder, name, lines):
    p = folder / (name + ".lean")
    p.write_text("\n".join(lines) + "\n")
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read_manifest(out, sub, path):
    m = json.loads((ROOT / path).read_text())
    for name, digest in m["files"].items():
        p = out / sub / name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, (sub, name)
    return m

def main():
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    a = p.parse_args()
    out = a.out.resolve()
    folder = out / "GA12"
    folder.mkdir(parents=True, exist_ok=True)
    m8 = read_manifest(out, "GA08", "notes/ga-08/gram-bound-export-receipt.json")
    m10 = read_manifest(out, "GA10", "notes/ga-10/final-export-receipt.json")
    assert m8["summary"] == EXPECTED
    # GA08 records the ordered names, GA10 records the shard count.
    names = [f"Shard{i:03d}" for i in range(43)]
    assert m8["shards"] == names and m10["shards"] == len(names)
    for manifest in (m8, m10):
        assert sorted(n[:-5] for n in manifest["files"]
                      if re.fullmatch(r"Shard\d{3}\.lean", n)) == names
    assert m8["batches"] == m10["batches"] == 675
    assert m8["raw_sha256"] == m10["raw_sha256"]
    assert m10["stats"]["weighted_cost"] == EXPECTED[4]
    assert (out/"GA10/Table.lean").read_bytes() == (ROOT/"notes/ga-11/PrimitiveTable.lean").read_bytes()
    files = {}
    total = 0
    qualified = []
    for name in m8["shards"]:
        src8 = (out/"GA08"/(name+".lean")).read_text()
        src10 = (out/"GA10"/(name+".lean")).read_text()
        rows = re.findall(r"^theorem (b\d+)_sum : summarize \1 = (⟨[^\n]+⟩) := by decide \+kernel$", src8, re.M)
        ids = [int(n[1:]) for n,_ in rows]
        assert ids == list(range(len(ids))) and 0 < len(ids) <= 16
        assert re.findall(r"^theorem p(\d+)_ok :", src10, re.M) == [str(i) for i in ids]
        assert re.findall(r"^theorem b(\d+)_ok :", src8, re.M) == [str(i) for i in ids]
        ns = "Bound" + name[5:]
        qualified.append("GA12." + ns)
        lines = ["import GA12.Aggregate", f"import GA08.{name}", f"import GA10.{name}",
                 "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
                 f"namespace GA12.{ns}", "open GA12.Aggregate GA08.Ledger"]
        batches=[];checks=[];summaries=[];eqs=[]
        for i, (_, val) in zip(ids, rows):
            bn=f"batch{i}"
            batches.append(bn);checks.append(bn+"_ok");summaries.append(val)
            eqs.append(bn+"_summary")
            lines += [
                f"def {bn} : Batch := ⟨GA08.{name}.b{i}, GA10.{name}.p{i}⟩",
                f"theorem {bn}_ok : batchOK {bn} = true :=",
                f"  congrArg₂ (fun a b : Bool => a && b) GA08.{name}.b{i}_ok GA10.{name}.p{i}_ok",
                f"theorem {bn}_summary : summarize {bn}.classes = {val} :=",
                f"  GA08.{name}.b{i}_sum"]
        total += len(ids)
        lines += [
            f"def batches : List Batch := {arr(batches)}",
            "theorem batchesChecked : ledgerOK batches = true := by",
            "  simp [ledgerOK, batches, "+", ".join(checks)+"]",
            f"def summaries : List Summary := {arr(summaries)}",
            "theorem summaries_eq : batches.map (fun b => summarize b.classes) = summaries := by",
            "  simp only [batches, summaries, List.map_cons, List.map_nil, "+", ".join(eqs)+"]",
            f"end GA12.{ns}",
            f"#audit_closed_axioms GA12.{ns}.batchesChecked",
            f"#audit_closed_axioms GA12.{ns}.summaries_eq"]
        files[ns+".lean"] = write(folder, ns, lines)
    assert total == 675
    s = summary_lit(EXPECTED)
    lines = [*(f"import {n}" for n in qualified),
             "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
             "namespace GA12.Concrete",
             "open GA12.Aggregate GA08.Ledger GA10.Soundness",
             "open GroupApproximation.LiteralNonMFPresentation",
             f"def shardBatches : List (List Batch) := {arr(n+'.batches' for n in qualified)}",
             "def batches : List Batch := shardBatches.flatten",
             f"def shardSummaries : List (List Summary) := {arr(n+'.summaries' for n in qualified)}",
             "theorem ledgerChecked : ledgerOK batches = true := by",
             "  unfold ledgerOK batches",
             "  rw [List.all_flatten]",
             f"  change ({arr('ledgerOK '+n+'.batches' for n in qualified)} : List Bool).all id = true",
             "  simp ["+", ".join(n+".batchesChecked" for n in qualified)+"]",
             "theorem summaries_eq : batches.map (fun b => summarize b.classes) = shardSummaries.flatten := by",
             "  unfold batches",
             "  rw [List.map_flatten]",
             "  simp only [shardBatches, shardSummaries, List.map_cons, List.map_nil, "+", ".join(n+".summaries_eq" for n in qualified)+"]",
             f"def expectedSummary : Summary := {s}",
             "theorem summary_eq : bundleSummary batches = expectedSummary := by",
             "  unfold bundleSummary",
             "  rw [summaries_eq]",
             "  decide +kernel",
             "theorem gateChecked : gate (bundleSummary batches) = true := by",
             "  rw [summary_eq]",
             "  decide +kernel",
             "theorem exactCost : totalCost (allClasses batches) = 493077219295520205 := by",
             "  rw [← bundle_cost, summary_eq]",
             "  rfl",
             "theorem exactAugmentation : totalAug (allClasses batches) = 0 := by",
             "  rw [← bundle_aug, summary_eq]",
             "  rfl",
             "section",
             "variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]",
             "theorem exact_transport (F : BaseGenerator → E ≃ₗᵢ[ℝ] E)",
             "    (δ : ℝ) (hδ : 0 ≤ δ)",
             "    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ) (x : E) :",
             "    ‖rawSum (affineU F) (allClasses batches) x -",
             "      resSum (affineU F) (allClasses batches) x‖ ≤",
             "        (493077219295520205 : ℝ) * δ * ‖x‖ := by",
             "  have h := total_transport F δ hδ hbase (allClasses batches)",
             "    (ledger_class_certificate batches ledgerChecked) x",
             "  rw [exactCost] at h",
             "  exact h",
             "end",
             "end GA12.Concrete",
             "#audit_closed_axioms GA12.Concrete.ledgerChecked",
             "#audit_closed_axioms GA12.Concrete.summaries_eq",
             "#audit_closed_axioms GA12.Concrete.summary_eq",
             "#audit_closed_axioms GA12.Concrete.gateChecked",
             "#audit_closed_axioms GA12.Concrete.exactCost",
             "#audit_closed_axioms GA12.Concrete.exactAugmentation",
             "#audit_axioms GA12.Concrete.exact_transport"]
    files["Concrete.lean"] = write(folder, "Concrete", lines)
    receipt = {"status":"PASS_GA12_CONCRETE_EXPORT", "inherited_ledger_files":len(m8["files"]),
               "inherited_path_files":len(m10["files"]), "shards":len(qualified),
               "batches":total,"summary":EXPECTED,"raw_sha256":m8["raw_sha256"],
               "generated_files":files,"scope":"Actual inherited batch and path checks; global concrete transport and summary. Gram operator identity remains separate."}
    (out/"ga12-concrete-export.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))
if __name__ == "__main__":
    main()
