# GA-12: global transport and residual assembly

## Verified parent

GA-11 passed its complete warning-as-error Lean run 49392296189, including 20 explicit axiom gates, all 88 primitive path checks, binding to the literal twenty base relators, and both class-level flow bridge theorems. The verified parent and final kernel receipt are at 7da55cd1c7bfa9654beb93ad4bed83723d799f34. GA-09 and GA-10 full concrete and semantic checks are also complete.

## New proof source

Aggregate.lean defines a batch carrying literal flow classes and the matching path certificates. Its checker combines the existing GA08 flow predicate and GA10 path predicate. The source extracts class certificates, sums the class-level transport inequalities, proves compatibility with the merged summary's cost, augmentation and nine charge fields, and derives the global unscaled transport inequality from the original twenty literal relator defect bounds and the ledger gates.

Residual.lean develops the signed word displacement identity using the periodic paired-inverse affine assignment, the exact count of each unsigned generator in the root word, the positive-coefficient residual estimate, and summation of that estimate. Its target is a scaled lower bound on the raw polynomial quadratic form:

    inner(x, Raw(x))/5000000000000
      >= -(7/250) Energy(x) - 100000 delta ||x||^2.

The source then uses the explicit scaled SOS decomposition hypothesis to obtain

    lapSq >= (43/250) Energy(x) - 100000 delta ||x||^2.

All assertions are parameterized by arbitrary assignments of the actual literal base generators. No new Gram factor or threshold optimization was attempted. The new code has twenty explicit axiom gates planned; none should be credited from the source alone.

## Qualification and boundary

Tested source commit 4ccd08b16921bd935ea496a407bb0db03b5ad339. Isolated CI 49394717601, job 152028058103, is recorded in status-receipt.json. The local environment has no lean or lake executable. The new Lean run has not yet reached a successful conclusion at this report receipt. The report does not claim that the new statements compile or that the aggregate theorem is closed.

The next concrete step is to instantiate the batch abstraction using all 675 previously checked GA08 and GA10 batches, verify the merged summary in Lean, and connect the raw polynomial evaluation to the checked Gram term allocation. The scalar SOS identity remains an explicit hypothesis in this source. Finite spectral projection, equal-rank reversal and the rounded negative-corner construction remain separate proof obligations.

The established conventional GA-06 threshold remains eta <= 1/12000000000 and the mark bound remains 18 eta / 5.

## Replay

The branch workflow ga12-aggregate.yml regenerates the source-bound primitive table, builds the original presentation and axiom guard, checks the inherited semantic modules and finally elaborates Aggregate.lean and Residual.lean with warningAsError=true. The runner uses Lean v4.32.0 and pinned Mathlib. The previous GA-11 successful run is independent of this pending new qualification.


## Continuation: aggregate pass, residual repair, concrete batch binding

Run 49394717601 compiled Aggregate.lean and passed all ten of its axiom audits, including literal_ledger_transport. Four initial Residual.lean theorems also passed their axiom gates. The workflow failed at word_charge_bound because the general signed-displacement simplification rule kept reapplying modulo 9 to its own output. Its six dependent gates therefore failed. Commit 08c6da3bd9e53972d5a833c16608c0954e5273a5 replaces that unbounded simplifier call with a single List.map_congr_left equality and a directed rewrite; theorem statements and constants are unchanged. The corrected run is 49396705672.

The new export_concrete.py and compile-concrete.sh bind every previously checked GA08 coefficient batch to the corresponding GA10 path batch. The exporter checks the exact inherited SHA-256 file manifests (46 files in each), the common raw polynomial digest, the complete summary, and the byte equality of the GA10 relator table with GA11's verified primitive table. It generates 43 wrapper modules and a concrete total module. Each batch constructor references the original declarations; the new proof reuses their existing Boolean checks and integer summary theorems. The total module targets ledgerChecked, summary_eq, gateChecked, exactCost, exactAugmentation and exact_transport. It preserves all 675 batches, 21,591 classes and 29,905 arcs, with exact unscaled cost 493077219295520205. It does not add a caller-supplied transport cost or pairwise distance hypothesis.

The new source and independent CI are committed at e17990062b07274b324a99c37a88f1e24b3b1c69. The concrete qualification run is 49397068419. At the continuation receipt both corrected jobs were still active; neither the residual repair nor the new concrete total theorem is claimed to have passed. The initial Aggregate module is kernel checked, including its global transport theorem conditional on batch and summary checks.

For a fresh concrete replay:

    node notes/ga-08/gram-check.js .
    python3 notes/ga-08/export_ledger.py /tmp/ga12-concrete
    python3 notes/ga-10/export_paths.py /tmp/ga12-concrete
    python3 notes/ga-12/export_concrete.py /tmp/ga12-concrete

The branch workflow ga12-concrete.yml prepares the remaining inherited sources, builds the actual literal presentation and checks the new modules. Its pilot checks the first shard before attempting all 43. The final SOS evaluation identity still requires the Gram-term roster to be assembled with these exact same raw ledger declarations. Spectral/corner work is still outstanding. No new numerical threshold or factor was introduced.


## Successful residual qualification and concrete manifest repair

Run 49396705672 passed all twenty GA12 Aggregate and Residual axiom gates with warning-as-error enabled. The complete signed-word estimate, global residual charge bound, scaled raw polynomial lower bound and conditional SOS gap theorem are now kernel checked. The final log and source blob identifiers are recorded in aggregate-kernel-receipt.json.

The first concrete run 49397068419 regenerated both inherited certificates and matched all 92 generated source hashes. Its exporter then stopped at a manifest metadata mismatch: GA08 stores an ordered list of shard names, whereas GA10 stores the integer count. Commit 182e00185538ae38d23d93aec0b2646dea3b43ee fixes the schema mismatch and checks the exact roster of all 43 names in both hash manifests. This preserves all numerical values and inherited data. Corrected concrete run 49399011165 remains a separate qualification. No complete concrete theorem is claimed until that run passes.
