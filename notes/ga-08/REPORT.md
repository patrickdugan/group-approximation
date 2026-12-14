# GA-08: kernel-checked coefficient ledger and flow soundness

## Results

The complete finite arithmetic ledger of the published GA-06 certificate has passed Lean v4.32.0, with warning-as-error and classical axiom allowlist enabled. Source-bound Python replay first reconstructs the exact rational factor, support, word partition, and coefficient transports. The kernel then checks the exported finite integer data.

| Gate | Result |
|---|---:|
| Coefficient classes | 21,591 |
| Raw coefficients | 51,457 |
| Optimal transport arcs | 29,905 |
| Factor rows (241 entries each) | 161 |
| Lean shards | 43 |
| Closed batch checks (flow and summary) | 675 x 2 |
| Explicit axiom gates, including controls and aggregates | 97/97 |
| Flow soundness theorems | 5/5 |

The concrete ledger run 49306962794 (tested commit 73ce7b2117a893b720eae36bd2d02979939a1614) completed successfully, with PASS_GA08_LEDGER_KERNEL and artifact 16761919173. The 46 generated Lean source hashes are preserved in kernel-export-receipt.json; the axiom logs, artifact digest, tested commit and run identifiers are preserved in kernel-run-receipt.json. The exact summary is checked by GA08.Total.fullSummary_eq and GA08.Total.gateChecked. GA08.Total.ledgerChecked establishes that all exported classes pass the row-wise Boolean checker.

The five general flow soundness theorems in Semantic.lean passed run 49308073613 (tested commit 28a510c060694799cdfd4db653bb1f37e7155aa2), using only allowed classical axioms. The first semantic attempt failed on Boolean extraction, integer/real casts and unused simp arguments. These were repaired and the corrected proof passed. The semantic theorem checked_flow_bound connects any checked class to its vector evaluation inequality, given the actual pairwise distance inequalities. This explicit distance premise is the next proof boundary.

## Exact arithmetic

The exported checker verifies class sizes, residual roots, signed-letter bounds, nonnegative positive-mass arcs, and every individual integer flow balance. Each class contributes a residual coefficient, weighted transport cost and nine positive residual absorption charges. Lean recomputes these from literal integer data in batches of 32 classes, combines their summaries, and checks the global gates.

The exact cost is 493077219295520205 / 5000000000000 = 98615.44385910404, and the maximum of the nine residual absorption numerators is 277942128055 over denominator 10000000000000. Augmentation equals zero. The bounds C=100000 and gamma=43/250 therefore retain their arithmetic margins. Factor rows have exactly zero integer sum, and their entries and dimensions pass the declared bounds.

## Independent Gram expansion

gram-check.js separately reconstructs the raw polynomial using arbitrary precision integers and literal free cancellation. It reads the pinned GA-05 factor only. It evaluates all 58,081 ordered products using 29,161 symmetric dot products, and recomputes all 51,457 raw coefficients. The exact augmentation is zero, positive and negative masses are each 5665890724784440, and the ASCII canonical raw polynomial has SHA-256:

    73c1c475453ae5197c4428420406ffbea5b2840761462da6217520bbd25b0abd

This independent BigInt execution passed; the exact source-bound Python export in the strengthened ledger workflow (run 49307985208, tested commit 0454113fd134748535d7321d5a7f9088690492a7) also passed the Gram binding step, which compares every raw coefficient via the canonical digest. The repeated full Lean compilation has also completed successfully. All 46 generated Lean source hashes match the first run exactly. The second run verifies the complete ledger together with the independent Gram digest binding; see final-gram-bound-receipt.json.

## Scope and next gate

GA-08 proves the ledger arithmetic and a general transport-evaluation soundness theorem. The Gram expansion and group word rewrite distances remain checked by source-bound external programs; they have not been reconstructed in Lean. The checked flow soundness theorem retains the pairwise distance premises, and the analytic GA-07 interface retains the SOS decomposition premise. The spectral projection/equal-rank reversal and rounded negative-corner construction are also outstanding as a connected quantitative Lean proof. The established conventional threshold 1/12000000000 and multiplier 18/5 are unchanged.

Reproduction from the branch:

    bash notes/ga-06/run.sh /tmp/ga06
    node notes/ga-08/gram-check.js .
    python3 notes/ga-08/export_ledger.py /tmp/ga08
    lake build GroupApproximation.Meta.AxiomGuard
    lake env bash notes/ga-08/compile-ledger.sh /tmp/ga08

The generated source archive is available in Actions run 49306962794. The generator, manifest, factor binding, complete source hashes, receipts and checked semantic proofs are committed. The next stage should kernel-check the actual Gram identity, the word-path distance certificates and their assembly with the existing analytic interface. No new Gram search or stronger threshold was attempted.
