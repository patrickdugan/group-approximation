# GA-09: exact Gram expansion and complete term allocation

## Completed parent stage

GA-08's second full kernel replay, including the independent BigInt Gram digest binding, completed successfully (Actions run 49307985208). All 46 generated Lean file hashes matched the first successful run. The updated GA-08 report and final receipt are at parent commit e1100ad48f188a167a32228161ae4d8ad9926018; draft PR #6. Its 97 explicit ledger axiom gates and five soundness theorem gates remain verified.

## New certificate construction

GA-09 addresses the outstanding Gram-polynomial identity. The source-bound exporter passed in the initial pilot run 49311514812, verifying all 46 inherited generated files and the committed GA-05 factor SHA-256 b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c. It exports the following complete finite roster:

| Quantity | Count |
|---|---:|
| Factor rows | 161 |
| Factor columns | 241 |
| Upper-triangle Gram dot products | 29,161 |
| Ordered Gram contributions | 58,081 |
| Target polynomial contributions | 343 |
| Total term IDs | 58,424 |
| Raw word coefficients | 51,457 |
| Gram proof shards | 31 |
| Raw coefficient shards | 43 |
| Raw batches | 675 |
| Global term coverage buckets | 58 |
| Generated Lean files | 78 |

The source-bound exporter constructs each term ID by its actual pair of factor-column indices, or by the constant, linear and ordered quadratic contributions of A^2-(1/5)A. It partitions them among the original GA-08 raw word classes. The exact integer totals agree with the previous raw polynomial expansion and have zero augmentation. No Gram rediscovery, floating-point eigensolver, or matrix-model word equality is used.

GramKernel.lean defines literal inverse and free cancellation, dot products, triangular Gram lookup, target contributions, coefficient checks and exact term-roster checks. The generated Columns module transposes the *actual* GA08.Factors row blocks. Every GramProof shard checks its triangular rows by exact integer dot products. Every Raw shard references the *actual* GA08.Shard batch declarations and checks each raw coefficient against its assigned terms, including the reduced word of every term. The bucket proofs check the global ordered-term roster, detecting omissions and duplications. In particular the target polynomial's 343 contributions are covered by the same roster, so repeating a raw word cannot silently duplicate a target term.

## Test status and first failure

Initial pilot commit 3d427d9dae8007d4ad8bd2d4e2ea8b3a5beaebb4: the export and inherited factor checks succeeded; seven of ten small GramKernel axiom gates passed. The three roster controls failed because the well-founded List.mergeSort expression did not reduce under decide +kernel. No full Gram or raw coefficient replay was attempted after that failure. The complete job was skipped. The initial export manifest is preserved in initial-export-receipt.json.

Commit faadd2fe1e8a3f50e1b6bd62480091e256456309 replaces merge sort in the concrete checker with a structurally recursive 16-pass stable binary radix partition. All 58,424 intended term IDs are less than 2^16. The corrected kernel pilot and semantic workflow are 49312414777 and 49312414521, respectively. Both were in progress at the report receipt. The full check is gated on successful pilot completion; it has a 90-minute CI ceiling. No corrected pilot or full kernel pass is claimed here.

## Semantic boundary

GramSoundness.lean contains a general free cancellation/inverse-word evaluation argument for arbitrary assigned group operators with paired inverse letters, exact per-word term sum and word extraction lemmas, the finite Hilbert Gram square-factor identity and its nonnegativity, and the inverse-product inner identity. Its proof gates are separate from the concrete integer certificate. This new file has not yet passed its isolated Lean workflow at the report receipt.

After these gates, the remaining formal connection is the permutation/assembly theorem for the complete term roster and the scaled square-factor evaluation of the actual polynomial. The group-word path distances still need kernel-checked witnesses and an operator-norm soundness bridge. The finite spectral projection, equal-rank reversal and rounded-corner construction also remain separate obligations. The conventional GA-06 bound 1/12000000000 with multiplier 18/5 is unchanged.

## Reproduce

    bash notes/ga-06/run.sh /tmp/ga06
    node notes/ga-08/gram-check.js .
    python3 notes/ga-08/export_ledger.py /tmp/ga09
    python3 notes/ga-09/export_gram.py /tmp/ga09
    lake build GroupApproximation.Meta.AxiomGuard
    lake env bash notes/ga-09/compile-gram.sh /tmp/ga09 pilot
    lake env bash notes/ga-09/compile-gram.sh /tmp/ga09 full

The pilot checks the factor/column binding, the first eight triangular Gram rows, the first raw shard and small controls. The full replay uses the generated source archive after verifying both manifests. It does not require a new numeric discovery. The first unsuccessful kernel run is retained as a reproducible negative result.


## Continuation receipt

The second pilot (49312414777) passed all ten small kernel controls, including the structural radix checks. All individual transpose equalities were accepted, but the aggregate column check failed: simp reduced the zero-offset drop expression before using its equality. The separate semantic run (49312414521) failed at one scalar commutativity identity inside gram_energy. Its dependent nonnegativity theorem was consequently rejected by the axiom gate.

Commit 728d8c629b090725f836f8d703ab71c146eaa944 fixes the zero-column declaration at generation time and closes the scalar identity by ring normalization. The corrected semantic workflow 49329380565 succeeded: **10/10 explicit axiom gates passed**. The source blob is b1990f592bffebbbf3c9c27d30bc93d61f33fcf1. The general Gram square-factor energy identity and nonnegativity, literal free-reduction semantics, inverse-product evaluation, and checked coefficient extraction are now Lean-verified. The corrected concrete run 49329380623 passed the source-bound reconstruction and export; its latest job status at this receipt is [{"name":"pilot","id":151793994681,"status":"in_progress","conclusion":null,"steps":[{"name":"Set up job","status":"completed","conclusion":"success"},{"name":"Run actions/checkout@fbc6f3992d24b796d5a048ff273f7fcc4a7b6c09","status":"completed","conclusion":"success"},{"name":"Install pinned elan and numeric runtime","status":"completed","conclusion":"success"},{"name":"Reconstruct and bind both ledgers","status":"completed","conclusion":"success"},{"name":"Kernel pilot","status":"in_progress","conclusion":null},{"name":"Run actions/upload-artifact@65c4c4a1ddee5b72f698fdd19549f0f0fb45cf08","status":"pending","conclusion":null},{"name":"Post Run actions/checkout@fbc6f3992d24b796d5a048ff273f7fcc4a7b6c09","status":"pending","conclusion":null}]}]. Do not infer a complete concrete Gram certificate from the semantic pass.

GA-10 is developed in a separate research branch from the corrected GA-09 code, so the new word-path work does not disturb the concrete Gram replay. The original quantitative threshold is unchanged.

## Final qualification

PASS_GA09_FULL_KERNEL was observed in the completed full kernel job 151803975800 (run 49329380623). All 133 explicit ga-09 kernel axiom gates passed (227 including inherited gates). The separate general semantic workflow passed all 10 of its own theorem gates. The complete generated-file hash manifest and CI receipt are committed here. Complete integer Gram, term and roster checks plus general semantic theorems; aggregate operator assembly remains open.
