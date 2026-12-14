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
