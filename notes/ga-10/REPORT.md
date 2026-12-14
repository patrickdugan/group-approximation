# GA-10: explicit conjugated-relator path witnesses

## Result

The source-bound exporter has passed its full exact witness construction step in Actions run 49330235483, tested commit a8281b49ef36c13033128d01b9e5e6239a94d80e. It generates a literal free-group product for each of the 29,905 already verified optimal transport arcs. It retains the original 21,591 coefficient classes, committed rational factor, and exact mass-weighted cost 493077219295520205 / 5000000000000. Every arc's cost is checked against the existing GA-08 declaration. This is an external exact free-group replay; the new Lean pilot is a separate qualification.

The primitive table contains 88 relators: 13 P13 rotation relations with their replayed normal-closure costs, 3 translation commutators, and 72 signed shear actions with the exact GA-04/06 costs. It uses the literal alphabet of the nine affine generators and their nine formal inverses. The exporter independently reconstructs the 133,456 forest edges and the 2,244 directed rewrite rules. No numerical matrix equality or new Gram discovery is used.

## Witness design

For a transport from u to v, a witness is a finite list of triples (relator index, inversion flag, conjugator). Each triple represents a conjugated signed relator. Free reduction of the concatenation of these atoms must equal the free reduction of u v^-1. The sum of the relator costs must equal the recorded arc distance. Unlike the previous integer ledger, the endpoints now carry explicit free-group witnesses for the claimed distance.

The Python exporter builds witness-bearing cyclic splits of all 88 primitive relators and verifies that its rule table is identical to the inherited table. It reconstructs the rotation forest with parent atoms, verifies each parent edge, and moves signed translations through rotation words by individual signed shear relations. Adjacent translation swaps use a single commutator atom; inverse cancellations are exact. It then follows the recorded rotation forest to the root and verifies the entire normalizer path and its area against the parent cost calculation.

For each coefficient class, the same finite distance graph is reconstructed from explicit normalizer paths and cheaper contextual rewrites. The deterministic shortest paths used by the inherited optimizer are recovered. Each arc path is the concatenation of concrete edge witnesses; its endpoint equality is independently tested by free reduction. Exact flow counts, weighted costs, source factor SHA-256, all 46 inherited GA-08 generated source hashes, raw polynomial digest, and the GA-06 transport receipt are checked. This keeps the earlier optimal transport unchanged.

## Lean boundary

PathKernel.lean defines integer path checks, checks both endpoint indices, verifies relator and letter ranges, expands atoms, tests the freely reduced equality, and checks the cost bound. It includes positive, reversed, contextual, composite and corrupt-path controls. Generated shards refer directly to the original GA08.Shard class and arc declarations. All 43 shards are checked in 675 batches; the complete job is gated on a first-shard pilot.

PathSoundness.lean supplies a general pointwise evaluation bridge for arbitrary assigned real Hilbert-space isometries with paired inverses. The intended conclusion for a checked path of budget B, from u to v, is

    ||U_u x - U_v x|| <= B * delta * ||x||.

The 88 primitive pointwise relator defect bounds are explicit assumptions. The proof decomposes the checked word equality into a product of conjugated defects, uses unitary invariance and triangle estimates to accumulate their costs, and multiplies on the right by the target evaluation. This directly targets the distance premise of GA08's checked_flow_bound. No exact representation of the affine presented group is assumed.

## Verification status at receipt

- Full source-bound explicit witness export: PASS, run 49330235483.
- Concrete Lean path pilot and full replay: [{"name":"pilot","id":151797068613,"status":"in_progress","conclusion":null,"steps":[{"name":"Set up job","status":"completed","conclusion":"success"},{"name":"Run actions/checkout@fbc6f3992d24b796d5a048ff273f7fcc4a7b6c09","status":"completed","conclusion":"success"},{"name":"Install pinned elan and numeric runtime","status":"completed","conclusion":"success"},{"name":"Export and verify explicit word witnesses","status":"completed","conclusion":"success"},{"name":"Kernel pilot","status":"in_progress","conclusion":null},{"name":"Run actions/upload-artifact@65c4c4a1ddee5b72f698fdd19549f0f0fb45cf08","status":"pending","conclusion":null},{"name":"Post Run actions/checkout@fbc6f3992d24b796d5a048ff273f7fcc4a7b6c09","status":"pending","conclusion":null}]}].
- Pointwise path soundness run 49330766245: [{"name":"soundness","id":151798963269,"status":"in_progress","conclusion":null,"steps":[{"name":"Set up job","status":"completed","conclusion":"success"},{"name":"Run actions/checkout@fbc6f3992d24b796d5a048ff273f7fcc4a7b6c09","status":"completed","conclusion":"success"},{"name":"Install pinned elan","status":"completed","conclusion":"success"},{"name":"Prepare Lean dependencies","status":"in_progress","conclusion":null},{"name":"Check pointwise path soundness","status":"pending","conclusion":null},{"name":"Run actions/upload-artifact@65c4c4a1ddee5b72f698fdd19549f0f0fb45cf08","status":"pending","conclusion":null},{"name":"Post Run actions/checkout@fbc6f3992d24b796d5a048ff273f7fcc4a7b6c09","status":"pending","conclusion":null}]}].
- Inherited GA-09 general semantics: PASS (10/10 axiom gates, run 49329380565).

The generated path counts and file hashes are emitted in ga10-export-receipt.json by the source-bound export. The job is still active at this receipt, so its final logs and artifact manifest have not been fetched. The new analytic pointwise theorem and the complete concrete path kernel replay must pass before they are credited as formal results. The primitive 88 defect costs still require the full connection to original affine relators in Lean; the original GA-03/04 source-bound exact arithmetic is preserved.

The GA-06 conventional threshold, eta <= 1/12000000000 with multiplier 18/5, remains unchanged. This work closes the explicit witness-generation boundary and prepares the corresponding Lean proof, rather than advertising an unconditional final theorem.

## Reproduce

    bash notes/ga-06/run.sh /tmp/ga06
    node notes/ga-08/gram-check.js .
    python3 notes/ga-08/export_ledger.py /tmp/ga10
    python3 notes/ga-10/export_paths.py /tmp/ga10
    mkdir -p /tmp/ga10/GA09
    cp notes/ga-09/GramKernel.lean /tmp/ga10/GA09/
    lake build GroupApproximation.Meta.AxiomGuard
    lake env bash notes/ga-10/compile-paths.sh /tmp/ga10 pilot
    lake env bash notes/ga-10/compile-paths.sh /tmp/ga10 full

The separate ga10-soundness.yml workflow verifies the analytic bridge with the existing Gram semantic source. No new factor search, stronger threshold claim or adaptive quantum-memory conclusion was undertaken.

## Final qualification

PASS_GA10_FULL_KERNEL was observed in the completed full kernel job 151800390937 (run 49330235483). All 55 explicit ga-10 kernel axiom gates passed (157 including inherited gates). The separate general semantic workflow passed all 9 of its own theorem gates. The complete generated-file hash manifest and CI receipt are committed here. Complete concrete path checks against 88 costed primitive relators plus pointwise path semantics. Primitive defect assumptions remain explicit.
