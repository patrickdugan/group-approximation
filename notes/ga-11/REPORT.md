# GA-11: primitive defect witnesses from the literal twenty-relator presentation

## Completed inherited qualification

GA-09's complete concrete Gram kernel and general semantics have passed (runs 49329380623 and 49329380565). The final receipt at 9717dd23fd4f0990747b2525c863c0bf54619646 records 133 new explicit kernel axiom gates and 10 semantic gates. The complete roster has 58,424 terms and 51,457 raw coefficients.

GA-10's complete explicit-path kernel and general pointwise semantics have passed (runs 49330235483 and 49330766245). The final receipt at af027ecc4afe7f897cf696b5108398e2a6bd0ce7 records 55 new explicit concrete kernel axiom gates and nine semantic gates. It covers all 29,905 paths, with 121,741 conjugated costed-relator atoms, maximum 22 atoms per arc, 34,176 graph steps, and the original exact mass-weighted rewrite budget. This kernel result assumes the 88 primitive defect costs.

## GA-11 exact witness construction: PASS

Every primitive relator in the GA-10 table has now been substituted into the original six-generator base alphabet x,y,z,v1,v2,v3 and expressed as a product of conjugates of the literal twenty original relators, each with cost one. The proof is an exact word identity in the free group. The complete witness data and generator are committed; they require no numerical optimization or matrix model.

| Quantity | Count |
|---|---:|
| Original base relators | 20 |
| Primitive relations | 88 |
| P13 rotation relations | 13 |
| Original translation commutators | 3 |
| Signed shear covariance relations | 72 |
| Original direct rotation trace steps | 454 |
| Derived rotation consequence steps | 12 |
| Expanded rotation atoms | 893 |
| Signed shear atoms | 2,448 |
| Total unit-cost original-relator atoms | 3,344 |
| Largest witness | 219 |
| Negative controls | 2/2 |

The rotation exporter uses the existing 42 pinned source trace files. A derived step is expanded by substituting the already checked conjugated-relator product, reversing and inverting its atoms when necessary and conjugating the whole product by the step conjugator. Each constituent step and complete rotation relation are replayed by free reduction. The signed shear exporter uses torsion to replace inverse rotations on both sides of a conjugation, substitutes each signed translation letter using the literal nine conjugation relators, and sorts translation letters using signed commutator atoms. It then checks the target-first ordering and exact cost of the actual GA-10 primitive relation. All 88 endpoint identities and costs are verified. Dropping an atom and inverting an atom are rejected by the mutation gates.

The separate source-bound CI regeneration passed. It checks all GA-03 source blob IDs, reruns the source trace and covariance audits, rebuilds all witnesses, checks byte equality to the committed Lean data and compares the generated primitive-table SHA-256 to GA-10's actual Table.lean. The staged connector replay independently reconstructs the final data from its stored source-derived rotation and shear witnesses, and matched both remotely fetched Lean files byte-for-byte.

## Lean connection

Primitive.lean checks all 88 paths using GA10.Path.checkPath and verifies paired inverse images. Its literal_table theorem is intended to bind the original relator list to GroupApproximation.LiteralNonMFPresentation.baseRelatorList through the free group, accounting for the different generator ordering. The primitive_bound and literal_primitive_bounds theorems then transfer the GA-10 primitive defect hypotheses to arbitrary assigned Hilbert isometries whose actual original relator defects are bounded by delta. They do not require a representation factoring through the presented group. literal_path_bound composes this with the verified GA-10 path soundness theorem.

FlowBridge.lean extracts each checked arc's path from the class certificate and combines literal_path_bound with GA08.Ledger.checked_flow_bound. Its intended result is the class-level coefficient cancellation bound directly in terms of the original literal base relators, with the finite flow and path checks as explicit premises.

The new proof modules are submitted to the isolated Lean workflow, including the actual upstream literal presentation build. At this receipt the exact regeneration is complete; the new Lean gate is in_progress (conclusion pending). No new kernel theorem is credited until the corresponding workflow passes. The previous GA-09 and GA-10 kernel passes are already complete.

The remaining work is to combine these local class bounds across the entire checked ledger, assemble the rational Gram and roster identities in the operator proof, and connect finite-dimensional spectral projections, equal-rank reversal and the rounded negative corner. The GA-06 conventional quantitative threshold and multiplier remain 1/12000000000 and 18/5. No new threshold search was undertaken.

## Reproduce

    node notes/ga-03/replay-rotation.js .
    node notes/ga-04/verify.js .
    node notes/ga-11/export_primitives.js . /tmp/ga11

The exact generator, all original-relator witnesses, primitive table, source-derived ledgers and receipt are committed. The branch-scoped workflow ga11-primitive.yml compiles the original presentation and checks the primitive and coefficient-flow proof files under the existing classical-axiom guard. No protected data or credentials are used.


## First Lean qualification and correction

Run 49391610979 built the actual upstream LiteralNonMFPresentation and elaborated the complete primitive bridge. All 88 concrete checks were accepted and all 18 explicit GA11.Primitive axiom reports were clean, including literal_table, primitive_bound, literal_primitive_bounds and literal_path_bound. The build nevertheless failed under warningAsError because Nat.mod_mod was redundantly listed in two simp calls. The corrected proof removes just those two arguments (commit 8d484367c1e4bbc27a9bd6271f34cf166e66202a); the proof's statements and certificate data are unchanged. Corrected full workflow 49392296189 also includes the new FlowBridge file. At this receipt it is still running. Full CI success is therefore not claimed. The initial axiom reports and exact failure classification are preserved in verification-manifest.json.

The final GA-09 and GA-10 reports and generated artifact hash manifests were published separately on their research branches; GA-11 descends from the final GA-10 receipt commit.

## Final qualification

Corrected run 49392296189 completed successfully with warning-as-error enabled. All 20 explicit GA-11 axiom gates passed, including both FlowBridge theorems. All 88 concrete primitive paths and the literal free-group relator table are kernel checked. The actual literal base presentation discharges every GA-10 primitive cost premise and the class-level transport bound. The five proof and certificate source blobs match tested commit 8d484367c1e4bbc27a9bd6271f34cf166e66202a. The final log artifact and its digest are recorded in final-kernel-receipt.json. Global summation, Gram evaluation assembly and the spectral/corner theorem remain open.
