# GA-14 closeout goal

Resume the group-approximation fork at https://github.com/patrickdugan/group-approximation/tree/9f8d29ca705e0bf3d7cf1d71adbb7c45fda76a37/notes/ga-13 (research/ga-13; the subsequent report-only commit contains the handoff and status receipts). Read AGENTS.md wherever present. Use Lean 4.32.0, the pinned Mathlib revision, and the existing classical axiom guard. The user has authorized shareable research branch commits and draft PR updates. Keep all data public/synthetic; do not merge upstream.

## Evidence to start from

GA09 concrete Gram: https://github.com/patrickdugan/group-approximation/tree/9717dd23fd4f0990747b2525c863c0bf54619646/notes/ga-09 ; full CI 49329380623 and semantics 49329380565 passed.
GA10 concrete paths: https://github.com/patrickdugan/group-approximation/tree/af027ecc4afe7f897cf696b5108398e2a6bd0ce7/notes/ga-10 ; full CI 49330235483 and semantics 49330766245 passed.
GA11 literal primitive and flow: https://github.com/patrickdugan/group-approximation/tree/7da55cd1c7bfa9654beb93ad4bed83723d799f34/notes/ga-11 ; run 49392296189 passed 20 gates.
GA12 aggregate/residual: https://github.com/patrickdugan/group-approximation/tree/5eb4d7c70c94eb7465fbcc7623e3c30ba51d8933/notes/ga-12 ; run 49396705672 passed 20 gates. Concrete run 49399011165 passed 43 wrappers/86 gates and timed out in Concrete.lean.
GA13 TermAssembly: run 49472913450 passed 10 gates; RosterGrid: four clean gates in 49473251266. The same run failed the first SOSIdentity attempt. Inspect corrected run 49473851700. Concrete roster source export passed in 49473536273; check the final status before crediting its theorem. The independent exact SOS controls passed eight trials and the roster mutation control.

## Fixed acceptance target

For the literal original presentation, close the finite-dimensional marked-word theorem for operator-norm relator defect eta <= 1/12000000000, with marked word defect <= 18 eta/5. Intermediate target is ||Ax||^2 >= (43/250) <x,Ax> - 100000 delta ||x||^2, where A is the signed affine Laplacian and delta is the base relator defect. The factor has 161 rows and 241 columns with denominator 10^6. Raw polynomial denominator is 5*10^12; 58,424 indexed terms, 51,457 raw coefficients, 21,591 classes, 29,905 paths, 675 batches, 43 shards, 58 coverage buckets. Preserve exact transport numerator 493077219295520205 and maximum residual charge 277942128055. Do not search for a new factor or smaller defect threshold until the endpoint is closed.

## Execution plan

1. Close corrected GA13 SOSIdentity and concrete roster gates. Repair Lean elaboration based on logs; keep all hypotheses explicit. If the generated row/column proof expands large literals, use the already verified grid_roster_perm and small symbolic per-index equality lemmas. Check the canonical range is exactly 57 blocks of 1024 and one block of 56. Use the existing artifact and verify all 124 inherited source hashes.
2. Fix GA12.Concrete.lean timeout by composing proved shard predicates and summaries with generic list-flatMap and merge lemmas. Avoid definitional reduction of the full 21,591-class data. Separate summary/gate and exact transport into modules; use bounded heartbeats and collect per-module runtime. Reuse all 86 clean wrapper gates. Confirm the raw-evaluation order is exactly the GA09 class/term order. Do not duplicate the literal data to obtain an easier proof.
3. Compose checked_batch_eval over all actual 675 allocation batches and connect fullRoster_perm to canonical evalIds. Discharge the concrete Gram-entry premise of canonical_sos using the checked triangular Gram rows and column factor (dot product -> finite real sum). No caller-supplied polynomial identity or roster premise may remain in the final literal affine-gap theorem. Prove the actual signed Laplacian energy and scale constants. Use exact synthetic controls for algebra sanity, not as theorem evidence.
4. Close the finite spectral band and low/high projection inequalities, equal-rank reversal for a unitary on a fixed finite Hilbert space, the corner rounding and anticommutator trace argument. Reuse the original repository corner and projection lemmas where they match; audit every premise and prove the quantitative versions. Establish the correct normalized Hilbert-Schmidt versus operator-norm bounds, including nonempty negative corner. The final theorem must quantify over the literal unitary assignments with all 41 physical relator bounds, with no additional ad hoc hypotheses.
5. Stop after a bounded qualification campaign. If the final endpoint remains open, publish the largest kernel-checked prefix and exact obstruction (Lean diagnostic, timeout, missing lemma or mathematically unproved premise). Never claim a new closed theorem from a source file or numeric control. Record allowed axiom closures, exact source hashes, CI runs, and source archive digests. Make a clean commit and non-force push to the appropriate research branch; verify remote commit and bundle. Open/update draft PR and provide commit-pinned GitHub URI, test status, and next goal.

## Application pilot after closeout

Run only the portable certificate-engine pilot first. Compare all-to-root, greedy and min-cost coefficient transport on small new algebraic rewrite systems and one already verified GA ledger subset. Check exact semantic preservation, cost, certificate bytes, verifier runtime and mutation rejection. A failed generalization is a valid result. Keep actual model and quantum applications separate from the literal marked-group theorem.


## Latest continuation

The second SOSIdentity attempt (49473851700) failed on a scalar inner-product identity and an unnecessary tactic combinator. Commit 9f8d29ca705e0bf3d7cf1d71adbb7c45fda76a37 adds explicit inner_smul_right and replaces the combinator; qualification 49476716958 is pending at this receipt. Concrete roster run 49473536273 passed source regeneration, but the kernel qualification is still active at this receipt. Do not claim either gate has passed without checking its conclusion. GA12 concrete wrappers passed 86 gates; the final module timed out. The original GA02 theorem, GA09/10 concrete certificates, GA11 primitive bridge, GA12 general aggregate/residual and GA13 general term and grid semantics are verified. No new threshold is claimed.
