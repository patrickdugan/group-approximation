# GA-13: semantic assembly of the checked Gram term roster

GA-12's general transport and residual module has passed all twenty explicit axiom gates (run 49396705672). The final parent receipt is at 5eb4d7c70c94eb7465fbcc7623e3c30ba51d8933. The corrected concrete GA12 run 49399011165 passed the source-bound regeneration and wrapper export, with Lean qualification separate.

TermAssembly.lean targets the remaining link between the GA09 integer allocation certificate and the raw vector evaluation used in GA12. For each checked word coefficient, it rewrites every assigned term to that word using checked_term_word and sums the integer contributions using checked_coefficient_sum. An induction on the aligned word, coefficient, and term-ID lists connects this identity to the actual range-indexed rawEval definition. A second induction assembles complete batches.

The roster checker uses structural radix partition. The new source proves each radix pass is a permutation (via the existing list filter partition theorem), composes these facts through the fold, derives a permutation from any checked coverage bucket, and proves evaluation invariant under permutation of term IDs. The intended batch-level result is that rawSum equals the evaluation of every canonical term ID whenever the batch allocation is checked and its roster is a permutation of the full range. For the complete concrete certificate the roster has 58,424 terms and 51,457 raw coefficients.

These are ten new explicit axiom-gated theorem sources, submitted at feb1540019854e563730f722695edbf99e3bb183. CI run 49399542191 is the separate Lean qualification. The actual global roster permutation across all 43 shards and 58 coverage buckets, the Gram dot-product and scaled Laplacian evaluation identity, and the final spectral/corner assembly are outstanding. The general batch theorem explicitly retains its roster-permutation premise. This report does not claim the new source has compiled until its CI passes.

The proof changes no factor, cost or defect threshold. No fresh optimization or adaptive-memory claim is made.

Reproduce using the branch-scoped ga13-assembly.yml workflow. It regenerates the exact original-relator table, builds the pinned literal presentation and checks the inherited semantic sources and TermAssembly.lean using warningAsError=true.


## Handoff qualification receipt

The corrected TermAssembly source (8cecb7dac1157bf9d9fead85172d7b62b21b3908) passed all ten axiom gates in run 49472913450. The initial failure was a list coercion ambiguity, resolved with explicitly typed integer map functions. RosterGrid.lean also passed all four gates in run 49473251266. In particular grid_roster_perm now proves, for arbitrary finite rectangular arrays of lists, that replacing each row and column by its checked permutation preserves the full multiset of term IDs. This uses count equality and interchange of finite sums, avoiding a single 58,424-element sort.

The concrete roster generator verifies all 78 GA09 generated source hashes and its workflow also verifies all 46 GA08 source hashes. It references all 43 existing shard rosters, their 2,494 bucket cells, and the 58 checked coverage buckets. The pinned artifact is from successful GA09 run 49329380623. Run 49473536273 passed artifact download and complete source-bound roster generation. The generated Lean global permutation proof remains subject to its own kernel compilation. The 57 complete 1,024-term buckets plus the final 56-term bucket cover all 58,424 terms.

SOSIdentity.lean develops the signed Laplacian, its energy and squared expansion, rectangular indexing, the canonical term scalar expansion, and the scaled SOS identity. The first Lean attempt passed the rectangular sum, symmetry, and inner-evaluation gates, then failed in the remaining scalar proofs. The errors were double-inverse reduction, orientation of real inner products, explicit coercion of an inverse product, inference of the rectangular summand, and one unused simp argument. Commit e0ded212ec8893d72b920bccba23e2a7e09d5933 repairs those reported failures; its CI run 49473851700 is not yet qualified. The theorem still takes a Gram-entry equality with a finite real factor as a premise. An independent BigInt control program uses the published 161-by-241 rational factor, all 58,424 terms, and eight signed-permutation operator assignments in dimensions 2 through 9. All exact scaled identities passed. A synthetic 43-by-58 roster test passed and its duplicate/omission control was rejected. These controls check algebra and multiplicities, not the formal theorem or the approximate group obstruction.

GA12's concrete run 49399011165 passed all 43 wrapper modules and their 86 explicit axiom gates. The global Concrete.lean module was cancelled at the job time limit after all wrappers had finished. It produced no final theorem gate; the concrete global transport remains open. Use opaque/abstract composition and small shard summaries rather than normalizing the literal full ledger during elaboration.

The source-bound GA09 and GA10 complete kernel results and GA11 and GA12 general semantic results remain intact. The exact constants and rational factor are unchanged. The final quantitative marked-group theorem remains a conventional proof with separately qualified components. See HANDOFF.md for the bounded continuation and APPLICATIONS.md for recommended research uses.


## Latest continuation

The second SOSIdentity attempt (49473851700) failed on a scalar inner-product identity and an unnecessary tactic combinator. Commit 9f8d29ca705e0bf3d7cf1d71adbb7c45fda76a37 adds explicit inner_smul_right and replaces the combinator; qualification 49476716958 is pending at this receipt. Concrete roster run 49473536273 passed source regeneration, but the kernel qualification is still active at this receipt. Do not claim either gate has passed without checking its conclusion. GA12 concrete wrappers passed 86 gates; the final module timed out. The original GA02 theorem, GA09/10 concrete certificates, GA11 primitive bridge, GA12 general aggregate/residual and GA13 general term and grid semantics are verified. No new threshold is claimed.
