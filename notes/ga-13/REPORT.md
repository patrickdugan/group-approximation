# GA-13: semantic assembly of the checked Gram term roster

GA-12's general transport and residual module has passed all twenty explicit axiom gates (run 49396705672). The final parent receipt is at 5eb4d7c70c94eb7465fbcc7623e3c30ba51d8933. The corrected concrete GA12 run 49399011165 passed the source-bound regeneration and wrapper export, with Lean qualification separate.

TermAssembly.lean targets the remaining link between the GA09 integer allocation certificate and the raw vector evaluation used in GA12. For each checked word coefficient, it rewrites every assigned term to that word using checked_term_word and sums the integer contributions using checked_coefficient_sum. An induction on the aligned word, coefficient, and term-ID lists connects this identity to the actual range-indexed rawEval definition. A second induction assembles complete batches.

The roster checker uses structural radix partition. The new source proves each radix pass is a permutation (via the existing list filter partition theorem), composes these facts through the fold, derives a permutation from any checked coverage bucket, and proves evaluation invariant under permutation of term IDs. The intended batch-level result is that rawSum equals the evaluation of every canonical term ID whenever the batch allocation is checked and its roster is a permutation of the full range. For the complete concrete certificate the roster has 58,424 terms and 51,457 raw coefficients.

These are ten new explicit axiom-gated theorem sources, submitted at feb1540019854e563730f722695edbf99e3bb183. CI run 49399542191 is the separate Lean qualification. The actual global roster permutation across all 43 shards and 58 coverage buckets, the Gram dot-product and scaled Laplacian evaluation identity, and the final spectral/corner assembly are outstanding. The general batch theorem explicitly retains its roster-permutation premise. This report does not claim the new source has compiled until its CI passes.

The proof changes no factor, cost or defect threshold. No fresh optimization or adaptive-memory claim is made.

Reproduce using the branch-scoped ga13-assembly.yml workflow. It regenerates the exact original-relator table, builds the pinned literal presentation and checks the inherited semantic sources and TermAssembly.lean using warningAsError=true.
