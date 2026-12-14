# GA-07: kernel-checked analytic interface for the GA-06 estimate

## Verified result

The analytic bridge in Analytic.lean elaborates with warningAsError=true on Lean v4.32.0, with 13/13 explicit transitive axiom gates passing. Tested commit 83b89e215ff03b1dd382e73d7932bb2670496b68; source blob 1efae9b388400968cc4f024bd3766b0fae20368c; Actions run 49293994770, job 151668454593. The two purely algebraic anticommutator identities have empty axiom closures. The other eleven audited theorems use only the three classical Lean axioms (propext, Classical.choice, Quot.sound).

The first two runs failed on proof elaboration; the final run repaired the Cauchy induction, function composition reduction and residual summation and passed all gates. The original endpoint check in GA-02 is separate.

## The analytic interface

- Literal isometric word evaluation, including the norm identity, displacement telescoping and squared length-times-energy bound; inverse letter displacement equality.
- Exact coefficient flow identity and norm estimate for finite nonnegative transports. The hypothesis is a feasible flow with a bound on each transported pair; shortest-path optimality is not needed.
- Equal-norm real polarization and augmentation-zero residual absorption, with an explicit per-generator positive-coefficient budget.
- Scalar quadratic-gap assembly from a stated SOS decomposition and certified residual and transport estimates; exclusion of a spectral band by testing a concave quadratic at its endpoints. The GA-06 numerical band is instantiated in Lean.
- Ring-level anticommutator identities, cyclic real-trace estimate under the explicit trace/norm premise, and the GA-06 numerical negative-corner contradiction, uniform for all nonnegative eta <= 1/12000000000.

This is a kernel-checked analytic interface, with explicit hypotheses. It is not an unconditional Lean proof of the stronger quantitative marked-word theorem. The finite Gram polynomial identity, word-class/path certificates and coefficient ledger must be connected to the interface in Lean. The spectral projection/equal-rank reversal, operator-to-HS and rounded corner construction also remain to be formalized and connected. No assumption of exact representations of the affine relators was made in the literal-word estimate.

## Published parent certificate

GA-06's full exact source-bound workflow and publication (run 49289727028) succeeded. The inherited GA-05 factor has SHA-256 b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c. The published transport receipt gives 21,591 classes, 51,457 raw words, 29,905 optimal transports, and the exact transport numerator 493077219295520205 over denominator 5000000000000, or approximately 98615.44385910404. This is the source-bound result, distinct from the local-factor receipt. All twelve parent bound tests passed. The established conventional proof threshold and multiplier remain 1/12000000000 and 18/5, respectively.

## Reproduce

    git checkout 83b89e215ff03b1dd382e73d7932bb2670496b68
    lake exe cache get
    lake build GroupApproximation.Meta.AxiomGuard
    lake env lean -DwarningAsError=true notes/ga-07/Analytic.lean

For the inherited numerical/path replay:

    bash notes/ga-06/run.sh /tmp/ga06

The dedicated GA-07 workflow isolates the analytic file from the larger corpus build. It checks all 13 theorem axiom closures. No new factor search or threshold optimization was undertaken. The full finite-ledger export was explored but not landed: an attempted atomic multi-file GitHub write failed before committing because the commit response lacked the base tree SHA. The remaining work is explicitly separated from this completed analytic stage.

## Next gate

Export the actual published coefficient ledger to a kernel-checkable integer format, including factor row augmentation, coefficient flow balances, total cost and all nine absorption numerators. Bind the export to the published factor and exact GA-06 replay; then formalize the group rewrite distance and Gram-evaluation bindings. Assemble the spectral/corner bridge and only then advertise the stronger marked-word threshold as a complete Lean theorem.
