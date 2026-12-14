# GA-06: minimum-cost coefficient cancellation and sharper negative-corner bound

## Result and qualification

The independently replayed GA-05 scalar SOS factor can be retained. On the local GA-05 factor (SHA-256 229398137a90cc9b55f59927ebf3f38f2e6c9444c840878454556105d494d03f), the exact operator rewrite budget decreases from 284164.3284834929 to 98615.45361970828. The stronger threshold is

    eta <= 1/12000000000  ==>  ||w-I||op <= (18/5) eta.

This threshold is 11.45 times the GA-05 sufficient threshold 2^-37. It is a conventional mathematical proof with exact arithmetic certificates. The new analytic estimates are not yet Lean-formalized. The source-bound CI uses the separately published GA-05 factor, SHA-256 b3fed3aca65600a57d9db24c4a104e32b4d8625a3f89f780e58278413d147a3c, and must independently satisfy all bounds; the local factor and CI factor need not produce identical receipts.

## 1. Exact coefficient transport

Use the same support, rotation forest, and proof classes as GA-05. Within each proof class, let a_w be the raw integer coefficient of the polynomial A^2 - (1/5)A - sum_r f_r* f_r (common denominator D0=5*10^12), and let r be the chosen residual word. Subtract the class total sum_w a_w at r; the remaining integer coefficients b_w have zero sum. The residual polynomial and its augmentation absorption budget are unchanged.

For each class use the following complete weighted graph on its raw words.

* A word w can be normalized to the canonical translation word times the root of its rotation forest. The cost c(w) is checked by the previous rotation replay plus individually replayed signed elementary shear conjugations and signed translation swaps.
* Thus two words w,z in the same class have a certified path costing at most c(w)+c(z).
* Add any cheaper contextual rewrite inside the raw-word roster. The rules are cyclic splits of the thirteen P13 relators (with their expanded normal-closure costs), the three translation commutators, or the 72 signed elementary shear identities. Each cyclic split is checked as a free-group equality. The signed shear bound is taken from the canonical-order cost plus one swap when target-first ordering differs. All 72 individual costs are bound to the GA-04 replay in the source-bound runner.

Compute graph distances by integer Floyd-Warshall. For every selected transport verify a concrete predecessor path in the original certified graph, including the sum of its edge costs. The graph only uses proved paths; no coincident matrix model enters.

Let m_ij>=0 move coefficient mass from b_i>0 to b_j<0. Exact integer flow conservation proves

    sum_w b_w U_w = sum_ij m_ij (U_i-U_j).

The norm of this sum is at most delta times sum_ij m_ij d(i,j). The verifier uses a successive-shortest-path min-cost flow solver with integer capacities and costs. It checks the final transportation plan and dual potentials: alpha_i+beta_j<=d(i,j), equality on every used arc, and exact equality of primal and dual objectives. This proves optimality for the finite graph transportation instance only. The same paths need not be globally shortest among all words in the presented group.

The checker also computes the prior greedy plan and the original GA-05 all-to-root certificate, retaining a feasible cheaper certificate. In the local run the greedy cost was 99009.47864716745, while exact optimal transport on the same graph gives

    C0 = 493077268098541370 / 5000000000000
       = 98615.45361970828 < 100000.

The replay includes 2244 directed rules, 10497 direct graph-edge improvements, 29866 greedy transports, 29905 optimal transports, and 30163 augmentations. The exact optimizer improves 421 proof classes. The original proof forest contains 133456 checked nonroot edges. The max class size is 25. The rational Gram factor is unchanged. The local positive residual absorption cost is 3495287349/125000000000, hence 1/5 minus this cost exceeds 43/250.

It follows, for unitary assignments of the original affine base with relator defect <=delta, that

    A^2 >= (43/250) A - 100000 delta I.

The proof is the GA-05 augmentation-zero absorption inequality with the improved polynomial transport discrepancy. All nine generator displacement weights are one. The source-bound run recomputes the coefficient sums and loss for the actual committed factor, rather than relying on the local receipt.

## 2. Improved corner reduction

Let eta bound the 41 physical relators of the literal marked group, and let d=tct*, e=v1 d v1*, w=d e d* e*. The word lengths of d,e,w are 3,5,16. The centrality relators and lamp involution imply ||w^2-I||<=5 eta, as in GA-05. Indeed conjugating w by d changes it by <=3 eta, and the difference of d w d* from w* is <=2 eta using d^2≈I.

For any unit-circle eigenvalue z of w, max(|z-1|,|z+1|)>=sqrt(2). Hence the rounded spectral sign J satisfies

    ||w-J|| <= 5 eta/sqrt(2) <= (18/5) eta.

Each original generator G has ||[G,J]|| <= (1+36/5) eta. The off-diagonal blocks relative to J have norm <=41 eta/10. Each diagonal block has Gram defect <=(41 eta/10)^2, and its unitary polar factor changes the block by at most that defect. This follows directly from singular values in [sqrt(1-defect),1]. For eta<=1/12000000000 the total block-diagonal correction is <=21 eta/5. On the hypothetical nonempty negative corner the length-34 bound gives relator errors <=(1+34*21/5)eta<=144 eta. The mark evaluation W on that corner satisfies

    ||W+I||op <= (18/5+16*21/5) eta <=71 eta.

The adjoint representation on normalized Hilbert-Schmidt space doubles the relator errors at most, so delta=288 eta is a safe bound.

## 3. Affine gap and stronger anticommutator contradiction

Put gamma=43/250, C=100000, s=31/250, r=39/100 and h=r^2. At eta<=1/12000000000 we have delta<=3/125000000 and C delta<=0.0024. At the two endpoints t=s^2=961/62500 and t=h=1521/10000, the values t(gamma-t) are strictly greater than C delta (exact margins 32229/3906250000 and 62679/100000000). Concavity and the quadratic SOS inequality exclude the entire closed band [s^2,h] from spec(A).

On the fixed finite normalized HS space of a corner let P be the low-band projection and D_B the tuple of nine adjoint generator displacements. Then ||D_B P||<=s and ||(I-P)x||<=||D_B x||/r. Write T=Ad(t). The stable relators fix each of the six elementary rotation words (raw length <=6) and square each translation. The triangle inequality on the tuple, together with sqrt(6*36+3)<15, yields

    ||D_B T*P|| <=2s+15 delta.
    ||(I-P)T*P|| <=(2s+15 delta)/r.

Here the factor two comes from the translation square displacement bound. Since T is unitary on a fixed finite space, equal-rank projection reversal (least singular values of PTP and its adjoint coincide) gives the same bound for ||(I-P)TP||. This is valid also if ran(P) is zero.

The corner lamp c is a unit HS vector. Its commutation relations give ||D_B c||<=15 delta. Thus for d=T c and e=Ad(v1)d, using ||Ad(v1)-I||<=2,

    ||(I-P)d|| <=(2s+30 delta)/r,
    ||e-d||HS <=s+2(2s+30 delta)/r.

The previous argument compared the commutator to identity. The improved argument compares d and e themselves. The exact identity

    (de+ed)d*e* = W+I

shows ||de+ed||op<=71 eta. Multiply on both sides by d* to obtain ||e d* + d* e||op<=71 eta. Cyclicity of normalized trace then gives |tr_norm(d*e)|<=71 eta/2. Unitarity of d and e implies

    ||d-e||HS^2=2-2 Re tr_norm(d*e) >=2-71 eta.

The squared upper bound from the affine band is at most

    11575366303081/5941406250000 = 1.9482536315507797,

while the lower bound is at least

    23999999929/12000000000 = 1.9999999940833333.

The exact inequality is strict. The negative corner cannot exist. J=I, hence ||w-I||<=18 eta/5. All estimates are monotone for smaller nonnegative eta. The theorem is independent of the matrix dimension.

## 4. Verification and scope

The local integer replay, exact min-cost primal/dual checks and twelve rational bound gates passed, with two boundary mutations rejected. The independent algorithm control suite passed 64 brute-force small transportation instances, 384 Dijkstra source checks, 2304 predecessor path checks, a metric greedy-trap instance and a zero-mass instance. This checks finite algorithms and arithmetic, not the entire written analytic proof in Lean.

Run bash notes/ga-06/run.sh /tmp/ga06. The runner repeats the source-bound parent GA-02/03/04 replay, verifies the existing GA-05 rational factor without any floating-point discovery, compares the fresh GA-05 receipt against the pinned committed receipt, and runs the new exact transport, control suite and bound gates. It checks the factor SHA and all parent source hashes. GitHub Actions replays this path with NumPy pinned and publishes the resulting receipts only after a non-force branch-head check. No regenerated factor is required.

Parent a1f4e994a333f9e87c6e30ea715c41c36bed0e9c. GA-02's isolated original endpoint workflow (49242101802) has completed successfully, including Comparator, fresh Lean and NanoDa and the forbidden-axiom rejection. That kernel result is independent of this quantitative extension. GA-06 is not yet a Lean theorem. No global shortest-word or optimal-defect-threshold claim is made, and no adaptive quantum-memory bound is claimed.

Next: formalize the residual-absorption and coefficient-transport inequalities in Lean, followed by the sharper corner argument; export the exact finite certificate to a kernel-checked format. Additional improvement in the constant will require new Gram support, sharper proof areas, or a different transport/rigidity estimate.
