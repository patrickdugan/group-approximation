# GA-05: direct finite-support affine Laplacian SOS

**Result:** a radius-two scalar sum-of-squares certificate removes the large translation box entirely. For the literal eight-generator presentation, the new explicit bound is

    eta <= 2^-37  ==>  ||w-I||op <= 5 eta.

This is a conventional mathematical proof using an exactly verified rational factor. It is not a new Lean theorem. The earlier GA-04 threshold was 2^-1101; the increase is 2^1064 (approximately 320.3 decimal orders of magnitude). The new threshold is about 7.276e-12. No claim of optimality or literature priority is made.

## 1. Discovery and trusted inputs

The six elementary rotation words and three translation generators are those of GA-03/04. Write U_s for their unitary evaluations, with inverses evaluated as adjoints. Let

    A = sum_{s positive} (2I-U_s-U_s*) = 18I - sum_{s signed} U_s.

The thirteen P13 relator identities have the independently replayed rotation-defect areas

    [59,122,116,68,59,60,43,18,16,37,37,39,219].

GA-04 independently replayed all 72 signed elementary shear actions on signed basis translations with error <=102 delta, where delta bounds the twenty original affine-base relator errors in operator norm. The three translation commutators cost <=delta per swap of signed letters. Those are the only group identities used below. In particular no matrix-model equality is used to select support, collect coefficients, or certify group-product identities.

The source-binding step verifies the ordered P13 relators and the two parent manifests. The full runner re-executes the inherited GA-02/03/04 checks before this binding. The initial local standalone run used the previously verified relation data; the separate source-bound Actions run is the repository replay.

We solve a finite scalar Laplacian SOS problem instead of a matrix-valued degree-one Hodge SDP. Its target is A^2-(1/5)A. A custom Douglas-Rachford affine/PSD projection alternates numerical coefficient fitting and a PSD projection on the zero-sum subspace. No external SDP solver is needed. The floating-point Gram matrix is used only to discover a rational square factor.

## 2. Proof-carrying product partition

Use alphabet 0..8 for E12,E13,E21,E23,E31,E32,V1,V2,V3 and add 9 to invert a letter. Free cancellation is exact for all unitary assignments. A cyclic split a b^-1 of a signed P13 relator gives a one-relator equality a=b; the rewrite cost is the specific expanded normal-closure area recorded in GA-03. The checker constructs 564 directed rules and explicitly verifies each cyclic conjugation in the free group.

Enumerate all 193,261 freely reduced rotation words of length <=5. Traverse the directed graph of in-pool word rewrites; the resulting forest records a path from each word to a representative. Every one of its 133,456 nonroot edges is replayed independently, including its relation index, orientation, cyclic conjugation, contextual rewrite and additive area cost. The forest has 59,805 roots. It is deliberately conservative: words whose equivalence is not reached remain separate even if they are equal in a matrix model. Complete recognition of the rotation group word problem is unnecessary.

Normalize mixed words by moving translations left. Each signed elementary rotation conjugating a signed basis translation costs <=103 delta (102 from GA-04 and one possible extra ordering swap). For a translation word, expand letter by letter and then sort by translation index, charging one delta per inversion. Cancel adjacent inverse letters exactly. For a word with a rotation prefix, moving a translation left applies the prefix's shears in reverse order. This records a bound for the word's distance to an ordered translation word times its rotation normal form. Apply the rotation forest to that form. Thus every equality used to collect two words with the same key has a certified defect budget, the sum of their individual normalization and rotation-replay costs. This holds in approximate representations; no passage to an exact commuting translation tuple is assumed.

Build a radius-two support by this same partition, retaining the first representative encountered. The 241 support words give 58,081 Gram entries, 51,457 distinct freely reduced product words and 21,591 certified product classes. Every target monomial is included. For residual evaluation use the shortest available raw word in each class, breaking ties by cost and lexicographic order. The maximum raw-word-to-class-representative defect cost is 1,358 delta.

## 3. Exact rational square factor and residual absorption

The local CPU search found an acceptable numerical candidate at iteration 720. Round its eigenfactor at denominator D=10^6, and set the identity-column entry of each row to minus the sum of its other entries. The resulting integer factor F has shape 161 x 241, maximum absolute numerator 2,302,848 and exactly zero row sums. For the support words g_j define

    f_r = D^-1 sum_j F[r,j] g_j.

The sum of f_r* f_r is PSD by construction, without any numerical eigenvalue test. The integer verifier checks an overflow bound before computing F^T F. All subsequent arithmetic is arbitrary-precision integer/Fraction arithmetic.

Form the free-group polynomial

    B = A^2 - (1/5) A - sum_r f_r* f_r.

Collect exact duplicate raw words first. Move the remaining coefficients to their proof-class representatives, with the cost derived in Section 2. This gives B=R in the exact group algebra, and in arbitrary unitary assignments of original relator defect <=delta the operator discrepancy is at most C0 delta, where

    C0 = sum_raw |coefficient| * certified_area
       = 1420821642417464380 / 5000000000000
       = 284164.3284834929
       < 300000.

The exact residual R has augmentation zero, since A and each f_r have augmentation zero. For any unitary word g and vector x,

    Re <(U_g-I)x,x> = -|| (U_g-I)x ||^2/2.

A freely reduced word w of length L has squared displacement at most L times the sum of the squared generator displacements for its letters, by telescoping and Cauchy-Schwarz. Negative residual coefficients contribute nonnegatively to the real part; for positive coefficients we charge the per-generator word counts times L/2. The resulting coefficientwise absorption cost is at most

    r = 279622987920 / 10000000000000
      = 0.027962298792.

This is much sharper than a constant-error estimate using the residual l1 norm. It proves Re R >= -r A. As B is self-adjoint, the operator discrepancy estimate and positivity of the square factor establish

    A^2 >= (1/5-r)A - C0 delta I
        >= (17/100)A - 300000 delta I.

The two useful constants are exact rational/integer bounds, with room for platform-dependent numerical discovery. The verifier accepts a regenerated factor only if both inequalities are established exactly. The local factor SHA-256 is 229398137a90cc9b55f59927ebf3f38f2e6c9444c840878454556105d494d03f. A separate local process re-read the factor, reconstructed the forest, and recomputed the entire receipt without running any floating-point eigensolver. Two negative controls reject a large balanced factor mutation and an augmentation-breaking mutation.

## 4. Dimension-independent affine band

Take delta<=2^-28, s=7/80, h=4/25, and gamma=17/100. The concave polynomial t(gamma-t) exceeds 300000 delta at both endpoints t=s^2=49/6400 and t=h, checked with exact fractions. It therefore exceeds this quantity on the whole interval. Applying the quadratic inequality to a unit eigenvector gives

    spec(A) intersect [49/6400,4/25] = empty.

Let P be the low-band spectral projection and D_B the tuple of nine generator displacements. Then ||D_B P||<=s and the complementary spectral floor is h. This result is valid in every finite dimension, directly from finitely many original affine-base relator errors. It uses neither a translation-box average nor a Chebyshev filter.

## 5. Marked compression and negative-corner obstruction

In a nonempty fixed physical corner, suppose all original relators have defects <=240 eta. Adjoint unitaries have defects <=480 eta<=delta for eta<=2^-37, since ||Ad(U)-Ad(V)||<=2||U-V||op. Apply the preceding affine band to these adjoint unitaries on normalized HS space. The stable relations fix each elementary rotation word up to 6 delta and double each translation up to delta. The tuple error is bounded by 15 delta because 6*36+3<15^2. For T=Ad(t),

    ||D_B T*P|| <= 2s+15 delta,
    ||(I-P)T*P|| <= (2s+15 delta)/sqrt(h).

The first inequality follows by multiplying by T and using T U_s T* approximated by U_s for rotation words and V_i^2 for translations. Squaring a unitary at most doubles its displacement. Equal-rank reversal on this fixed finite-dimensional space yields the same bound for (I-P)TP, using the equal least singular values of PTP and its adjoint. The lamp c is a unit HS vector and the commutation relations give ||D_B c||<=15 delta. For d=T c we obtain

    ||(I-P)d|| <= (2s+30 delta)/sqrt(h).

Set e=Ad(v1)d and W=[d,e]. By unitary invariance of the HS norm and the low-band displacement bound,

    ||W-I||HS <= 2s+4(2s+30 delta)/sqrt(h)
              = 1.925+300 delta < 39/20.

For completeness, the negative-corner reduction uses the original physical relator errors eta. The raw word d=tct* has length three, d^2 is within eta of I, and the centrality relators imply that conjugation by d moves w by at most 3 eta. Since d w d* is within 2 eta of w*, ||w^2-I||<=5 eta. Round the unitary w to its spectral sign J: ||w-J||<=5 eta. Each original generator commutes with J up to 11 eta; its off-diagonal blocks relative to J have norm <=6 eta, and the diagonal blocks have Gram defect <=36 eta^2. Their unitary polar corrections change the full generator by <=6 eta+36 eta^2<=7 eta.

If the negative sign sector were nonempty, restrict these corrected generators to it. The 41 relator words have length <=34 and w has length 16. Thus the corner relator defects are <=240 eta, and the corner evaluation W satisfies ||W+I||op<=117 eta. This entails ||W-I||HS>=2-117 eta>39/20, contradicting the preceding upper bound on the same corner. The negative sector is empty, so J=I and ||w-I||op<=5 eta. No lower bound on the relative rank of the sector is used.

The resulting explicit implication for the literal presentation improves the GA-04 threshold from 2^-1101 to 2^-37.

## 6. Verification, reproducibility, and limitations

Parent: 89b84bf88fd36115f84ba3138e0ee3cb5f28a21f. The prior GA-04 whole arithmetic replay passed Actions run 49268914831. The exact local GA-05 code blobs are e2ae5064f5b00061eace9f943e11bb6a76cacea1 (normal_forms.py) and ec7b66a8c143bb0947ddb488a6c6274a45d737f2 (certificate.py), checked after remote publication. The local receipt records the exact factor and bounds. The separate source-bound workflow generates a rational factor, re-verifies in a separate process, uploads the artifact, then publishes the verified factor and receipts on this research branch with a non-force, branch-head-checked push. The generation job uses read-only permissions; only the isolated publication job can write the three named certificate files.

Run bash notes/ga-05/run.sh /tmp/ga05 to regenerate the certificate and perform the full source-bound parent and new replay. To check an already generated factor, run python3 notes/ga-05/certificate.py verify --root . --factor notes/ga-05/affine-factor.json --receipt /tmp/ga05-receipt.json. The latter invokes no numerical optimization. The numerical discovery is a heuristic, not a proof of feasibility at larger gaps or infeasibility at smaller support. Exact positivity comes from F^T F; proof-class errors and all final gates are checked separately.

We used a scalar SOS instead of the planned direct affine Hodge matrix because the scalar quadratic inequality suffices for spectral separation and the radius-two search is much smaller. The new theorem is not Lean-formalized. The inherited GA-02 independent Lean and NanoDa endpoint proofs are separate from the new certificate. No adaptive quantum-memory lower bound follows without a physical fixed-interface and rank-preservation contract.

GA-06 should formalize the scalar residual-absorption lemma, the bounded word-rewrite certificate interface and exact factor evaluation in Lean, then seek a higher gap and lower defect coefficient using additional sparse supports and optimized relator-area paths.
