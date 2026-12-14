# GA-04: weighted spectral transfer and exact quadratic shear transport

**Quantitative bound:** for the literal eight-generator marked presentation, if all 41 defining relators have unitary operator-norm defect at most

    eta <= 2^(-1101),

then the marked word w satisfies ||w-I||op <= 5 eta. This improves GA-03's sufficient defect bound 2^(-14509) by a factor 2^13408, about 4036 decimal orders of magnitude. The new threshold is still very small, about 10^(-331.43). The argument is a conventional mathematical proof with exact arithmetic and finite word checks, not a fresh Lean formalization of this strengthened result.

The changes are weighted rotation energy, a weighted free-word l1 norm for the Chebyshev filter, and a quadratic-in-side-length box covariance estimate with exact short-word costs. A direct affine Hodge/SOS search was deferred because the local environment has no SDP solver (cvxpy, SCS, Clarabel and CVXOPT unavailable). No SOS feasibility or infeasibility claim is made.

## 1. Input and error model

Use GA-02's P13 certificate gamma=28329113480286/10^16 and inequality

    A_R^2 >= (gamma-275 epsilon) A_R - 13 epsilon^2 I.

GA-03 independently checked all thirteen substitution chains, maximum normal-closure area 219, so epsilon=256 delta suffices for the six elementary rotation words U_ij whenever the twenty literal base relators have operator-norm defects <=delta. Every U_ij is a word of raw length <=6. They act on the abstract translation exponent vectors by I+e_ij, as verified in GA-03. We recheck the literal source and shear words here. No exact representation of the translation group is assumed.

Let V_i be the three translation unitaries. Write V(u)=V1^u1 V2^u2 V3^u3 for u in Z^3. A swap of any signed letters of distinct translation types has cost <=delta, by the three commutator relators and unitary invariance. Word substitutions telescope. The eight-generator presentation and its marked word are unchanged.

Set

    k=255, N=2^538, delta=2^(-1092)=1/(N^2 * 2^16).
    M=2^36, h=1/16, s=10/171.

Our new affine control energy is the positive operator

    A_B = M A_R + sum_i (V_i-I)^*(V_i-I).

We prove spec(A_B) avoids the closed interval [s^2,h]. The weight M is a choice of proof certificate, not a parameter of the original group presentation.

## 2. Rotation capture

At epsilon=256 delta, exact rational checks give g=gamma-275 epsilon >=1/360+1/20000 and (1/360)(g-1/360)>13 epsilon^2. The quadratic inequality places the low spectrum below ell=4680 epsilon^2 and the high spectrum above 1/360. Let R project onto the low band. For every elementary rotation,

    ||(U_ij-I)R|| <= 70 epsilon.

For a unit eigenvector x of A_B with eigenvalue lambda in [s^2,h], let p=Rx. Since <A_R x,x><=lambda/M,

    ||p-x|| <= sqrt(360/M) sqrt(lambda) <= sqrt(lambda)/10000.
    ||(V_i-I)p|| <= (1+2/10000)sqrt(lambda).

This weight makes rotation projection cheap in the affine energy estimate.

## 3. Exact short-word covariance and quadratic box

The independent signed-action checker evaluates all 72 cases (six shears, both signs, six signed basis translations) using only the nine literal positive conjugation relators. Replace an inverse x or y by its square, and inverse z by z; each replacement costs <=delta, hence twice that under conjugation. Expand from right to left, counting one delta per signed translation letter in each substitution. Cancel adjacent inverse letters exactly; finally sort by translation index, charging one delta per swap. The exponent vector must equal (I +/- e_ij)(+/-e_l). The maximum checked cost is **102 delta**, with peak expanded reduced translation length 15. Inversion and source-contract mutations are rejected.

For a general elementary letter S and u with M_u=||u||_1, the preceding calculation and a reordering of at most 2 M_u signed letters yield

    ||S V(u) S* - V(S.u)|| <= (102 M_u+2 M_u^2)delta.

Iterate this over an elementary word W of length j starting at one basis vector: the canonical exponent l1 norm is <=2^j, and the sum of errors is <=128*4^j delta, since the intermediate norms are <=2^r and 102(2^j-1)+(2/3)(4^j-1)<=128*4^j.

The **quadratic** estimate for the large translation box uses special powers rather than arbitrary repeated canonicalization. If S=U_ij or its inverse, with sign sigma, suppose its fixed translation V_i has error a delta and its moved translation V_j maps to V_i^sigma V_j with error b delta. (The checker adds a swap if the canonical order differs.) For m>=0, induction gives

    ||S^m V_j S^(-m) - V_i^(sigma*m) V_j||
      <= [a*m*(m-1)/2+b*m]delta.

Indeed conjugate the previous approximation by S, substitute the m copies of V_i^sigma with cost ma delta and the single V_j with cost b delta. A fixed translation V_l has S^m covariance error <=m times its original error.

For u=(a,b,c) in [0,N-1]^3, use the same two-conjugate exponent decomposition as GA-03:

    u=(E12^a E32^(c-1)).e2 + E23^(b-1).e3.

The first transported translation is approximately V3^(c-1)V1^a V2, and the second approximately V2^(b-1)V3. Their product is put in canonical order by moving V3^(c-1) past V1^a and V2^b, costing <=2N^2 swaps. The signed short-word replay gives the following maxima, using either sign where needed:

    E32 fixed V3: 35; moved V2: 60.
    E12 fixed V1: 74; moved V2: 31; fixed V3: 19.
    E23 fixed V2: 102; moved V3: 49.

The power induction therefore bounds the total error by

    [(35/2+74/2+102/2+19+2)N^2+(60+31+49)N]delta
      = [(253/2)N^2+140N]delta <=128 N^2 delta,

for N>=100. The cross term 19N^2 is the action of E12^a on V3^(c-1). This avoids the cubic accumulation of the prior proof. No replacement of an approximately commuting family by a commuting family occurs.

Each transport word has elementary length <=2N and <=N respectively. A word W conjugating V_i displaces p by at most ||(V_i-I)p||+2||(W*-I)p||; the two conjugates together cost at most 6N times the elementary rotation displacement. Hence, for all u in the box,

    ||V(u)p-p|| <= (2+4/10000)sqrt(lambda)
                    +6N*70*epsilon+128N^2 delta.

The last two terms are <1/400, checked exactly.

## 4. Weighted Chebyshev filter

Define J=(1/12) sum_j(U_j+U_j*), a self-adjoint contraction. A_R=12(I-J). For the high rotation band, J<=1-1/4320. The affine polynomial X=(8640J+1)/8639 maps that band into [-1,1]. Put

    f(J) = T_k(X)/T_k(8641/8639),

with T_k the Chebyshev polynomial. T_255(8641/8639)>120. The high-band error is <=1/T_k(8641/8639).

To avoid separately multiplying a large coefficient bound and a large word-growth bound, use the weighted free-word norm

    |P|_r = sum_words |coefficient| r^(word length),  r in {1,2,4}.

The norm is submultiplicative, including after free cancellation. In a formal word expansion |J|_r<=r. Thus |X|_r<=(8640r+1)/8639. For d=8639 let P_0=1,P_1=8641 and

    P_{j+1}=2*8641 P_j-d^2 P_{j-1}.

Then T_k(8641/8639)=P_k/d^k. Define S_{r,0}=1, S_{r,1}=8640r+1 and

    S_{r,j+1}=2*(8640r+1)S_{r,j}+d^2 S_{r,j-1}.

Chebyshev recurrence with the triangle inequality gives |f|_r<=S_{r,k}/P_k. The same r=1 estimate bounds the ordinary polynomial coefficient l1 norm in J. On the low band, |J-1|<=ell/12, and |z^j-1|<=j|z-1| for z in [-1,1]. The exact inequality

    (S_{1,k}/d^k)*k*ell/12 <= 1

therefore shows ||f(J)-R||<=d^k/P_k on the whole space.

Now q=(1/N^3)sum_{u in box} V(u)p, y=Rq. We have ||q||<=1 and

    ||y-x|| <= (2+5/10000)sqrt(lambda)+1/400.

Translation averaging gives ||(V_i-I)q||<=2/N+2N delta by commuting past preceding translation powers and telescoping the boundary of the box. For any elementary word W of length j, Section 3 implies

    ||(V_i-I)Wq|| <= 2^j(2/N+2N delta)+128*4^j delta.

Use the weighted norms and ||(V_i-I)||<=2 for the filter difference:

    ||(V_i-I)y||
      <= (S_{2,k}/P_k)(2/N+2N delta)
          +128(S_{4,k}/P_k)delta+2d^k/P_k
      <1/60.

The exact cross-multiplied check of this expression is a load-bearing gate. The bound is approximately 0.01663361946496841. Rotations on y satisfy sqrt(M)||(U_j-I)y||<=2^18*70*epsilon<1/2000.

## 5. Affine band and marked transport

Let D_B be the tuple of six weighted rotation displacements and three translation displacements, so D_B*D_B=A_B. The preceding bounds give

    ||D_B y||^2 < 3/60^2+6/2000^2 < (29/1000)^2.

For the assumed unit eigenvector x, lambda in [s^2,h], Cauchy-Schwarz and the eigenvector identity yield

    |<x,y>| <= ||D_B y||/sqrt(lambda)
             <= (29/1000)/s = 0.4959.

However, the proximity estimate gives

    |<x,y>| >= 1-||y-x|| >= 1-(2+5/10000)/4-1/400
             = 0.497375.

Contradiction. The closed affine band [100/29241,1/16] is excluded.

On any nonempty fixed physical corner, assume physical relator defects <=240 eta, where eta<=delta/512. The adjoint unitaries then have defect <=480 eta<=delta, by ||Ad(U)-Ad(V)||<=2||U-V||op. Apply the band result in normalized HS space, and let P project onto the low affine band. Thus ||D_B P||<=s and the complementary spectral floor is h. Let T=Ad(t). The stable relations send each U_j to itself with error <=6 delta, and V_i to V_i^2 with error <=delta. Hence

    ||D_B T*P|| <= 2s+C delta, C=2^22,

using sqrt(6*36*M+3)<=C and ||(V_i^2-I)x||<=2||(V_i-I)x||. Equal-rank reversal gives

    ||(I-P)TP||=||(I-P)T*P|| <= (2s+C delta)/sqrt(h).

The lamp c, regarded as a unit HS vector, has ||D_B c||<=C delta from the lamp commutator relators. Therefore for d=T c,

    ||(I-P)d|| <= (2s+2C delta)/sqrt(h).

For e=Ad(v1)d, the mark W=[d,e] satisfies

    ||W-I||HS <= 2||e-d||HS
              <= 2s+4(2s+2C delta)/sqrt(h)
              = 340/171+32C delta < 199/100.

The weight on rotation has been accounted for in C; the doubling acts only on translations.

## 6. Negative corner and conclusion

Use the same involution rounding and unitary polar-corner argument as GA-03, restated here to expose the threshold. With original relator defect eta, the marked unitary w obeys ||w^2-I||<=5 eta: conjugating it by d moves it by <=3 eta by the centrality relators, and d w d* differs from w* by <=2 eta since ||d^2-I||<=eta. Round w to its spectral sign J, with ||J-w||<=5 eta. Each generator commutes with J up to 11 eta, so its off-diagonal blocks have norm <=6 eta; each diagonal block has Gram defect <=36 eta^2. Correct to unitary polar factors at total generator error <=7 eta.

If J has a nonempty negative sector, restrict the rounded assignments to that sector. The 41 raw relators have length <=34 and the mark has length 16. Telescoping gives corner defects <=240 eta and ||W+I||op<=117 eta. Hence

    ||W-I||HS >=2-117 eta >199/100,

contradicting Section 5 on that sector. Thus J=I and ||w-I||op<=5 eta. This yields the announced explicit bound at eta<=2^(-1101). It is valid for finite-dimensional unitary assignments of arbitrary size, including rank-one negative sectors. It is not a quantum memory lower bound for interfaces that allow resets, trace-out or arbitrary classical control.

## 7. Verification and scope

The remote source is the GA-03 parent at `1e0ab655a1baa0fe63b63b39c1c8af906b737960`. The verifier checks the 15 literal source-contract fragments, reads the six actual rotation substitution words, and replays 72 signed conjugation actions with exact costs. All numerical inequalities are BigInt cross-multiplications; Python fractions provide a separate arithmetic implementation. Five targeted negative controls cover a short filter, smaller box, larger relator defect, reversed shear and changed literal conjugation. The parameter grid k=250..260, n=530..550, e=14..20 fixes the other constants and finds 1101 as the best exponent in that bounded search; there is no global optimality claim.

Run `bash notes/ga-04/run.sh`. Set `GA04_REPLAY_PARENTS=1` for the full inherited GA-03/GA-02 replay as well. The exact source hashes and output are in manifest.json. The new proof has not been checked in Lean; no original proof module was changed. The next concrete route to better constants remains a direct finite affine Hodge/SOS certificate with all product equalities replayed in the abstract presentation, rather than a matrix-model-only numerical Gram search.

### Replay receipt

The Python Fraction implementation passed all 16 numerical checks and three boundary mutation checks in the local container. Its locally executed file has git blob ID a483fd36b37b2d07b996b6ac830c5e9738e596be, identical to the remote file. The fetched remote JavaScript code and four pinned inputs reproduced the complete manifest exactly (21 gates, 5 negative controls, 72 signed actions). The grid's passing_combinations counts (k,e) pairs admitting a passing n; only the smallest passing n for each pair is retained.

GA-02's independent NanoDa replay and planted-axiom rejection have now both been observed passing, in addition to its isolated Lean gates. Comparator was running at the observation: https://github.com/patrickdugan/group-approximation/actions/runs/49242101802. This is verification of the prior endpoint, not of GA-04's quantitative proof.

The branch-scoped Actions job for GA-04 runs the full inherited GA-02/03 source and arithmetic replay, followed by the GA-04 runner. It does not attempt Lean formalization of the new estimates. Its status is separate from the already completed JavaScript and Python checks.
