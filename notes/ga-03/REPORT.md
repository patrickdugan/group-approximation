# GA-03: an explicit finite-relator obstruction for the literal marked group

**Result: conventional mathematical proof with independently replayed exact data and integer budgets.** The new quantitative proof is not yet a Lean theorem. It builds on the independently replayed GA-02 P13 Hodge certificate at `f12be8184cf7d79c40fe19a3f9a341ece9a85de4` and the literal eight-generator presentation at `b4cbab68177c23556f0db49f8a45a431729f6e23`. No original manuscript or theorem source was modified.

## 1. The conclusion

Let eight unitaries on a nonzero finite-dimensional complex Hilbert space be assigned to v1,v2,v3,x,y,z,t,c. Suppose the operator-norm errors of **all 41 displayed defining relators** of the literal presentation are at most eta. Write d=t c t* and w=[d,v1 d v1*] with [a,b]=aba*b*. The following explicit implication holds:

    0 <= eta <= 2^(-14509)  ==>  ||w-I||op <= 5 eta.

All constants are independent of the matrix dimension. The threshold is extraordinarily conservative (approximately 10^(-4368)); it is a constructive finite witness, not a practically sharp robustness estimate. The proof below also derives a spectral separation for arbitrary approximate affine-base representations. Together with the previously established nontriviality of the abstract marked word, the implication gives an explicit finite-relator version of operator-norm non-MF invisibility.

We use only unitary word evaluations and operator-norm relator defects. We neither assume exact representations nor invoke stability/roundability of almost commuting matrices.

## 2. Source replay and transfer to elementary shears

The literal rotation relations are x^3=y^3=z^2=(xz)^3=(yz)^3=(x^-1 z x y)^2=(y^-1 z y x)^2=(xy)^6=1. The checker replays every substituted P13 relator in the free group using the upstream trace files. Every step checks current*next^-1=conjugator*relator^(+/-1)*conjugator^-1 exactly by cancellation. Previously proved consequences contribute their expanded normal-closure area. All chains start at the actual P13 substituted word and end at the empty word.

- S123: 59 expanded relator atoms (59 direct, 0 consequence steps).
- S132: 122 expanded relator atoms (24 direct, 3 consequence steps).
- S213: 116 expanded relator atoms (20 direct, 3 consequence steps).
- S231: 68 expanded relator atoms (9 direct, 1 consequence steps).
- S312: 59 expanded relator atoms (59 direct, 0 consequence steps).
- S321: 60 expanded relator atoms (60 direct, 0 consequence steps).
- O12_13: 43 expanded relator atoms (4 direct, 1 consequence steps).
- O12_32: 18 expanded relator atoms (18 direct, 0 consequence steps).
- O13_23: 16 expanded relator atoms (16 direct, 0 consequence steps).
- O21_23: 37 expanded relator atoms (37 direct, 0 consequence steps).
- O21_31: 37 expanded relator atoms (37 direct, 0 consequence steps).
- O31_32: 39 expanded relator atoms (39 direct, 0 consequence steps).
- Torsion: 219 expanded relator atoms (72 direct, 4 consequence steps).

There are 42 trace files, 454 direct steps, 12 consequence steps and 893 expanded relator atoms across all 13 relators; the maximum single area is 219. Thus the six elementary words E12,E13,E21,E23,E31,E32 satisfy the P13 relations up to 256 delta whenever the original base defects are at most delta. The six exponent actions on the translation lattice are checked from the literal nine conjugation formulas. They are exactly I+e_ij. The verifier checks the 23 relevant source-contract fragments, the nine translation equations and six elementary actions. It rejects an inverted proof atom and a mutated marked word. Source hashes for all 46 files are recorded.

The proof needs neither the reverse generation of x,y,z by elementary words nor the abstract isomorphism between the rotation presentation and SL3(Z). The six elementary words and three translations form our finite control tuple.

## 3. A quantitative affine spectral band

Let V_i be the three translation unitaries and U_j the six elementary rotation-word unitaries. Put

    A_R = sum_{j=1}^6 (U_j-I)^*(U_j-I)
    A_B = A_R + sum_{i=1}^3 (V_i-I)^*(V_i-I).
    k=900, N=2^3625, delta<=N^(-4)=2^(-14500).

We prove spec(A_B) has no eigenvalue in [10^-10,10^-6]. The numbers below use the upper bound delta; a smaller defect only improves them.

### 3.1 Rotation filter

GA-02 supplies gamma=28329113480286/10^16 and the inequality A_R^2 >= (gamma-275*256*delta) A_R - 13*(256*delta)^2 I. For 256 delta<=10^-6 the coefficient g is >=1/400; t=1/500 obeys t(g-t)>13*(256 delta)^2. Therefore the rotation spectrum splits with high band >=1/500 and low ceiling ell_R<=6500(256 delta)^2. Let R project onto the low band. In particular,

    ||(U_j-I)R|| <=100*256*delta,
    ||(I-R)x|| <= sqrt(500)||D_R x||,

where D_R is the tuple of the six displacements.

We use H=I-A_R/24, a positive contraction and the convex word average (1/2)I+(1/24)sum_j(U_j+U_j*). Let a=1/12000, X(H)=2H/(1-a)-I, and f(H)=T_k(X(H))/T_k((1+a)/(1-a)), with T_k the Chebyshev polynomial. On the rotation high band, X lies in [-1,1], hence |T_k(X)|<=1. The exact recurrence at rational argument 12001/11999 proves T_900(x0)>=2^22 (integer floor 6844705). The word expansion of f is supported on words of length <=k and has absolute coefficient sum <=7^k: H has l1<=1, X(H) has l1<3.01, and T_{j+1}=2XT_j-T_{j-1} gives the bound inductively, even before dividing by T_k(x0)>=1. Writing f as a polynomial in H also gives coefficient l1<=7^k. For H eigenvalue h close to 1, |h^j-1|<=j(1-h); thus on the low band |f(h)-1|<=7^k*k*ell_R/24<=2^-22. Combining both bands,

    ||f(H)-R|| <= 2^-22.

This exact integer budget is verified by verify-bounds.js. No transcendental approximation is used to certify it.

### 3.2 Finite translation covariance

Write V(u)=V1^u1 V2^u2 V3^u3 for integer u. Commuting two signed translation letters incurs error <=delta, by the three translation commutator relators and unitary invariance. Reordering a word of M signed translation letters incurs <=M^2/2 swaps; adjacent inverse cancellations are exact.

The original positive x,y,z conjugate a translation letter to a word of length <=2 with error <=delta. Each inverse rotation can be replaced by x^2,y^2,z, respectively, with error <=delta using its order relation. Hence, for a signed elementary rotation word of raw length L<=6, expanding its conjugation of a single translation uses at most 2L positive rotations and 2^(2L) translation letters. Including inverse replacement, expansion, and sorting, its error is <=(2L+2^(2L)+2^(4L))*delta<=C0*delta, C0=2^26. The actual exponent action is the checked elementary shear (or its inverse).

For any such elementary letter S and u of l1 norm M, conjugate each signed translation letter, then reorder the <=2M letters:

    ||S V(u) S* - V(S.u)|| <= (C0*M+2M^2)delta.

Composition over a word of length j starting from a basis vector incurs at most 2^27*4^j*delta, by summing the bounds with M<=2^r at step r. The resulting exponent norm is <=2^j. These estimates are valid even though the unitaries may not form a representation of the abstract group.

For u=(a,b,c) in [0,N-1]^3, split u into (a,1,c-1)+(0,b-1,1). The first summand is (E12^a E32^(c-1)).e2, and the second is E23^(b-1).e3. These two shear words have total length <=3N and all intermediate exponent norms <=3N. The product of the two transported basis translations approximates V(u) with error <=(9C0*N^2+54N^3+9N^2)delta<=100N^3 delta. This uses finite words only. In particular we do not replace an approximate translation group by an exact commuting tuple or assume uniform covariance at unbounded word lengths.

### 3.3 Gap argument by a filtered box average

Suppose x is a unit eigenvector of A_B with eigenvalue lambda in [10^-10,10^-6]. Put p=Rx. Then ||p-x||<=23 sqrt(lambda), and every basis translation displaces p by at most 47 sqrt(lambda). Every elementary rotation displaces p by at most 100*256*delta. By the two-shear decomposition and word telescoping, for each u in the box,

    ||V(u)p-p|| <= 94 sqrt(lambda)+600*256*N*delta+100*N^3*delta
                 <= 94 sqrt(lambda)+1/1000.

Define q as the uniform average of V(u)p over that finite box and y=Rq. The contraction property gives ||q||<=1 and ||y-x||<=117 sqrt(lambda)+1/1000<=118/1000.

We next bound all nine displacements of y. Translation averages give ||(V_i-I)q||<=2/N+2N delta: commute V_i across the preceding factors of the ordered translation word, then telescope its own finite sum; at most 2N commutations are needed per term. For a word W of length <=k in elementary letters and inverses, the conjugation bound above implies

    ||(V_i-I)W q|| <= 2^k(2/N+2N delta)+2^27*4^k delta.

Indeed W*V_i W is within the stated covariance error of a canonical translation of exponent norm <=2^k. Telescoping its action on q gives the first term. Applying the coefficient budget 7^k and the filter discrepancy twice, we get

    ||(V_i-I)y|| <= 7^k[2^k(2/N+2N delta)+2^27*4^k delta]+2*2^-22 < 2^-20.

The same bound holds for each elementary rotation because y=Rq and ||q||<=1. Let D_B be the nine displacement operators. Then ||D_B y||<=3*2^-20. By the eigenvector identity,

    |<x,y>| = |<D_B x,D_B y>|/lambda <= 3*2^-20/sqrt(lambda)
            <= 300000/2^20 < 0.287.

Yet ||y-x||<=0.118 gives |<x,y>|>=0.882. This contradiction excludes the entire stated spectral band. All inequalities involving k,N and the defect budgets are checked exactly. This argument applies to arbitrary finite-dimensional unitary approximate representations of the literal affine base; it does not require the adjoint form.

## 4. Marked compression in the adjoint Hilbert space

Suppose first the eight unitary assignments have physical relator errors at most 240 eta and will be used on a nonempty corner. Their adjoint operators on the normalized Hilbert-Schmidt Hilbert space of matrices have relation errors at most 480 eta<=N^-4, since ||Ad(U)-Ad(V)||<=2||U-V||op. Let delta=N^-4. Use P for the low spectral projection of the nine-generator affine Laplacian on this adjoint space. Section 3 gives on ran P displacement <=s=10^-5 for each control, and on its orthogonal complement A_B>=h I with sqrt(h)=10^-3.

Let T=Ad(t). The stable-letter relations transport each elementary word to itself with adjoint error <=6 delta, and each translation to its square with error <=delta. Thus for x in ran P, ||D_B T*x||<=3(2s+6 delta)||x||, so

    ||(I-P)T*P|| <= (6s+18 delta)/sqrt(h).

Finite-dimensional rank reversal gives exactly ||(I-P)TP||=||(I-P)T*P||: the squares are one minus the least squared singular values of PTP and its adjoint on ran P (the zero space is immediate). Regard c as a unit Hilbert-Schmidt vector. Its original lamp commutator relations imply ||D_B c||<=18 delta. Hence, for d=T(c), its distance to ran P is <=(6s+36 delta)/sqrt(h). Let e=Ad(v1)d. Since ||Ad(v1)-I||<=2, ||e-d||_HS<=s+2||(I-P)d||. Multiplication by unitaries preserves the normalized Hilbert-Schmidt norm, so

    ||[d,e]-I||_HS <=2||e-d||_HS
                  <=2s+4(6s+36 delta)/sqrt(h)
                  =0.24002+144000 delta < 1/4.

This is the finite equal-rank marked-compression argument, with all bounds now explicit.

## 5. Negative corner and the original operator-norm conclusion

Return to the original eight assignments with relator error eta<=2^-14509. Their word w=[d,e] is central up to eta on each generator; d=tct* has length 3 and ||d^2-I||<=eta. Conjugation by d moves w by <=3 eta. Also

    d w d* = d^2 e d* e* d*,
    w* = e d e* d*,

whose difference has norm <=2 eta because ||d^2-I|| and ||d*-d|| are <=eta. Thus ||w^2-I||<=5 eta. By the spectral theorem for the unitary w, the nearest sign J in its spectral calculus is a self-adjoint unitary with ||w-J||<=5 eta (for each spectral value z, |z-1||z+1|<=5 eta and the larger factor is >=1).

For each original generator G, ||JG-GJ||<=11 eta. Relative to J's +/- eigenspaces both off-diagonal blocks have norm <=6 eta. Each diagonal block has Gram defect <=36 eta^2, so replacing the blocks by their unitary polar factors changes each diagonal block by <=36 eta^2. The resulting block-diagonal unitary differs from G by <=6 eta+36 eta^2<=7 eta. Empty sectors need no correction.

If the negative sector is nonempty, restrict all corrected generators to it. Every displayed relator has raw length <=34 (d length 3, e length 5, w length 16); telescoping yields corner relator error <=eta+7*34 eta<=240 eta. The corner evaluation W of the marked word has ||W+I||op<=5 eta+7*16 eta=117 eta, so its normalized HS distance from I is >=2-117 eta>1. Section 4 gives <1/4 on the very same corner, a contradiction. Thus the negative sector is empty, J=I, and ||w-I||op<=5 eta as asserted.

This rules out a negative sector regardless of its rank density. The rank argument is always on one fixed finite adjoint Hilbert space after corner selection. The theorem does not supply a lower bound for adaptive quantum circuits that can reset or discard this space; such a claim would need a physical interface preserving its hypotheses.

## 6. Reproducibility and scope

Run `bash notes/ga-03/run.sh` at this commit. The script verifies all GA-02 and GA-03 source blob IDs and reruns the independent P13 arithmetic, rotation chains and integer budget assertions, comparing them against the manifests. The 42 traces were executed from fetched source in four bounded V8 batches, using independently verified earlier consequence costs; the local full replay derives the dependency order internally. The two rotation mutation controls were exercised separately; the full local runner and the new mathematical proof have not been executed in Lean.

The GA-02 isolated Actions run https://github.com/patrickdugan/group-approximation/actions/runs/49242101802 was observed passing the combined independent arithmetic, targeted Lean build, axiom/statement audit and fresh Lean kernel replay step. The separate NanoDa stage was still running at the observation. GA-03 does not change that workflow or claim that the quantitative argument was part of those checks.

Next research should reduce the impractically small bound by constructing a direct finite affine Hodge/SOS certificate or sharper polynomial spectral transfer, formalize the new quantitative lemmas in Lean, and test a clearly specified coherent quantum interface. The present result provides a constructive fallback threshold; no claim of novelty relative to the entire literature is made.
