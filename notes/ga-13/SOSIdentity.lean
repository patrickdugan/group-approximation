import GA13.TermAssembly

/-! Scalar semantics of the complete canonical polynomial roster.
The Gram table is connected via a finite real square factor premise.
The theorem is uniform in the assigned orthogonal operators. -/
namespace GA13.SOSIdentity
open scoped BigOperators
open GA09.Gram GA09.Soundness GA12.Residual GA13.TermAssembly

section Sums

private theorem sum_range_map {M : Type*} [AddCommMonoid M]
    (f : Nat → M) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- Rectangular row-major term indexing. -/
theorem rectangular_sum {M : Type*} [AddCommMonoid M] (f : Nat → Nat → M)
    (n m : Nat) (hm : 0 < m) :
    (∑ k ∈ Finset.range (n*m), f (k/m) (k%m)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hd : (n*m+j)/m = n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj', zero_add]
      have hr : (n*m+j)%m = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj']
      rw [hd, hr]
end Sums

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def S (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) : E :=
  ∑ i ∈ Finset.range 18, U i x

def lap (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) : E :=
  (18 : ℝ) • x - S U x

private theorem inv_pair (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (i : Nat) (hi : i < 9) :
    U (9+i) = (U i)⁻¹ := by
  have h : invLetter i = 9+i := by unfold invLetter; omega
  rw [← h, hInv]

private theorem S_pairs (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (x : E) :
    S U x = ∑ i ∈ Finset.range 9, (U i x + (U i).symm x) := by
  unfold S
  rw [show (18 : Nat) = 9+9 from rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inv_pair U hInv i (Finset.mem_range.mp hi)]
  rfl

private theorem inner_iso (V : E ≃ₗᵢ[ℝ] E) (x y : E) :
    inner ℝ x (V y) = inner ℝ (V.symm x) y := by
  calc
    inner ℝ x (V y) = inner ℝ (V (V.symm x)) (V y) := by simp
    _ = _ := V.inner_map_map _ _

theorem S_symmetric (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (x y : E) :
    inner ℝ x (S U y) = inner ℝ (S U x) y := by
  rw [S_pairs U hInv, S_pairs U hInv, inner_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_add_right, inner_add_left, inner_iso (U i), inner_iso (U i).symm]
  simp [add_comm]

theorem lap_energy (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (x : E) :
    inner ℝ x (lap U x) = energy U x := by
  unfold lap energy
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, S_pairs U hInv, inner_sum]
  have hterm (i : Nat) : generatorEnergy U x i =
      2 * ‖x‖^2 - inner ℝ x (U i x + (U i).symm x) := by
    unfold generatorEnergy
    rw [← real_inner_self_eq_norm_sq (U i x - x)]
    simp only [inner_sub_left, inner_sub_right, inner_add_right,
      real_inner_self_eq_norm_sq, (U i).norm_map, inner_iso (U i).symm]
    rw [(real_inner_comm (U i x) x)]
    simp only [LinearIsometryEquiv.symm_symm]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  norm_num [Finset.sum_const]; ring

/-- The signed quadratic target evaluated on literal words. -/
theorem lap_sq_expansion (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (x : E) :
    ‖lap U x‖^2 =
      324*‖x‖^2 - 36*(∑ i ∈ Finset.range 18, inner ℝ x (U i x)) +
        ∑ i ∈ Finset.range 18, ∑ j ∈ Finset.range 18,
          inner ℝ x (U i (U j x)) := by
  have hh : inner ℝ x (S U (S U x)) =
      ∑ i ∈ Finset.range 18, ∑ j ∈ Finset.range 18, inner ℝ x (U i (U j x)) := by
    unfold S
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sum, inner_sum]
  have hS := S_symmetric U hInv x (S U x)
  rw [real_inner_self_eq_norm_sq, hh] at hS
  have hlin : inner ℝ x (S U x) =
      ∑ i ∈ Finset.range 18, inner ℝ x (U i x) := by
    simp [S, inner_sum]
  rw [← real_inner_self_eq_norm_sq (lap U x)]
  unfold lap
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hlin' : inner ℝ (S U x) x =
      ∑ i ∈ Finset.range 18, inner ℝ x (U i x) :=
    (real_inner_comm _ _).trans hlin
  simp only [hlin, hlin', ← hS]
  ring

def termScalar (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) (k : Nat) : ℝ :=
  ((term s g k).2 : ℝ) * inner ℝ x (eval U (term s g k).1 x)

theorem inner_evalIds (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) (ids : List Nat) :
    inner ℝ x (evalIds U s g x ids) = (ids.map (termScalar U s g x)).sum := by
  induction ids with
  | nil => simp [evalIds]
  | cons k ids ih =>
      change inner ℝ x (termVector U s g x k + evalIds U s g x ids) =
        termScalar U s g x k + (ids.map (termScalar U s g x)).sum
      rw [inner_add_right, ih]
      simp [termVector, termScalar, inner_smul_right]

/-- The exact canonical term IDs split into the 241^2 Gram terms and
the constant, linear and 18^2 target terms. The result keeps all scaling
factors literal, including the factor of five in the Gram numerators. -/
theorem canonical_term_scalar (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (s : Array Word) (g : Array (Array Int)) (x : E) :
    inner ℝ x (evalIds U s g x (List.range nTerms)) =
      -5 * (∑ i ∈ Finset.range 241, ∑ j ∈ Finset.range 241,
        (gramEntry g i j : ℝ) *
          inner ℝ (eval U (s[i]?.getD []) x) (eval U (s[j]?.getD []) x)) +
      (5000000000000 : ℝ) * (‖lap U x‖^2 - (1/5:ℝ) * energy U x) := by
  rw [inner_evalIds, sum_range_map]
  have hG : (∑ k ∈ Finset.range nPairs, termScalar U s g x k) =
      -5 * (∑ i ∈ Finset.range 241, ∑ j ∈ Finset.range 241,
        (gramEntry g i j : ℝ) *
          inner ℝ (eval U (s[i]?.getD []) x) (eval U (s[j]?.getD []) x)) := by
    rw [Finset.mul_sum]
    have he : (∑ k ∈ Finset.range nPairs, termScalar U s g x k) =
        ∑ k ∈ Finset.range nPairs, -5 * ((gramEntry g (k/241) (k%241) : ℝ) *
          inner ℝ (eval U (s[k/241]?.getD []) x) (eval U (s[k%241]?.getD []) x)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      unfold termScalar term
      rw [if_pos h, reduced_product_eval U hInv]
      change ((-5 * gramEntry g (k/241) (k%241) : Int) : ℝ) *
        inner ℝ x ((eval U (s[k/241]?.getD [])).symm (eval U (s[k%241]?.getD []) x)) = _
      rw [← inner_inverse_product]
      push_cast
      ring
    rw [he, nPairs, rectangular_sum (fun i j => -5 * ((gramEntry g i j : ℝ) *
      inner ℝ (eval U (s[i]?.getD []) x) (eval U (s[j]?.getD []) x))) 241 241 (by decide)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  have hConst : termScalar U s g x nPairs =
      (324 * (5000000000000 : ℝ) - 18 * 1000000000000) * ‖x‖^2 := by
    unfold termScalar term nPairs denominator scaleSq
    norm_num [eval_nil, real_inner_self_eq_norm_sq]
  have hLin : (∑ i ∈ Finset.range 18, termScalar U s g x (nPairs+1+i)) =
      (-36 * (5000000000000 : ℝ) + 1000000000000) *
        ∑ i ∈ Finset.range 18, inner ℝ x (U i x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold termScalar term
    rw [if_neg (by omega : ¬ nPairs+1+i < nPairs)]
    have hq : nPairs+1+i-nPairs = 1+i := by omega
    simp only [hq]
    rw [if_neg (by omega : ¬ 1+i = 0), if_pos (by omega : 1+i ≤ 18)]
    have hindex : 1+i-1 = i := by omega
    rw [hindex]
    norm_num [denominator, scaleSq, eval_cons, eval_nil]
  have hQuad : (∑ k ∈ Finset.range (18*18), termScalar U s g x (nPairs+19+k)) =
      (5000000000000 : ℝ) * ∑ i ∈ Finset.range 18, ∑ j ∈ Finset.range 18,
          inner ℝ x (U i (U j x)) := by
    have he : (∑ k ∈ Finset.range (18*18), termScalar U s g x (nPairs+19+k)) =
        ∑ k ∈ Finset.range (18*18), (5000000000000 : ℝ) *
          inner ℝ x (U (k/18) (U (k%18) x)) := by
      apply Finset.sum_congr rfl
      intro k hk
      unfold termScalar term
      rw [if_neg (by omega : ¬ nPairs+19+k < nPairs)]
      have hq : nPairs+19+k-nPairs = 19+k := by omega
      simp only [hq]
      rw [if_neg (by omega : ¬ 19+k = 0), if_neg (by omega : ¬ 19+k ≤ 18)]
      have hp : 19+k-19 = k := by omega
      rw [hp, reduce_preserves U hInv]
      norm_num [denominator, eval_cons, eval_nil]
    rw [he, rectangular_sum (fun i j => (5000000000000 : ℝ) *
      inner ℝ x (U i (U j x))) 18 18 (by decide), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  have hEnergy : energy U x = 18*‖x‖^2 -
      ∑ i ∈ Finset.range 18, inner ℝ x (U i x) := by
    rw [← lap_energy U hInv]
    simp [lap, S, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_sum]
  unfold nTerms
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    hG, Finset.sum_range_one]
  simp only [Nat.add_zero]
  rw [hConst, hLin, hQuad, lap_sq_expansion U hInv, hEnergy]
  ring

/-- Scaled SOS identity for the canonical roster. The sole Gram premise
here is that the integer table is the real square factor's Gram matrix.
The concrete GA09 arithmetic checks will discharge that premise. -/
theorem canonical_sos {K : Type*} [Fintype K]
    (U : Nat → E ≃ₗᵢ[ℝ] E) (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (s : Array Word) (g : Array (Array Int)) (F : K → Fin 241 → ℝ)
    (hGram : ∀ i j : Fin 241,
      (gramEntry g i j : ℝ) = ∑ k, F k i * F k j) (x : E) :
    ‖lap U x‖^2 - (1/5:ℝ) * energy U x =
      (∑ k, (‖∑ i : Fin 241, F k i • eval U (s[i.val]?.getD []) x‖ / 1000000)^2) +
      inner ℝ x (evalIds U s g x (List.range nTerms)) / 5000000000000 := by
  have h := canonical_term_scalar U hInv s g x
  simp only [Finset.sum_range] at h
  simp_rw [hGram] at h
  rw [← gram_energy F (fun i : Fin 241 => eval U (s[i.val]?.getD []) x)] at h
  have hs : (∑ k, (‖∑ i : Fin 241, F k i • eval U (s[i.val]?.getD []) x‖ / 1000000)^2) =
      (∑ k, ‖∑ i : Fin 241, F k i • eval U (s[i.val]?.getD []) x‖^2) / 1000000000000 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hs]
  linarith

end Hilbert
end GA13.SOSIdentity

#audit_axioms GA13.SOSIdentity.rectangular_sum
#audit_axioms GA13.SOSIdentity.S_symmetric
#audit_axioms GA13.SOSIdentity.lap_energy
#audit_axioms GA13.SOSIdentity.lap_sq_expansion
#audit_axioms GA13.SOSIdentity.inner_evalIds
#audit_axioms GA13.SOSIdentity.canonical_term_scalar
#audit_axioms GA13.SOSIdentity.canonical_sos
