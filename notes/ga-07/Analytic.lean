import Mathlib
import GroupApproximation.Meta.AxiomGuard

/-!
# GA-07: analytic interface for the finite affine SOS certificate

The literal word evaluation requires no exact representation of the affine
presentation. Finite coefficient data and the spectral projection/rank
reversal interface are separate obligations.
-/

namespace GroupApproximation.GA07
open scoped BigOperators

section Word
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of a literal word in assigned orthogonal operators. -/
def wordEval (U : I → E ≃ₗᵢ[ℝ] E) : List I → E → E
  | [], x => x
  | i :: w, x => U i (wordEval U w x)

theorem norm_wordEval (U : I → E ≃ₗᵢ[ℝ] E) (w : List I) (x : E) :
    ‖wordEval U w x‖ = ‖x‖ := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [wordEval, (U i).norm_map, ih]

theorem word_displacement_le (U : I → E ≃ₗᵢ[ℝ] E) (w : List I) (x : E) :
    ‖wordEval U w x - x‖ ≤ (w.map fun i ↦ ‖U i x - x‖).sum := by
  induction w with
  | nil => simp [wordEval]
  | cons i w ih =>
      simp only [wordEval, List.map_cons, List.sum_cons]
      have h :
          U i (wordEval U w x) - x =
            U i (wordEval U w x - x) + (U i x - x) := by
        rw [map_sub]
        abel
      rw [h]
      calc
        ‖U i (wordEval U w x - x) + (U i x - x)‖ ≤
            ‖U i (wordEval U w x - x)‖ + ‖U i x - x‖ := norm_add_le _ _
        _ = ‖wordEval U w x - x‖ + ‖U i x - x‖ := by rw [(U i).norm_map]
        _ ≤ ‖U i x - x‖ + (w.map fun j ↦ ‖U j x - x‖).sum := by linarith

private theorem list_cauchy (l : List ℝ) :
    l.sum ^ 2 ≤ (l.length : ℝ) * (l.map fun a ↦ a ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : l.length = 0
      · have hl : l = [] := List.length_eq_zero_iff.mp h
        subst l
        simp
      · have hn : (0 : ℝ) < (l.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
        have hi := mul_le_mul_of_nonneg_left ih (show 0 ≤ (l.length : ℝ) + 1 by positivity)
        have hp : (l.length : ℝ) * (a + l.sum) ^ 2 ≤
            (l.length : ℝ) * ((l.length : ℝ) + 1) *
              (a ^ 2 + (l.map fun x ↦ x ^ 2).sum) := by
          nlinarith only [hi, sq_nonneg ((l.length : ℝ) * a - l.sum)]
        by_contra! hbad
        have hpos := mul_pos hn (sub_pos.mpr hbad)
        nlinarith only [hp, hpos]

/-- Squared displacement charged by word length times the sum of squared
letter displacements. -/
theorem word_displacement_sq_le (U : I → E ≃ₗᵢ[ℝ] E) (w : List I) (x : E) :
    ‖wordEval U w x - x‖ ^ 2 ≤
      (w.length : ℝ) * (w.map fun i ↦ ‖U i x - x‖ ^ 2).sum := by
  have ht := word_displacement_le U w x
  have h0 : 0 ≤ (w.map fun i ↦ ‖U i x - x‖).sum := (norm_nonneg _).trans ht
  have hc := list_cauchy (w.map fun i ↦ ‖U i x - x‖)
  calc
    ‖wordEval U w x - x‖ ^ 2 ≤
        ((w.map fun i ↦ ‖U i x - x‖).sum) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) h0).2 ht
    _ ≤ (w.length : ℝ) * (w.map fun i ↦ ‖U i x - x‖ ^ 2).sum := by
      simpa only [List.length_map, List.map_map, Function.comp_def] using hc

theorem inverse_displacement (U : E ≃ₗᵢ[ℝ] E) (x : E) :
    ‖U.symm x - x‖ = ‖U x - x‖ := by
  calc
    ‖U.symm x - x‖ = ‖U (U.symm x - x)‖ := (U.norm_map _).symm
    _ = ‖x - U x‖ := by simp [map_sub]
    _ = ‖U x - x‖ := norm_sub_rev _ _
end Word

section Transport
variable {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conservation of the coefficient flow gives the exact vector
decomposition. -/
theorem coefficient_flow_identity (b : I → ℝ) (m : I → I → ℝ) (v : I → E)
    (hflow : ∀ i, b i = (∑ j, m i j) - (∑ j, m j i)) :
    (∑ i, b i • v i) = ∑ i, ∑ j, m i j • (v i - v j) := by
  classical
  have hswap : (∑ i, ∑ j, m j i • v i) = ∑ i, ∑ j, m i j • v j :=
    Finset.sum_comm
  calc
    (∑ i, b i • v i) =
        ∑ i, ((∑ j, m i j • v i) - (∑ j, m j i • v i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hflow i, sub_smul, Finset.sum_smul, Finset.sum_smul]
    _ = (∑ i, ∑ j, m i j • v i) - (∑ i, ∑ j, m j i • v i) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ i, ∑ j, m i j • (v i - v j) := by
      rw [hswap]
      simp only [smul_sub, Finset.sum_sub_distrib]

/-- A feasible flow with proved pairwise distances bounds the polynomial
evaluation error. Optimality is unnecessary. -/
theorem coefficient_transport_norm (b : I → ℝ) (m : I → I → ℝ)
    (v : I → E) (cost : I → I → ℝ) (ε : ℝ)
    (hflow : ∀ i, b i = (∑ j, m i j) - (∑ j, m j i))
    (hm : ∀ i j, 0 ≤ m i j)
    (hd : ∀ i j, ‖v i - v j‖ ≤ cost i j * ε) :
    ‖∑ i, b i • v i‖ ≤ (∑ i, ∑ j, m i j * cost i j) * ε := by
  rw [coefficient_flow_identity b m v hflow]
  calc
    ‖∑ i, ∑ j, m i j • (v i - v j)‖ ≤
        ∑ i, ‖∑ j, m i j • (v i - v j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖m i j • (v i - v j)‖ := by
      exact Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, m i j * (cost i j * ε) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm i j)]
      exact mul_le_mul_of_nonneg_left (hd i j) (hm i j)
    _ = (∑ i, ∑ j, m i j * cost i j) * ε := by
      simp_rw [Finset.sum_mul, mul_assoc]
end Transport

section Residual
variable {I J : Type*} [Fintype I] [Fintype J]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem equal_norm_inner_sub (x v : E) (hv : ‖v‖ = ‖x‖) :
    inner ℝ x (v - x) = -(‖v - x‖ ^ 2) / 2 := by
  have hc : inner ℝ v x = inner ℝ x v := real_inner_comm _ _
  have h : ‖v - x‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ x v - inner ℝ x v + ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (v - x)]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hc]
    ring
  rw [hv] at h
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Absorb an augmentation-zero residual by a per-generator displacement
budget, charging only positive coefficients. -/
theorem residual_absorption (x : E) (v : I → E) (r : I → ℝ)
    (charge : I → J → ℝ) (energy : J → ℝ) (L : ℝ)
    (haug : ∑ i, r i = 0)
    (hnorm : ∀ i, ‖v i‖ = ‖x‖)
    (hword : ∀ i, ‖v i - x‖ ^ 2 ≤ ∑ j, charge i j * energy j)
    (he : ∀ j, 0 ≤ energy j)
    (hbudget : ∀ j, ∑ i, max (r i) 0 * charge i j ≤ 2 * L) :
    -(L * ∑ j, energy j) ≤ inner ℝ x (∑ i, r i • v i) := by
  have hshift : (∑ i, r i * inner ℝ x (v i - x)) =
      ∑ i, r i * inner ℝ x (v i) := by
    simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, haug, zero_mul, sub_zero]
  have hterm (i : I) :
      -(max (r i) 0 * (∑ j, charge i j * energy j)) / 2 ≤
          r i * inner ℝ x (v i - x) := by
    rw [equal_norm_inner_sub x (v i) (hnorm i)]
    by_cases hi : 0 ≤ r i
    · rw [max_eq_left hi]
      have h := mul_le_mul_of_nonneg_left (hword i) hi
      linarith
    · have hi' : r i ≤ 0 := le_of_lt (lt_of_not_ge hi)
      rw [max_eq_right hi']
      have h : 0 ≤ r i * (-(‖v i - x‖ ^ 2) / 2) :=
        mul_nonneg_of_nonpos_of_nonpos hi'
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      simpa using h
  have hsum : (∑ i, max (r i) 0 * (∑ j, charge i j * energy j)) ≤
      2 * L * (∑ j, energy j) := by
    calc
      (∑ i, max (r i) 0 * (∑ j, charge i j * energy j)) =
          ∑ i, ∑ j, (max (r i) 0 * charge i j) * energy j := by
        simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, (max (r i) 0 * charge i j) * energy j := Finset.sum_comm
      _ = ∑ j, (∑ i, max (r i) 0 * charge i j) * energy j := by
        simp_rw [Finset.sum_mul]
      _ ≤ ∑ j, (2 * L) * energy j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbudget j) (he j)
      _ = 2 * L * (∑ j, energy j) := by rw [Finset.mul_sum]
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hterm i)
  simp only [neg_div, Finset.sum_neg_distrib] at ht
  rw [← Finset.sum_div, hshift] at ht
  rw [inner_sum]
  simp only [inner_smul_right]
  linarith
end Residual

section Assembly
theorem quadratic_gap_assembly {K : Type*} [Fintype K]
    (energy lapSq normSq target loss error : ℝ) (q : K → ℝ)
    (residual transport : ℝ)
    (hdecomp : lapSq - target * energy =
      (∑ k, q k ^ 2) + residual + transport)
    (hres : -(loss * energy) ≤ residual)
    (htransport : -(error * normSq) ≤ transport) :
    (target - loss) * energy - error * normSq ≤ lapSq := by
  have hq : 0 ≤ ∑ k, q k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Exclude an interval by testing a concave quadratic at both endpoints. -/
theorem excluded_band (γ a b error t : ℝ)
    (ha : error < a * (γ - a)) (hb : error < b * (γ - b))
    (ht : t * (γ - t) ≤ error) :
    ¬ (a ≤ t ∧ t ≤ b) := by
  rintro ⟨hat, htb⟩
  by_cases h1 : a = t
  · subst a
    linarith
  by_cases h2 : t = b
  · subst b
    linarith
  have hp : 0 < t - a := sub_pos.mpr (lt_of_le_of_ne hat h1)
  have hq : 0 < b - t := sub_pos.mpr (lt_of_le_of_ne htb h2)
  have hA := mul_pos hq (sub_pos.mpr ha)
  have hB := mul_pos hp (sub_pos.mpr hb)
  have hC := mul_nonneg (sub_nonneg.mpr (hat.trans htb)) (mul_nonneg hp.le hq.le)
  have hD := mul_nonneg (sub_nonneg.mpr (hat.trans htb)) (sub_nonneg.mpr ht)
  nlinarith only [hA, hB, hC, hD]

theorem ga06_excluded_band (δ t : ℝ) (hδ : δ ≤ 3 / 125000000)
    (ht : t * ((43 / 250 : ℝ) - t) ≤ 100000 * δ) :
    ¬ ((961 / 62500 : ℝ) ≤ t ∧ t ≤ 1521 / 10000) := by
  apply excluded_band (43 / 250) (961 / 62500) (1521 / 10000) (100000 * δ) t
  · norm_num at *
    linarith
  · norm_num at *
    linarith
  · exact ht
end Assembly

section Corner
variable {R : Type*} [Ring R]

theorem anticommutator_identity (d e di ei : R)
    (hd : d * di = 1) (he : e * ei = 1) :
    (d * e + e * d) * di * ei = d * e * di * ei + 1 := by
  rw [add_mul, add_mul]
  have h : e * d * di * ei = 1 := by rw [mul_assoc e d di, hd, mul_one, he]
  rw [h]

theorem inverse_anticommutator (d e di : R)
    (hl : di * d = 1) (hr : d * di = 1) :
    di * (d * e + e * d) * di = e * di + di * e := by
  rw [mul_add, add_mul, ← mul_assoc di d e, hl, one_mul,
    ← mul_assoc di e d, mul_assoc (di * e) d di, hr, mul_one]

/-- Real trace estimate. The trace/norm interface is an explicit premise. -/
theorem anticommutator_trace_bound (tr : R →+ ℝ)
    (hcyc : ∀ a b : R, tr (a * b) = tr (b * a))
    (d e di : R) (hl : di * d = 1) (hr : d * di = 1) (ε : ℝ)
    (htr : |tr (di * (d * e + e * d) * di)| ≤ ε) :
    |tr (di * e)| ≤ ε / 2 := by
  rw [inverse_anticommutator d e di hl hr, map_add, hcyc e di, ← two_mul,
    abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)] at htr
  linarith

theorem ga06_negative_corner_impossible (η q : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 12000000000)
    (hupper : q ≤ ((31 / 250 : ℝ) +
      2 * (2 * (31 / 250 : ℝ) + 30 * (288 * η)) / (39 / 100 : ℝ)) ^ 2)
    (hlower : 2 - 71 * η ≤ q) : False := by
  have ha : 0 ≤ (31 / 250 : ℝ) +
      2 * (2 * (31 / 250 : ℝ) + 30 * (288 * η)) / (39 / 100 : ℝ) := by positivity
  have hb : (31 / 250 : ℝ) +
      2 * (2 * (31 / 250 : ℝ) + 30 * (288 * η)) / (39 / 100 : ℝ) ≤
      1396 / 1000 := by linarith
  have hs := (sq_le_sq₀ ha (show 0 ≤ (1396 / 1000 : ℝ) by norm_num)).2 hb
  norm_num at hs
  linarith
end Corner

end GroupApproximation.GA07

#audit_axioms GroupApproximation.GA07.word_displacement_sq_le
#audit_axioms GroupApproximation.GA07.inverse_displacement
#audit_axioms GroupApproximation.GA07.coefficient_flow_identity
#audit_axioms GroupApproximation.GA07.coefficient_transport_norm
#audit_axioms GroupApproximation.GA07.equal_norm_inner_sub
#audit_axioms GroupApproximation.GA07.residual_absorption
#audit_axioms GroupApproximation.GA07.quadratic_gap_assembly
#audit_axioms GroupApproximation.GA07.excluded_band
#audit_axioms GroupApproximation.GA07.ga06_excluded_band
#audit_axioms GroupApproximation.GA07.anticommutator_identity
#audit_axioms GroupApproximation.GA07.inverse_anticommutator
#audit_axioms GroupApproximation.GA07.anticommutator_trace_bound
#audit_axioms GroupApproximation.GA07.ga06_negative_corner_impossible
