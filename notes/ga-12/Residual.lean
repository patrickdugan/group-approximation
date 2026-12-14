import GA12.Aggregate
import GA07.Analytic

/-! Signed word energy, positive residual charges, and scaled quadratic
form for the globally checked ledger. -/
namespace GA12.Residual

open scoped BigOperators
open GA09.Gram GA09.Soundness GA08.Ledger GA12.Aggregate
open GA11.Primitive GA10.Soundness
open GroupApproximation.LiteralNonMFPresentation

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def generatorEnergy (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) (j : Nat) : ℝ :=
  ‖U j x - x‖ ^ 2

def energy (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) : ℝ :=
  ∑ j ∈ Finset.range 9, generatorEnergy U x j

theorem energy_nonneg (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) : 0 ≤ energy U x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem affineU_period (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (a : Nat) :
    affineU F (a % 18) = affineU F a := by
  simp [affineU, affineAssign, imageAt]

theorem signed_displacement (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (hperiod : ∀ a, U (a % 18) = U a) (a : Nat) (x : E) :
    ‖U a x - x‖ = ‖U (a % 9) x - x‖ := by
  by_cases ha : a % 18 < 9
  · have he : a % 18 = a % 9 := by omega
    rw [← hperiod a, he]
  · have he : invLetter (a % 9) = a % 18 := by unfold invLetter; omega
    rw [← hperiod a, ← he, hInv]
    exact GroupApproximation.GA07.inverse_displacement (U (a % 9)) x

private theorem wordEval_eq (U : Nat → E ≃ₗᵢ[ℝ] E) (w : Word) (x : E) :
    GroupApproximation.GA07.wordEval U w x = eval U w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [GroupApproximation.GA07.wordEval, eval_cons, ih]
      rfl

/-- Counting signed letters by their unsigned generator index. -/
theorem signed_count_sum (w : Word) (e : Nat → ℝ) :
    (w.map fun a => e (a % 9)).sum =
      ∑ j ∈ Finset.range 9, ((w.filter fun a => a % 9 == j).length : ℝ) * e j := by
  induction w with
  | nil => simp
  | cons a w ih =>
      have hc (j : Nat) :
          (((a :: w).filter fun b => b % 9 == j).length : ℝ) =
            (if a % 9 = j then 1 else 0) + ((w.filter fun b => b % 9 == j).length : ℝ) := by
        by_cases h : a % 9 = j <;> simp [h, Nat.cast_succ, add_comm]
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp_rw [hc, add_mul, Finset.sum_add_distrib]
      have hm : a % 9 ∈ Finset.range 9 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
      congr 1
      symm
      simp [ite_mul, hm, eq_comm]

theorem word_charge_bound (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (hperiod : ∀ a, U (a % 18) = U a) (w : Word) (x : E) :
    ‖eval U w x - x‖ ^ 2 ≤
      ∑ j ∈ Finset.range 9,
        ((w.length * (w.filter fun a => a % 9 == j).length : Nat) : ℝ) * generatorEnergy U x j := by
  have h := GroupApproximation.GA07.word_displacement_sq_le U w x
  rw [wordEval_eq] at h
  have hm : (w.map fun a => ‖U a x - x‖ ^ 2) =
      (w.map fun a => generatorEnergy U x (a % 9)) := by
    apply List.map_congr_left
    intro a ha
    unfold generatorEnergy
    rw [signed_displacement U hInv hperiod a x]
  rw [hm] at h
  have hs := signed_count_sum w (generatorEnergy U x)
  change ‖eval U w x - x‖ ^ 2 ≤
    (w.length : ℝ) * (w.map fun a => generatorEnergy U x (a % 9)).sum at h
  rw [hs, Finset.mul_sum] at h
  simpa only [Nat.cast_mul, mul_assoc] using h

/-- The integer charge of a single residual root bounds its shifted
inner product. A negative coefficient contributes nonnegative energy. -/
theorem class_residual_shift (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (hperiod : ∀ a, U (a % 18) = U a) (c : FlowClass) (x : E) :
    -(∑ j ∈ Finset.range 9, (charge c j : ℝ) * generatorEnergy U x j) / 2 ≤
      inner ℝ x (resEval U c x - (c.net : ℝ) • x) := by
  let w := c.words[c.root]?.getD []
  have hv : ‖eval U w x‖ = ‖x‖ := (eval U w).norm_map x
  have hp := GroupApproximation.GA07.equal_norm_inner_sub x (eval U w x) hv
  change _ ≤ inner ℝ x ((c.net : ℝ) • eval U w x - (c.net : ℝ) • x)
  rw [← smul_sub, inner_smul_right, hp]
  by_cases hn : 0 ≤ c.net
  · have hcast : (c.net.toNat : ℝ) = (c.net : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    have hw := word_charge_bound U hInv hperiod w x
    have hmul := mul_le_mul_of_nonneg_left hw (show 0 ≤ (c.net : ℝ) by exact_mod_cast hn)
    have hcharge : (∑ j ∈ Finset.range 9, (charge c j : ℝ) * generatorEnergy U x j) =
        (c.net : ℝ) * ∑ j ∈ Finset.range 9,
          ((w.length * (w.filter fun a => a % 9 == j).length : Nat) : ℝ) * generatorEnergy U x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp [charge, w, Nat.cast_mul, hcast, mul_assoc]
    rw [hcharge]
    linarith
  · have hz : c.net.toNat = 0 := by omega
    have hnonpos : (c.net : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
    have hnn : 0 ≤ (c.net : ℝ) * (-(‖eval U w x - x‖ ^ 2) / 2) :=
      mul_nonneg_of_nonpos_of_nonpos hnonpos
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    simpa [charge, hz] using hnn

theorem total_residual_shift (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (hperiod : ∀ a, U (a % 18) = U a) (cs : List FlowClass) (x : E) :
    -(∑ j ∈ Finset.range 9, (totalCharge cs j : ℝ) * generatorEnergy U x j) / 2 ≤
      inner ℝ x (resSum U cs x - (totalAug cs : ℝ) • x) := by
  induction cs with
  | nil => simp [totalCharge, totalAug, resSum]
  | cons c cs ih =>
      have h1 := class_residual_shift U hInv hperiod c x
      have hr : resSum U (c :: cs) x - (totalAug (c :: cs) : ℝ) • x =
          (resEval U c x - (c.net : ℝ) • x) +
          (resSum U cs x - (totalAug cs : ℝ) • x) := by
        simp only [resSum, totalAug, List.map_cons, List.sum_cons, Int.cast_add, add_smul]
        abel
      have hc : (∑ j ∈ Finset.range 9, (totalCharge (c :: cs) j : ℝ) * generatorEnergy U x j) =
          (∑ j ∈ Finset.range 9, (charge c j : ℝ) * generatorEnergy U x j) +
          ∑ j ∈ Finset.range 9, (totalCharge cs j : ℝ) * generatorEnergy U x j := by
        simp only [totalCharge, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
          Finset.sum_add_distrib]
      rw [hr, inner_add_right, hc]
      linarith

/-- The ledger's augmentation and nine charge gates imply the residual
bound with no additional word-energy premise. -/
theorem literal_ledger_residual (F : BaseGenerator → E ≃ₗᵢ[ℝ] E)
    (bs : List Batch) (hg : gate (bundleSummary bs) = true) (x : E) :
    -(140000000000 : ℝ) * energy (affineU F) x ≤
      inner ℝ x (resSum (affineU F) (allClasses bs) x) := by
  have h := total_residual_shift (affineU F)
    (affineAssign_inverse _ (originalAssign_inverse F)) (affineU_period F) (allClasses bs) x
  have ha := gate_aug (bundleSummary bs) hg
  rw [bundle_aug] at ha
  rw [ha, Int.cast_zero, zero_smul, sub_zero] at h
  have hc : (∑ j ∈ Finset.range 9, (totalCharge (allClasses bs) j : ℝ) * generatorEnergy (affineU F) x j) ≤
      (280000000000 : ℝ) * energy (affineU F) x := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hb := gate_charge (bundleSummary bs) hg j (Finset.mem_range.mp hj)
    rw [bundle_charge bs j (Finset.mem_range.mp hj)] at hb
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _)
  linarith

theorem literal_ledger_quadratic_bound (F : BaseGenerator → E ≃ₗᵢ[ℝ] E)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (bs : List Batch) (hb : ledgerOK bs = true)
    (hg : gate (bundleSummary bs) = true) (x : E) :
    -(7 / 250 : ℝ) * energy (affineU F) x - 100000 * δ * ‖x‖ ^ 2 ≤
      inner ℝ x (rawSum (affineU F) (allClasses bs) x) / 5000000000000 := by
  let r := rawSum (affineU F) (allClasses bs) x
  let v := resSum (affineU F) (allClasses bs) x
  have ht : ‖r - v‖ ≤ (500000000000000000 : ℝ) * δ * ‖x‖ :=
    literal_ledger_transport F δ hδ hbase bs hb hg x
  have hr : -(140000000000 : ℝ) * energy (affineU F) x ≤ inner ℝ x v :=
    literal_ledger_residual F bs hg x
  have hi : |inner ℝ x (r - v)| ≤ (500000000000000000 : ℝ) * δ * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖x‖ * ‖r - v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * ((500000000000000000 : ℝ) * δ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ = _ := by ring
  have hneg := neg_le_of_abs_le hi
  rw [inner_sub_right] at hneg
  change _ ≤ inner ℝ x r / 5000000000000
  linarith

/-- The only remaining polynomial premise is the scaled SOS identity.
All rewrite and residual estimates have been supplied by the ledger. -/
theorem literal_ledger_gap {K : Type*} [Fintype K]
    (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (bs : List Batch) (hb : ledgerOK bs = true)
    (hg : gate (bundleSummary bs) = true) (x : E)
    (lapSq : ℝ) (q : K → ℝ)
    (hpoly : lapSq - (1 / 5 : ℝ) * energy (affineU F) x =
      (∑ k, q k ^ 2) + inner ℝ x (rawSum (affineU F) (allClasses bs) x) / 5000000000000) :
    (43 / 250 : ℝ) * energy (affineU F) x - 100000 * δ * ‖x‖ ^ 2 ≤ lapSq := by
  have h := literal_ledger_quadratic_bound F δ hδ hbase bs hb hg x
  have hq : 0 ≤ ∑ k, q k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

end Hilbert
end GA12.Residual

#audit_axioms GA12.Residual.energy_nonneg
#audit_axioms GA12.Residual.affineU_period
#audit_axioms GA12.Residual.signed_displacement
#audit_axioms GA12.Residual.signed_count_sum
#audit_axioms GA12.Residual.word_charge_bound
#audit_axioms GA12.Residual.class_residual_shift
#audit_axioms GA12.Residual.total_residual_shift
#audit_axioms GA12.Residual.literal_ledger_residual
#audit_axioms GA12.Residual.literal_ledger_quadratic_bound
#audit_axioms GA12.Residual.literal_ledger_gap
