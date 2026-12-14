import GA09.GramSoundness
import GA10.PathKernel

/-!
Soundness of a finite product of conjugated relator defects.
The result is pointwise on a real Hilbert space, hence directly supplies
the vector-distance premise of GA08's checked_flow_bound. Primitive
relator displacement bounds are explicit hypotheses.
-/
namespace GA10.Soundness

open GA09.Gram GA09.Soundness GA10.Path

section Word

variable {G : Type*} [Group G]

theorem checked_path_eval (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (rs : Array Relator) (u v : Word) (budget : Nat) (as : List Atom)
    (hc : checkPath rs u v budget as = true) :
    eval U (pathWord rs as) = eval U u * (eval U v)⁻¹ := by
  have hw : reduceWord (pathWord rs as) = reduceWord (u ++ invWord v) := by
    unfold checkPath at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    tauto
  have h := congrArg (eval U) hw
  rw [reduce_preserves U hInv, reduce_preserves U hInv,
    eval_append, eval_inverse_word U hInv] at h
  exact h

theorem atom_eval (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (rs : Array Relator) (a : Atom) :
    eval U (atomWord rs a) =
      eval U a.conjugator *
        (if a.negative then (eval U (lookup rs a.rel).word)⁻¹
          else eval U (lookup rs a.rel).word) *
        (eval U a.conjugator)⁻¹ := by
  cases h : a.negative with
  | false => simp [atomWord, h, eval_append, eval_inverse_word U hInv, mul_assoc]
  | true => simp [atomWord, h, eval_append, eval_inverse_word U hInv, mul_assoc]

end Word

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform displacement bound for an orthogonal operator. -/
def PointBound (U : E ≃ₗᵢ[ℝ] E) (r : ℝ) : Prop :=
  ∀ x, ‖U x - x‖ ≤ r * ‖x‖

theorem bound_one : PointBound (1 : E ≃ₗᵢ[ℝ] E) 0 := by
  intro x
  simp

theorem bound_mul (U V : E ≃ₗᵢ[ℝ] E) (a b : ℝ)
    (hu : PointBound U a) (hv : PointBound V b) :
    PointBound (U * V) (a + b) := by
  intro x
  change ‖U (V x) - x‖ ≤ (a + b) * ‖x‖
  have he : U (V x) - x = U (V x - x) + (U x - x) := by
    rw [map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖U (V x - x)‖ + ‖U x - x‖ := norm_add_le _ _
    _ = ‖V x - x‖ + ‖U x - x‖ := by rw [U.norm_map]
    _ ≤ b * ‖x‖ + a * ‖x‖ := add_le_add (hv x) (hu x)
    _ = _ := by ring

theorem bound_inverse (U : E ≃ₗᵢ[ℝ] E) (a : ℝ)
    (h : PointBound U a) : PointBound U⁻¹ a := by
  intro x
  change ‖U.symm x - x‖ ≤ a * ‖x‖
  have hx := h (U.symm x)
  rw [U.apply_symm_apply, U.symm.norm_map, norm_sub_rev] at hx
  exact hx

theorem bound_conjugate (U V : E ≃ₗᵢ[ℝ] E) (a : ℝ)
    (h : PointBound V a) : PointBound (U * V * U⁻¹) a := by
  intro x
  change ‖U (V (U.symm x)) - x‖ ≤ a * ‖x‖
  have he : U (V (U.symm x)) - x =
      U (V (U.symm x) - U.symm x) := by
    rw [map_sub, U.apply_symm_apply]
  rw [he, U.norm_map]
  simpa only [U.symm.norm_map] using h (U.symm x)

theorem atom_bound (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (rs : Array Relator) (δ : ℝ)
    (hRel : ∀ i, i < rs.size →
      PointBound (eval U (lookup rs i).word) ((lookup rs i).cost * δ))
    (a : Atom) (ha : atomOK rs a = true) :
    PointBound (eval U (atomWord rs a)) ((lookup rs a.rel).cost * δ) := by
  have hi : a.rel < rs.size := by
    unfold atomOK at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  rw [atom_eval U hInv]
  apply bound_conjugate
  cases h : a.negative with
  | false => simpa [h] using hRel a.rel hi
  | true => simpa [h] using bound_inverse _ _ (hRel a.rel hi)

theorem path_bound (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (rs : Array Relator) (δ : ℝ)
    (hRel : ∀ i, i < rs.size →
      PointBound (eval U (lookup rs i).word) ((lookup rs i).cost * δ))
    (as : List Atom) (ha : as.all (atomOK rs) = true) :
    PointBound (eval U (pathWord rs as)) ((pathCost rs as : ℝ) * δ) := by
  induction as with
  | nil => simpa [pathWord, pathCost] using (bound_one (E := E))
  | cons a as ih =>
      have hh := List.all_eq_true.mp ha
      have h1 := atom_bound U hInv rs δ hRel a (hh a (by simp))
      have ht : as.all (atomOK rs) = true :=
        List.all_eq_true.mpr fun b hb => hh b (List.mem_cons_of_mem a hb)
      have h2 := ih ht
      have he : eval U (pathWord rs (a :: as)) =
          eval U (atomWord rs a) * eval U (pathWord rs as) := by
        simp [pathWord, eval_append]
      rw [he]
      have h := bound_mul _ _ _ _ h1 h2
      have hc : (pathCost rs (a :: as) : ℝ) * δ =
          ((lookup rs a.rel).cost : ℝ) * δ + (pathCost rs as : ℝ) * δ := by
        simp [pathCost, add_mul]
      rw [hc]
      exact h

/-- A verified integer path yields a real Hilbert-space distance bound
for arbitrary assigned orthogonal generators. The primitive relator
displacement bounds are the only representation-specific premises. -/
theorem checked_path_bound (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (rs : Array Relator) (δ : ℝ) (hδ : 0 ≤ δ)
    (hRel : ∀ i, i < rs.size →
      PointBound (eval U (lookup rs i).word) ((lookup rs i).cost * δ))
    (u v : Word) (budget : Nat) (as : List Atom)
    (hc : checkPath rs u v budget as = true) (x : E) :
    ‖eval U u x - eval U v x‖ ≤ (budget : ℝ) * δ * ‖x‖ := by
  have hok : as.all (atomOK rs) = true := by
    unfold checkPath at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    tauto
  have hcost : pathCost rs as ≤ budget := by
    unfold checkPath at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    tauto
  have h := path_bound U hInv rs δ hRel as hok
  rw [checked_path_eval U hInv rs u v budget as hc] at h
  have hx := h (eval U v x)
  change ‖eval U u ((eval U v).symm (eval U v x)) - eval U v x‖ ≤
    (pathCost rs as : ℝ) * δ * ‖eval U v x‖ at hx
  rw [(eval U v).symm_apply_apply, (eval U v).norm_map] at hx
  have hcast : (pathCost rs as : ℝ) ≤ (budget : ℝ) := by exact_mod_cast hcost
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcast hδ) (norm_nonneg _))

end Hilbert
end GA10.Soundness

#audit_axioms GA10.Soundness.checked_path_eval
#audit_axioms GA10.Soundness.atom_eval
#audit_axioms GA10.Soundness.bound_one
#audit_axioms GA10.Soundness.bound_mul
#audit_axioms GA10.Soundness.bound_inverse
#audit_axioms GA10.Soundness.bound_conjugate
#audit_axioms GA10.Soundness.atom_bound
#audit_axioms GA10.Soundness.path_bound
#audit_axioms GA10.Soundness.checked_path_bound
