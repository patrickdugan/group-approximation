import Mathlib
import GA09.GramKernel

/-! Soundness interfaces for the integer Gram certificate. Literal word
reduction is valid in any group of assigned operators with inverse letters,
including approximate representations of the presented affine group. -/

namespace GA09.Soundness

open scoped BigOperators
open GA09.Gram

section Word

variable {G : Type*} [Group G]

def eval (U : Nat → G) (w : Word) : G := (w.map U).prod

@[simp] theorem eval_nil (U : Nat → G) : eval U [] = 1 := rfl

@[simp] theorem eval_cons (U : Nat → G) (a : Nat) (w : Word) :
    eval U (a :: w) = U a * eval U w := rfl

theorem eval_append (U : Nat → G) (a b : Word) :
    eval U (a ++ b) = eval U a * eval U b := by
  simp [eval, List.prod_append]

/-- The reversed reduction stack has the same evaluated product after
pushing a letter as appending that letter to the forward word. -/
theorem push_eval (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (s : Word) (a : Nat) :
    eval U (pushLetter s a).reverse = eval U s.reverse * U a := by
  cases s with
  | nil => simp [pushLetter]
  | cons b bs =>
      by_cases h : invLetter b = a
      · subst a
        simp [pushLetter, List.reverse_cons, eval_append, hInv, mul_assoc]
      · simp [pushLetter, h, List.reverse_cons, eval_append, mul_assoc]

private theorem fold_eval (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (w s : Word) :
    eval U (w.foldl pushLetter s).reverse = eval U s.reverse * eval U w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
      rw [List.foldl_cons, ih, push_eval U hInv, eval_cons, mul_assoc]

theorem reduce_preserves (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (w : Word) :
    eval U (reduceWord w) = eval U w := by
  unfold reduceWord
  simpa using fold_eval U hInv w []

theorem eval_inverse_word (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (w : Word) :
    eval U (invWord w) = (eval U w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons a w ih =>
      have h : invWord (a :: w) = invWord w ++ [invLetter a] := by
        simp [invWord, List.reverse_cons]
      rw [h, eval_append, ih, eval_cons]
      simp [hInv, mul_inv_rev]

theorem reduced_product_eval (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (a b : Word) :
    eval U (reduceWord (invWord a ++ b)) = (eval U a)⁻¹ * eval U b := by
  rw [reduce_preserves U hInv, eval_append, eval_inverse_word U hInv]

end Word

section Coefficient

theorem checked_coefficient_sum (support : Array Word)
    (g : Array (Array Int)) (w : Word) (r : Int) (ids : List Nat)
    (h : checkCoefficient support g w r ids = true) :
    (ids.map fun k => (term support g k).2).sum = r := by
  unfold checkCoefficient at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem checked_term_word (support : Array Word)
    (g : Array (Array Int)) (w : Word) (r : Int) (ids : List Nat)
    (h : checkCoefficient support g w r ids = true) (k : Nat) (hk : k ∈ ids) :
    k < nTerms ∧ (term support g k).1 = w := by
  have hall : ids.all (fun k => decide (k < nTerms ∧ (term support g k).1 = w)) = true := by
    unfold checkCoefficient at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  exact of_decide_eq_true ((List.all_eq_true.mp hall) k hk)

end Coefficient

section Hilbert

variable {I K E : Type*} [Fintype I] [Fintype K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite real square factor gives precisely the quadratic form of
its Gram matrix. No approximate numerical positive-eigenvalue claim is
used in this identity. -/
theorem gram_energy (F : K → I → ℝ) (v : I → E) :
    (∑ k, ‖∑ i, F k i • v i‖ ^ 2) =
      ∑ i, ∑ j, (∑ k, F k i * F k j) * inner ℝ (v i) (v j) := by
  have hrow (k : K) :
      ‖∑ i, F k i • v i‖ ^ 2 =
        ∑ i, ∑ j, (F k i * F k j) * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [inner_smul_left, inner_smul_right, mul_assoc]
    ring
  calc
    (∑ k, ‖∑ i, F k i • v i‖ ^ 2) =
        ∑ k, ∑ i, ∑ j, (F k i * F k j) * inner ℝ (v i) (v j) :=
      Finset.sum_congr rfl (fun k _ => hrow k)
    _ = ∑ i, ∑ k, ∑ j, (F k i * F k j) * inner ℝ (v i) (v j) :=
      Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, (F k i * F k j) * inner ℝ (v i) (v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, (∑ k, F k i * F k j) * inner ℝ (v i) (v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]

theorem gram_energy_nonneg (F : K → I → ℝ) (v : I → E) :
    0 ≤ ∑ i, ∑ j, (∑ k, F k i * F k j) * inner ℝ (v i) (v j) := by
  rw [← gram_energy F v]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Hilbert

/-- The inverse-product form of a Gram inner product for arbitrary
orthogonal operators. This applies to a literal word evaluation. -/
theorem inner_inverse_product {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U V : E ≃ₗᵢ[ℝ] E) (x : E) :
    inner ℝ (U x) (V x) = inner ℝ x (U.symm (V x)) := by
  calc
    inner ℝ (U x) (V x) = inner ℝ (U x) (U (U.symm (V x))) := by simp
    _ = inner ℝ x (U.symm (V x)) := U.inner_map_map _ _

end GA09.Soundness

#audit_axioms GA09.Soundness.eval_append
#audit_axioms GA09.Soundness.push_eval
#audit_axioms GA09.Soundness.reduce_preserves
#audit_axioms GA09.Soundness.eval_inverse_word
#audit_axioms GA09.Soundness.reduced_product_eval
#audit_axioms GA09.Soundness.checked_coefficient_sum
#audit_axioms GA09.Soundness.checked_term_word
#audit_axioms GA09.Soundness.gram_energy
#audit_axioms GA09.Soundness.gram_energy_nonneg
#audit_axioms GA09.Soundness.inner_inverse_product
