import Mathlib
import GA11.Data
import GA10.PathSoundness
import GroupApproximation.Sofic.LiteralNonMFPresentation

/-! GA-11. Connect the complete GA-10 primitive table to the actual
twenty base relators, without requiring their evaluations to vanish. -/
namespace GA11.Primitive

open scoped BigOperators
open GA09.Gram GA09.Soundness GA10.Path GA10.Soundness
open GA11.Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def imageAt (a : Nat) : Word := images[a % 18]?.getD []
def substitute (w : Word) : Word := w.flatMap imageAt
def proofAt (i : Nat) : List Atom := proofs[i]?.getD []

def checkPrimitive (i : Nat) : Bool :=
  checkPath original (substitute (lookup GA10.Table.relators i).word)
    [] (lookup GA10.Table.relators i).cost (proofAt i)

theorem originalSize : original.size = 20 := by decide +kernel
theorem proofSize : proofs.size = 88 := by decide +kernel
theorem imageSize : images.size = 18 := by decide +kernel

def checkOriginalCosts : Bool := original.toList.all (fun r => decide (r.cost = 1))
theorem originalCostsOK : checkOriginalCosts = true := by decide +kernel

theorem originalLookupCost (i : Nat) (hi : i < original.size) :
    (lookup original i).cost = 1 := by
  have h := List.all_eq_true.mp originalCostsOK
  have hm : lookup original i ∈ original.toList := by
    unfold lookup
    rw [Array.getElem?_eq_getElem hi]
    exact Array.getElem_mem_toList hi
  exact of_decide_eq_true (h _ hm)

theorem imageAt_inv_small (a : Nat) (ha : a < 18) :
    imageAt (invLetter a) = invWord (imageAt a) := by
  interval_cases a <;> decide +kernel

theorem imageAt_inv (a : Nat) :
    imageAt (invLetter a) = invWord (imageAt a) := by
  have hi : invLetter a = invLetter (a % 18) := by unfold invLetter; omega
  have hx : imageAt a = imageAt (a % 18) := by simp [imageAt, Nat.mod_mod]
  rw [hi, hx]
  exact imageAt_inv_small (a % 18) (Nat.mod_lt _ (by decide))

theorem checked0 : checkPrimitive 0 = true := by decide +kernel
theorem checked1 : checkPrimitive 1 = true := by decide +kernel
theorem checked2 : checkPrimitive 2 = true := by decide +kernel
theorem checked3 : checkPrimitive 3 = true := by decide +kernel
theorem checked4 : checkPrimitive 4 = true := by decide +kernel
theorem checked5 : checkPrimitive 5 = true := by decide +kernel
theorem checked6 : checkPrimitive 6 = true := by decide +kernel
theorem checked7 : checkPrimitive 7 = true := by decide +kernel
theorem checked8 : checkPrimitive 8 = true := by decide +kernel
theorem checked9 : checkPrimitive 9 = true := by decide +kernel
theorem checked10 : checkPrimitive 10 = true := by decide +kernel
theorem checked11 : checkPrimitive 11 = true := by decide +kernel
theorem checked12 : checkPrimitive 12 = true := by decide +kernel
theorem checked13 : checkPrimitive 13 = true := by decide +kernel
theorem checked14 : checkPrimitive 14 = true := by decide +kernel
theorem checked15 : checkPrimitive 15 = true := by decide +kernel
theorem checked16 : checkPrimitive 16 = true := by decide +kernel
theorem checked17 : checkPrimitive 17 = true := by decide +kernel
theorem checked18 : checkPrimitive 18 = true := by decide +kernel
theorem checked19 : checkPrimitive 19 = true := by decide +kernel
theorem checked20 : checkPrimitive 20 = true := by decide +kernel
theorem checked21 : checkPrimitive 21 = true := by decide +kernel
theorem checked22 : checkPrimitive 22 = true := by decide +kernel
theorem checked23 : checkPrimitive 23 = true := by decide +kernel
theorem checked24 : checkPrimitive 24 = true := by decide +kernel
theorem checked25 : checkPrimitive 25 = true := by decide +kernel
theorem checked26 : checkPrimitive 26 = true := by decide +kernel
theorem checked27 : checkPrimitive 27 = true := by decide +kernel
theorem checked28 : checkPrimitive 28 = true := by decide +kernel
theorem checked29 : checkPrimitive 29 = true := by decide +kernel
theorem checked30 : checkPrimitive 30 = true := by decide +kernel
theorem checked31 : checkPrimitive 31 = true := by decide +kernel
theorem checked32 : checkPrimitive 32 = true := by decide +kernel
theorem checked33 : checkPrimitive 33 = true := by decide +kernel
theorem checked34 : checkPrimitive 34 = true := by decide +kernel
theorem checked35 : checkPrimitive 35 = true := by decide +kernel
theorem checked36 : checkPrimitive 36 = true := by decide +kernel
theorem checked37 : checkPrimitive 37 = true := by decide +kernel
theorem checked38 : checkPrimitive 38 = true := by decide +kernel
theorem checked39 : checkPrimitive 39 = true := by decide +kernel
theorem checked40 : checkPrimitive 40 = true := by decide +kernel
theorem checked41 : checkPrimitive 41 = true := by decide +kernel
theorem checked42 : checkPrimitive 42 = true := by decide +kernel
theorem checked43 : checkPrimitive 43 = true := by decide +kernel
theorem checked44 : checkPrimitive 44 = true := by decide +kernel
theorem checked45 : checkPrimitive 45 = true := by decide +kernel
theorem checked46 : checkPrimitive 46 = true := by decide +kernel
theorem checked47 : checkPrimitive 47 = true := by decide +kernel
theorem checked48 : checkPrimitive 48 = true := by decide +kernel
theorem checked49 : checkPrimitive 49 = true := by decide +kernel
theorem checked50 : checkPrimitive 50 = true := by decide +kernel
theorem checked51 : checkPrimitive 51 = true := by decide +kernel
theorem checked52 : checkPrimitive 52 = true := by decide +kernel
theorem checked53 : checkPrimitive 53 = true := by decide +kernel
theorem checked54 : checkPrimitive 54 = true := by decide +kernel
theorem checked55 : checkPrimitive 55 = true := by decide +kernel
theorem checked56 : checkPrimitive 56 = true := by decide +kernel
theorem checked57 : checkPrimitive 57 = true := by decide +kernel
theorem checked58 : checkPrimitive 58 = true := by decide +kernel
theorem checked59 : checkPrimitive 59 = true := by decide +kernel
theorem checked60 : checkPrimitive 60 = true := by decide +kernel
theorem checked61 : checkPrimitive 61 = true := by decide +kernel
theorem checked62 : checkPrimitive 62 = true := by decide +kernel
theorem checked63 : checkPrimitive 63 = true := by decide +kernel
theorem checked64 : checkPrimitive 64 = true := by decide +kernel
theorem checked65 : checkPrimitive 65 = true := by decide +kernel
theorem checked66 : checkPrimitive 66 = true := by decide +kernel
theorem checked67 : checkPrimitive 67 = true := by decide +kernel
theorem checked68 : checkPrimitive 68 = true := by decide +kernel
theorem checked69 : checkPrimitive 69 = true := by decide +kernel
theorem checked70 : checkPrimitive 70 = true := by decide +kernel
theorem checked71 : checkPrimitive 71 = true := by decide +kernel
theorem checked72 : checkPrimitive 72 = true := by decide +kernel
theorem checked73 : checkPrimitive 73 = true := by decide +kernel
theorem checked74 : checkPrimitive 74 = true := by decide +kernel
theorem checked75 : checkPrimitive 75 = true := by decide +kernel
theorem checked76 : checkPrimitive 76 = true := by decide +kernel
theorem checked77 : checkPrimitive 77 = true := by decide +kernel
theorem checked78 : checkPrimitive 78 = true := by decide +kernel
theorem checked79 : checkPrimitive 79 = true := by decide +kernel
theorem checked80 : checkPrimitive 80 = true := by decide +kernel
theorem checked81 : checkPrimitive 81 = true := by decide +kernel
theorem checked82 : checkPrimitive 82 = true := by decide +kernel
theorem checked83 : checkPrimitive 83 = true := by decide +kernel
theorem checked84 : checkPrimitive 84 = true := by decide +kernel
theorem checked85 : checkPrimitive 85 = true := by decide +kernel
theorem checked86 : checkPrimitive 86 = true := by decide +kernel
theorem checked87 : checkPrimitive 87 = true := by decide +kernel

theorem primitivesChecked : (List.range 88).all checkPrimitive = true := by
  rw [show List.range 88 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] from by decide +kernel]
  simp [checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked52, checked53, checked54, checked55, checked56, checked57, checked58, checked59, checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, checked73, checked74, checked75, checked76, checked77, checked78, checked79, checked80, checked81, checked82, checked83, checked84, checked85, checked86, checked87]

theorem checkedAt (i : Nat) (hi : i < GA10.Table.relators.size) :
    checkPrimitive i = true := by
  have h : i < 88 := by simpa only [GA10.Table.tableSize] using hi
  exact (List.all_eq_true.mp primitivesChecked) i (List.mem_range.mpr h)

section Substitution
variable {G : Type*} [Group G]

def affineAssign (U : Nat → G) (a : Nat) : G := eval U (imageAt a)

theorem affineAssign_inverse (U : Nat → G)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹) (a : Nat) :
    affineAssign U (invLetter a) = (affineAssign U a)⁻¹ := by
  change eval U (imageAt (invLetter a)) = (eval U (imageAt a))⁻¹
  rw [imageAt_inv, eval_inverse_word U hInv]

theorem eval_substitute (U : Nat → G) (w : Word) :
    eval U (substitute w) = eval (affineAssign U) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change eval U (imageAt a ++ substitute w) =
        affineAssign U a * eval (affineAssign U) w
      rw [eval_append, ih]
      rfl

end Substitution

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All 88 GA-10 primitive bounds follow from the original unit-cost
relators. The input is an assignment, not a homomorphism out of the
presented affine group. -/
theorem primitive_bound (U : Nat → E ≃ₗᵢ[ℝ] E)
    (hInv : ∀ a, U (invLetter a) = (U a)⁻¹)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hRel : ∀ i, i < original.size →
      PointBound (eval U (lookup original i).word) ((lookup original i).cost * δ))
    (i : Nat) (hi : i < GA10.Table.relators.size) :
    PointBound (eval (affineAssign U) (lookup GA10.Table.relators i).word)
      ((lookup GA10.Table.relators i).cost * δ) := by
  have hc := checkedAt i hi
  unfold checkPrimitive at hc
  intro x
  have h := checked_path_bound U hInv original δ hδ hRel
    (substitute (lookup GA10.Table.relators i).word) []
    (lookup GA10.Table.relators i).cost (proofAt i) hc x
  rw [eval_substitute] at h
  simpa using h

end Hilbert

section Literal

open GroupApproximation.LiteralNonMFPresentation

/-- In the published base alphabet, the order is v1,v2,v3,x,y,z.
Our six original positive indices use x,y,z,v1,v2,v3 instead. -/
def originalLetter (a : Nat) : FreeGroup BaseGenerator :=
  let i : BaseGenerator := ⟨(a % 9 + 3) % 6, Nat.mod_lt _ (by decide)⟩
  if a % 18 < 9 then FreeGroup.of i else (FreeGroup.of i)⁻¹

theorem originalLetter_mod (a : Nat) :
    originalLetter (a % 18) = originalLetter a := by
  have h9 : a % 18 % 9 = a % 9 := by omega
  simp [originalLetter, h9, Nat.mod_mod]

theorem originalLetter_inverse_small (a : Nat) (ha : a < 18) :
    originalLetter (invLetter a) = (originalLetter a)⁻¹ := by
  interval_cases a <;> decide +kernel

theorem originalLetter_inverse (a : Nat) :
    originalLetter (invLetter a) = (originalLetter a)⁻¹ := by
  have hi : invLetter a = invLetter (a % 18) := by unfold invLetter; omega
  rw [hi, ← originalLetter_mod a]
  exact originalLetter_inverse_small (a % 18) (Nat.mod_lt _ (by decide))

/-- Kernel binding to the original source's literal free-group table,
including its actual relator ordering. -/
theorem literal_table :
    original.toList.map (fun r => eval originalLetter r.word) =
      baseRelatorList := by decide +kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def originalAssign (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (a : Nat) : E ≃ₗᵢ[ℝ] E :=
  FreeGroup.lift F (originalLetter a)

theorem originalAssign_inverse (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (a : Nat) :
    originalAssign F (invLetter a) = (originalAssign F a)⁻¹ := by
  simp only [originalAssign, originalLetter_inverse, map_inv]

theorem eval_lift (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (w : Word) :
    eval (originalAssign F) w = FreeGroup.lift F (eval originalLetter w) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [eval_cons, ih, originalAssign, map_mul]

theorem originalRelatorBound (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (δ : ℝ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (i : Nat) (hi : i < original.size) :
    PointBound (eval (originalAssign F) (lookup original i).word)
      ((lookup original i).cost * δ) := by
  have hm : lookup original i ∈ original.toList := by
    unfold lookup
    rw [Array.getElem?_eq_getElem hi]
    exact Array.getElem_mem_toList hi
  have hmem := List.mem_map_of_mem (f := fun r : Relator => eval originalLetter r.word) hm
  rw [literal_table] at hmem
  rw [eval_lift, originalLookupCost i hi]
  simpa using hbase _ hmem

/-- The concrete literal base presentation supplies every primitive
defect hypothesis used by GA-10. -/
theorem literal_primitive_bounds (F : BaseGenerator → E ≃ₗᵢ[ℝ] E)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ) :
    ∀ i, i < GA10.Table.relators.size →
      PointBound (eval (affineAssign (originalAssign F)) (lookup GA10.Table.relators i).word)
        ((lookup GA10.Table.relators i).cost * δ) :=
  primitive_bound (originalAssign F) (originalAssign_inverse F) δ hδ
    (originalRelatorBound F δ hbase)

/-- Every checked path in the GA-10 table is now bounded from the literal
twenty base relators alone. -/
theorem literal_path_bound (F : BaseGenerator → E ≃ₗᵢ[ℝ] E)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (u v : Word) (budget : Nat) (as : List Atom)
    (hc : checkPath GA10.Table.relators u v budget as = true) (x : E) :
    ‖eval (affineAssign (originalAssign F)) u x -
      eval (affineAssign (originalAssign F)) v x‖ ≤
        (budget : ℝ) * δ * ‖x‖ :=
  checked_path_bound (affineAssign (originalAssign F))
    (affineAssign_inverse _ (originalAssign_inverse F)) GA10.Table.relators
    δ hδ (literal_primitive_bounds F δ hδ hbase) u v budget as hc x

end Literal
end GA11.Primitive

#audit_closed_axioms GA11.Primitive.originalSize
#audit_closed_axioms GA11.Primitive.proofSize
#audit_closed_axioms GA11.Primitive.imageSize
#audit_closed_axioms GA11.Primitive.originalCostsOK
#audit_axioms GA11.Primitive.originalLookupCost
#audit_axioms GA11.Primitive.imageAt_inv
#audit_closed_axioms GA11.Primitive.primitivesChecked
#audit_axioms GA11.Primitive.checkedAt
#audit_axioms GA11.Primitive.affineAssign_inverse
#audit_axioms GA11.Primitive.eval_substitute
#audit_axioms GA11.Primitive.primitive_bound
#audit_axioms GA11.Primitive.originalLetter_inverse
#audit_closed_axioms GA11.Primitive.literal_table
#audit_axioms GA11.Primitive.originalAssign_inverse
#audit_axioms GA11.Primitive.eval_lift
#audit_axioms GA11.Primitive.originalRelatorBound
#audit_axioms GA11.Primitive.literal_primitive_bounds
#audit_axioms GA11.Primitive.literal_path_bound
