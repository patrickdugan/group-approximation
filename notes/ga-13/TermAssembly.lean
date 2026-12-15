import GA12.Residual

/-! GA-13: link the checked integer term allocation to vector evaluation.
A term roster permutation is an explicit premise of the global theorem. -/
namespace GA13.TermAssembly

open scoped BigOperators
open GA09.Gram GA09.Soundness GA08.Ledger GA12.Aggregate

section Eval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def termVector (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) (k : Nat) : E :=
  ((term s g k).2 : ℝ) • eval U (term s g k).1 x

def evalIds (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) (ids : List Nat) : E :=
  (ids.map (termVector U s g x)).sum

theorem evalIds_append (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) (a b : List Nat) :
    evalIds U s g x (a ++ b) = evalIds U s g x a + evalIds U s g x b := by
  simp [evalIds, List.sum_append]

private theorem sum_integer_smul (coeff : List Int) (v : E) :
    (coeff.map fun a : Int => (a : ℝ) • v).sum = (coeff.sum : ℝ) • v := by
  induction coeff with
  | nil => simp
  | cons a cs ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_smul, ih]

/-- The checked coefficient equation gives the actual vector sum of its
allocated terms. No group equality or extra coefficient premise is used. -/
theorem checked_coefficient_eval (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) (w : Word) (r : Int) (ids : List Nat)
    (h : checkCoefficient s g w r ids = true) :
    evalIds U s g x ids = (r : ℝ) • eval U w x := by
  have hm : ids.map (termVector U s g x) =
      (ids.map fun k => (term s g k).2).map (fun a : Int => (a : ℝ) • eval U w x) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    change ((term s g k).2 : ℝ) • eval U (term s g k).1 x =
      ((term s g k).2 : ℝ) • eval U w x
    rw [(checked_term_word s g w r ids h k hk).2]
  unfold evalIds
  rw [hm, sum_integer_smul, checked_coefficient_sum s g w r ids h]

def rowsEval (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) (ws : List Word)
    (rs : List Int) : E :=
  ∑ i ∈ Finset.range rs.length, (rs[i]?.getD 0 : ℝ) • eval U (ws[i]?.getD []) x

theorem rowsEval_cons (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E)
    (w : Word) (ws : List Word) (r : Int) (rs : List Int) :
    rowsEval U x (w :: ws) (r :: rs) = (r : ℝ) • eval U w x + rowsEval U x ws rs := by
  simp only [rowsEval, List.length_cons, Finset.sum_range_succ',
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact add_comm _ _

private theorem checked_rows_eval (U : Nat → E ≃ₗᵢ[ℝ] E)
    (s : Array Word) (g : Array (Array Int)) (x : E)
    (ws : List Word) (rs : List Int) (ids : List (List Nat))
    (hw : ws.length = ids.length) (hr : rs.length = ids.length)
    (h : (List.zipWith (fun w z => checkCoefficient s g w z.1 z.2)
      ws (List.zip rs ids)).all id = true) :
    rowsEval U x ws rs = evalIds U s g x ids.flatten := by
  induction ws generalizing rs ids with
  | nil =>
      cases ids with
      | nil =>
          cases rs with
          | nil => simp [rowsEval, evalIds]
          | cons r rs => simp at hr
      | cons is ids => simp at hw
  | cons w ws ih =>
      cases ids with
      | nil => simp at hw
      | cons is ids =>
          cases rs with
          | nil => simp at hr
          | cons r rs =>
              simp only [List.length_cons, Nat.succ.injEq] at hw hr
              change (checkCoefficient s g w r is &&
                (List.zipWith (fun w z => checkCoefficient s g w z.1 z.2)
                  ws (List.zip rs ids)).all id) = true at h
              have hh : checkCoefficient s g w r is = true ∧
                  (List.zipWith (fun w z => checkCoefficient s g w z.1 z.2)
                    ws (List.zip rs ids)).all id = true := by
                simpa only [Bool.and_eq_true] using h
              rw [rowsEval_cons, ← checked_coefficient_eval U s g x w r is hh.1,
                ih rs ids hw hr hh.2]
              change _ = evalIds U s g x (is ++ ids.flatten)
              rw [evalIds_append]

theorem checked_class_eval (U : Nat → E ≃ₗᵢ[ℝ] E)
    (s : Array Word) (g : Array (Array Int)) (x : E)
    (c : FlowClass) (ids : List (List Nat))
    (h : GA09.Gram.checkClass s g c ids = true) :
    rawEval U c x = evalIds U s g x ids.flatten := by
  unfold GA09.Gram.checkClass at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact checked_rows_eval U s g x c.words c.raw ids h.1.1 h.1.2 h.2

/-- The checked raw batch equals the evaluation of precisely its allocated
term IDs, including repeated IDs if present. Roster coverage separately
excludes duplication and omission. -/
theorem checked_batch_eval (U : Nat → E ≃ₗᵢ[ℝ] E)
    (s : Array Word) (g : Array (Array Int)) (x : E)
    (cs : List FlowClass) (ids : List (List (List Nat)))
    (h : GA09.Gram.checkBatch s g cs ids = true) :
    rawSum U cs x = evalIds U s g x (batchRoster ids) := by
  induction cs generalizing ids with
  | nil =>
      cases ids with
      | nil => simp [rawSum, evalIds, batchRoster]
      | cons is ids => simp [GA09.Gram.checkBatch] at h
  | cons c cs ih =>
      cases ids with
      | nil => simp [GA09.Gram.checkBatch] at h
      | cons is ids =>
          unfold GA09.Gram.checkBatch at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
            Nat.succ.injEq, List.zipWith_cons_cons, List.all_cons, id_eq] at h
          have ht : GA09.Gram.checkBatch s g cs ids = true := by
            unfold GA09.Gram.checkBatch
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨h.1, h.2.2⟩
          have hh := checked_class_eval U s g x c is h.2.1
          have hr := ih ids ht
          have he : batchRoster (is :: ids) = is.flatten ++ batchRoster ids := by
            simp [batchRoster, List.flatten_append]
          rw [he, evalIds_append, ← hh, ← hr]
          rfl

theorem rawSum_append (U : Nat → E ≃ₗᵢ[ℝ] E) (x : E) (a b : List FlowClass) :
    rawSum U (a ++ b) x = rawSum U a x + rawSum U b x := by
  simp [rawSum, List.sum_append]

end Eval

section Roster

theorem radixPass_perm (xs : List Nat) (d : Nat) :
    (radixPass xs d).Perm xs := by
  unfold radixPass
  exact List.filter_append_perm _ _

private theorem radixFold_perm (ds xs : List Nat) :
    (ds.foldl radixPass xs).Perm xs := by
  induction ds generalizing xs with
  | nil => exact List.Perm.refl _
  | cons d ds ih =>
      exact (ih (radixPass xs d)).trans (radixPass_perm xs d)

theorem rosterSort_perm (xs : List Nat) : (rosterSort xs).Perm xs := by
  unfold rosterSort
  exact radixFold_perm _ _

theorem checked_bucket_perm (start count : Nat) (ids : List (List Nat))
    (h : rosterBucket start count ids = true) :
    ids.flatten.Perm ((List.range count).map (start + ·)) := by
  have he := of_decide_eq_true h
  change rosterSort ids.flatten = (List.range count).map (start + ·) at he
  exact (rosterSort_perm ids.flatten).symm.trans (List.Perm.of_eq he)

private theorem perm_sum_map {A M : Type*} [AddCommMonoid M]
    (f : A → M) {xs ys : List A} (h : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap a b l =>
      simp only [List.map_cons, List.sum_cons]
      ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem evalIds_perm (U : Nat → E ≃ₗᵢ[ℝ] E) (s : Array Word)
    (g : Array (Array Int)) (x : E) {a b : List Nat} (h : a.Perm b) :
    evalIds U s g x a = evalIds U s g x b :=
  perm_sum_map _ h

/-- All terms of a complete checked allocation can be evaluated in
canonical order, once its roster permutation is established. -/
theorem checked_batch_roster_eval (U : Nat → E ≃ₗᵢ[ℝ] E)
    (s : Array Word) (g : Array (Array Int)) (x : E)
    (cs : List FlowClass) (ids : List (List (List Nat)))
    (h : GA09.Gram.checkBatch s g cs ids = true)
    (hp : (batchRoster ids).Perm (List.range nTerms)) :
    rawSum U cs x = evalIds U s g x (List.range nTerms) :=
  (checked_batch_eval U s g x cs ids h).trans (evalIds_perm U s g x hp)

end Roster
end GA13.TermAssembly

#audit_axioms GA13.TermAssembly.checked_coefficient_eval
#audit_axioms GA13.TermAssembly.rowsEval_cons
#audit_axioms GA13.TermAssembly.checked_class_eval
#audit_axioms GA13.TermAssembly.checked_batch_eval
#audit_axioms GA13.TermAssembly.rawSum_append
#audit_axioms GA13.TermAssembly.radixPass_perm
#audit_axioms GA13.TermAssembly.rosterSort_perm
#audit_axioms GA13.TermAssembly.checked_bucket_perm
#audit_axioms GA13.TermAssembly.evalIds_perm
#audit_axioms GA13.TermAssembly.checked_batch_roster_eval
