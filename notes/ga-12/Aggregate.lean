import GA11.FlowBridge

/-! GA-12: compositional summation of the checked coefficient-flow ledger.
The proof is uniform in the literal original-relator assignment. -/
namespace GA12.Aggregate

open scoped BigOperators
open GA09.Gram GA09.Soundness GA10.Path GA10.Soundness
open GA08.Ledger GA11.Primitive GA11.FlowBridge
open GroupApproximation.LiteralNonMFPresentation

structure Batch where
  classes : List FlowClass
  paths : List (List (List Atom))

def batchOK (b : Batch) : Bool :=
  b.classes.all checkFlow && GA10.Path.checkBatch GA10.Table.relators b.classes b.paths

def allClasses (bs : List Batch) : List FlowClass := bs.flatMap Batch.classes

def bundleSummary (bs : List Batch) : Summary := merge (bs.map fun b => summarize b.classes)

def ledgerOK (bs : List Batch) : Bool := bs.all batchOK

private theorem zip_exists {A B : Type*} (f : A → B → Bool)
    (xs : List A) (ys : List B) (hlen : xs.length = ys.length)
    (hall : (List.zipWith f xs ys).all id = true)
    (a : A) (ha : a ∈ xs) : ∃ b ∈ ys, f a b = true := by
  induction xs generalizing ys with
  | nil => simp at ha
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hall
          rcases List.mem_cons.mp ha with rfl | hm
          · exact ⟨y, by simp, hall.1⟩
          · obtain ⟨b, hb, h⟩ := ih ys hlen hall.2 hm
            exact ⟨b, List.mem_cons_of_mem y hb, h⟩

theorem batch_class_certificate (b : Batch) (hb : batchOK b = true)
    (c : FlowClass) (hc : c ∈ b.classes) :
    checkFlow c = true ∧ ∃ ps, GA10.Path.checkClass GA10.Table.relators c ps = true := by
  unfold batchOK at hb
  simp only [Bool.and_eq_true] at hb
  have hflow := (List.all_eq_true.mp hb.1) c hc
  have hpath := hb.2
  unfold GA10.Path.checkBatch at hpath
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpath
  obtain ⟨ps, _, hp⟩ := zip_exists (GA10.Path.checkClass GA10.Table.relators)
    b.classes b.paths hpath.1 hpath.2 c hc
  exact ⟨hflow, ps, hp⟩

theorem ledger_class_certificate (bs : List Batch) (hb : ledgerOK bs = true)
    (c : FlowClass) (hc : c ∈ allClasses bs) :
    checkFlow c = true ∧ ∃ ps, GA10.Path.checkClass GA10.Table.relators c ps = true := by
  obtain ⟨b, hm, hcm⟩ := List.mem_flatMap.mp hc
  exact batch_class_certificate b ((List.all_eq_true.mp hb) b hm) c hcm

def totalCost (cs : List FlowClass) : Nat := (cs.map flowCost).sum
def totalAug (cs : List FlowClass) : Int := (cs.map FlowClass.net).sum
def totalCharge (cs : List FlowClass) (j : Nat) : Nat :=
  (cs.map fun c => charge c j).sum

private theorem map_sum_flatMap {A B M : Type*} [AddMonoid M]
    (xs : List A) (g : A → List B) (f : B → M) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem bundle_cost (bs : List Batch) :
    (bundleSummary bs).cost = totalCost (allClasses bs) := by
  unfold bundleSummary merge totalCost allClasses
  simpa only [List.map_map, Function.comp_def, summarize] using
    (map_sum_flatMap bs Batch.classes flowCost).symm

theorem bundle_aug (bs : List Batch) :
    (bundleSummary bs).net = totalAug (allClasses bs) := by
  unfold bundleSummary merge totalAug allClasses
  simpa only [List.map_map, Function.comp_def, summarize] using
    (map_sum_flatMap bs Batch.classes FlowClass.net).symm

private theorem summary_charge_at (cs : List FlowClass) (j : Nat) (hj : j < 9) :
    (summarize cs).charges[j]?.getD 0 = totalCharge cs j := by
  interval_cases j <;> rfl

theorem bundle_charge (bs : List Batch) (j : Nat) (hj : j < 9) :
    (bundleSummary bs).charges[j]?.getD 0 = totalCharge (allClasses bs) j := by
  have he : (bundleSummary bs).charges[j]?.getD 0 =
      ((bs.map fun b => summarize b.classes).map
        fun s => s.charges[j]?.getD 0).sum := by
    interval_cases j <;> rfl
  rw [he, List.map_map]
  simp only [Function.comp_def, summary_charge_at _ j hj, totalCharge, allClasses]
  exact (map_sum_flatMap bs Batch.classes (fun c => charge c j)).symm

theorem gate_cost (s : Summary) (h : gate s = true) :
    s.cost ≤ 500000000000000000 := by
  unfold gate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2.2.2.1

theorem gate_aug (s : Summary) (h : gate s = true) : s.net = 0 := by
  unfold gate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.2.2.1

theorem gate_charge (s : Summary) (h : gate s = true) (j : Nat) (hj : j < 9) :
    s.charges[j]?.getD 0 ≤ 280000000000 := by
  unfold gate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hl : s.charges.length = 9 := h.1.2.2.2.2.2
  have hi : j < s.charges.length := by omega
  have hm : s.charges[j] ∈ s.charges := List.getElem_mem hi
  have hh := of_decide_eq_true ((List.all_eq_true.mp h.2) _ hm)
  simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using hh

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def affineU (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) : Nat → E ≃ₗᵢ[ℝ] E :=
  affineAssign (originalAssign F)

def rawEval (U : Nat → E ≃ₗᵢ[ℝ] E) (c : FlowClass) (x : E) : E :=
  ∑ i ∈ Finset.range c.raw.length, (c.raw[i]?.getD 0 : ℝ) •
    eval U (c.words[i]?.getD []) x

def resEval (U : Nat → E ≃ₗᵢ[ℝ] E) (c : FlowClass) (x : E) : E :=
  (c.net : ℝ) • eval U (c.words[c.root]?.getD []) x

def rawSum (U : Nat → E ≃ₗᵢ[ℝ] E) (cs : List FlowClass) (x : E) : E :=
  (cs.map fun c => rawEval U c x).sum

def resSum (U : Nat → E ≃ₗᵢ[ℝ] E) (cs : List FlowClass) (x : E) : E :=
  (cs.map fun c => resEval U c x).sum

/-- Compose the local literal flow bounds over an arbitrary list. -/
theorem total_transport (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (cs : List FlowClass)
    (hc : ∀ c ∈ cs, checkFlow c = true ∧
      ∃ ps, GA10.Path.checkClass GA10.Table.relators c ps = true) (x : E) :
    ‖rawSum (affineU F) cs x - resSum (affineU F) cs x‖ ≤
      (totalCost cs : ℝ) * δ * ‖x‖ := by
  induction cs with
  | nil => simp [rawSum, resSum, totalCost]
  | cons c cs ih =>
      obtain ⟨hf, ps, hp⟩ := hc c (by simp)
      have h1 : ‖rawEval (affineU F) c x - resEval (affineU F) c x‖ ≤
          (flowCost c : ℝ) * δ * ‖x‖ :=
        literal_flow_bound F δ hδ hbase c ps hf hp x
      have h2 := ih (fun d hd => hc d (List.mem_cons_of_mem c hd))
      have he : rawSum (affineU F) (c :: cs) x - resSum (affineU F) (c :: cs) x =
          (rawEval (affineU F) c x - resEval (affineU F) c x) +
          (rawSum (affineU F) cs x - resSum (affineU F) cs x) := by
        simp only [rawSum, resSum, List.map_cons, List.sum_cons]
        abel
      rw [he]
      calc
        _ ≤ ‖rawEval (affineU F) c x - resEval (affineU F) c x‖ +
            ‖rawSum (affineU F) cs x - resSum (affineU F) cs x‖ := norm_add_le _ _
        _ ≤ (flowCost c : ℝ) * δ * ‖x‖ + (totalCost cs : ℝ) * δ * ‖x‖ :=
          add_le_add h1 h2
        _ = _ := by simp [totalCost, add_mul]

/-- The globally checked cost budget now controls evaluation of the entire
ledger, using only the original twenty defect bounds. -/
theorem literal_ledger_transport (F : BaseGenerator → E ≃ₗᵢ[ℝ] E)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (bs : List Batch) (hb : ledgerOK bs = true)
    (hg : gate (bundleSummary bs) = true) (x : E) :
    ‖rawSum (affineU F) (allClasses bs) x - resSum (affineU F) (allClasses bs) x‖ ≤
      (500000000000000000 : ℝ) * δ * ‖x‖ := by
  have h := total_transport F δ hδ hbase (allClasses bs) (ledger_class_certificate bs hb) x
  have hc := gate_cost (bundleSummary bs) hg
  rw [bundle_cost] at hc
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ) (norm_nonneg _))

end Hilbert
end GA12.Aggregate

#audit_axioms GA12.Aggregate.batch_class_certificate
#audit_axioms GA12.Aggregate.ledger_class_certificate
#audit_axioms GA12.Aggregate.bundle_cost
#audit_axioms GA12.Aggregate.bundle_aug
#audit_axioms GA12.Aggregate.bundle_charge
#audit_axioms GA12.Aggregate.gate_cost
#audit_axioms GA12.Aggregate.gate_aug
#audit_axioms GA12.Aggregate.gate_charge
#audit_axioms GA12.Aggregate.total_transport
#audit_axioms GA12.Aggregate.literal_ledger_transport
