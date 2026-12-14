import Mathlib
import GA08.LedgerKernel

/-! Soundness of the finite ledger at the transport/evaluation interface.
Every distance bound remains a premise, to be discharged by the word path
replay. No assumption about an exact group representation is needed. -/
namespace GA08.Ledger

open scoped BigOperators

theorem checked_balance (c : FlowClass) (hc : checkFlow c = true)
    (i : Nat) (hi : i < c.raw.length) :
    massAt c i = c.raw[i]?.getD 0 - (if i = c.root then c.net else 0) := by
  have hlast : (List.range c.raw.length).all (fun j =>
      decide (massAt c j = c.raw[j]?.getD 0 -
        (if j = c.root then c.net else 0))) = true := by
    unfold checkFlow at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    tauto
  exact of_decide_eq_true ((List.all_eq_true.mp hlast) i (List.mem_range.mpr hi))

theorem checked_root (c : FlowClass) (hc : checkFlow c = true) :
    c.root < c.raw.length := by
  unfold checkFlow at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  tauto

theorem checked_arc_range (c : FlowClass) (hc : checkFlow c = true)
    (a : Arc) (ha : a ∈ c.arcs) :
    a.src < c.raw.length ∧ a.dst < c.raw.length := by
  have hall : c.arcs.all (fun a => decide
      (a.src < c.raw.length ∧ a.dst < c.raw.length ∧ a.src ≠ a.dst ∧ 0 < a.mass)) = true := by
    unfold checkFlow at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    tauto
  exact ⟨(of_decide_eq_true ((List.all_eq_true.mp hall) a ha)).1,
    (of_decide_eq_true ((List.all_eq_true.mp hall) a ha)).2.1⟩

section Vector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def arcMass (a : Arc) (i : Nat) : Int :=
  (if a.src = i then (a.mass : Int) else 0) -
  (if a.dst = i then (a.mass : Int) else 0)

private theorem one_arc (a : Arc) (n : Nat) (v : Nat → E)
    (hs : a.src < n) (hd : a.dst < n) :
    (∑ i ∈ Finset.range n, (arcMass a i : ℝ) • v i) =
      (a.mass : ℝ) • (v a.src - v a.dst) := by
  have hsrc : (∑ i ∈ Finset.range n,
      (if a.src = i then (a.mass : ℝ) else 0) • v i) =
      (a.mass : ℝ) • v a.src := by
    simp [Finset.mem_range, hs, eq_comm]
  have hdst : (∑ i ∈ Finset.range n,
      (if a.dst = i then (a.mass : ℝ) else 0) • v i) =
      (a.mass : ℝ) • v a.dst := by
    simp [Finset.mem_range, hd, eq_comm]
  simp only [arcMass, Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero,
    sub_smul, Finset.sum_sub_distrib, hsrc, hdst, smul_sub]

private theorem list_arc_identity (as : List Arc) (n : Nat) (v : Nat → E)
    (hr : ∀ a ∈ as, a.src < n ∧ a.dst < n) :
    (∑ i ∈ Finset.range n, ((as.map fun a => arcMass a i).sum : ℝ) • v i) =
      (as.map fun a => (a.mass : ℝ) • (v a.src - v a.dst)).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
      have h := hr a (by simp)
      have hrest : ∀ b ∈ as, b.src < n ∧ b.dst < n :=
        fun b hb => hr b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_smul,
        Finset.sum_add_distrib, one_arc a n v h.1 h.2, ih hrest]

/-- The checked row balances establish a vector identity with the original
integer coefficients and the residual root, without any appeal to the
optimizer's dual potentials. -/
theorem checked_flow_identity (c : FlowClass) (hc : checkFlow c = true)
    (v : Nat → E) :
    (∑ i ∈ Finset.range c.raw.length, (c.raw[i]?.getD 0 : ℝ) • v i) -
      (c.net : ℝ) • v c.root =
      (c.arcs.map fun a => (a.mass : ℝ) • (v a.src - v a.dst)).sum := by
  have h := list_arc_identity c.arcs c.raw.length v (checked_arc_range c hc)
  have hroot : (∑ i ∈ Finset.range c.raw.length,
      (if i = c.root then (c.net : ℝ) else 0) • v i) =
      (c.net : ℝ) • v c.root := by
    simp [Finset.mem_range, checked_root c hc]
  calc
    _ = ∑ i ∈ Finset.range c.raw.length,
          ((c.raw[i]?.getD 0 : ℝ) • v i -
            (if i = c.root then (c.net : ℝ) else 0) • v i) := by
          rw [Finset.sum_sub_distrib, hroot]
    _ = ∑ i ∈ Finset.range c.raw.length, (massAt c i : ℝ) • v i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [checked_balance c hc i (Finset.mem_range.mp hi), Int.cast_sub, sub_smul,
            Int.cast_ite, Int.cast_zero]
    _ = _ := h

private theorem list_transport_bound (as : List Arc) (v : Nat → E) (ε : ℝ)
    (hd : ∀ a ∈ as, ‖v a.src - v a.dst‖ ≤ (a.cost : ℝ) * ε) :
    ‖(as.map fun a => (a.mass : ℝ) • (v a.src - v a.dst)).sum‖ ≤
      (((as.map fun a => a.mass * a.cost).sum : Nat) : ℝ) * ε := by
  induction as with
  | nil => simp
  | cons a as ih =>
      have ha : ‖(a.mass : ℝ) • (v a.src - v a.dst)‖ ≤
          (a.mass : ℝ) * ((a.cost : ℝ) * ε) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hd a (by simp)) (by positivity)
      have hrest : ∀ b ∈ as, ‖v b.src - v b.dst‖ ≤ (b.cost : ℝ) * ε :=
        fun b hb => hd b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_mul]
      calc
        _ ≤ ‖(a.mass : ℝ) • (v a.src - v a.dst)‖ +
            ‖(as.map fun b => (b.mass : ℝ) • (v b.src - v b.dst)).sum‖ :=
              norm_add_le _ _
        _ ≤ _ := by
          simpa only [mul_assoc] using add_le_add ha (ih hrest)

/-- Soundness theorem for a checked finite coefficient class. The
right-hand side is the exact arithmetic budget checked by flowCost. -/
theorem checked_flow_bound (c : FlowClass) (hc : checkFlow c = true)
    (v : Nat → E) (ε : ℝ)
    (hd : ∀ a ∈ c.arcs, ‖v a.src - v a.dst‖ ≤ (a.cost : ℝ) * ε) :
    ‖(∑ i ∈ Finset.range c.raw.length, (c.raw[i]?.getD 0 : ℝ) • v i) -
      (c.net : ℝ) • v c.root‖ ≤ (flowCost c : ℝ) * ε := by
  rw [checked_flow_identity c hc v]
  exact list_transport_bound c.arcs v ε hd

end Vector
end GA08.Ledger

#audit_axioms GA08.Ledger.checked_balance
#audit_axioms GA08.Ledger.checked_root
#audit_axioms GA08.Ledger.checked_arc_range
#audit_axioms GA08.Ledger.checked_flow_identity
#audit_axioms GA08.Ledger.checked_flow_bound
