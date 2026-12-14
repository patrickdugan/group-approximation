import GA11.Primitive
import GA08.Semantic

/-! Connect the literal primitive defect theorem to a checked coefficient
class. This removes the pairwise-distance premise from GA08's flow bound,
using the checked GA10 path for each actual arc. -/
namespace GA11.FlowBridge

open scoped BigOperators
open GA09.Gram GA09.Soundness GA10.Path GA10.Soundness GA08.Ledger
open GA11.Primitive
open GroupApproximation.LiteralNonMFPresentation

private theorem checked_zip_exists {A B : Type*} (f : A → B → Bool)
    (xs : List A) (ys : List B)
    (hlen : xs.length = ys.length)
    (hall : (List.zipWith f xs ys).all id = true)
    (a : A) (ha : a ∈ xs) :
    ∃ b ∈ ys, f a b = true := by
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

theorem class_checked_path (c : FlowClass) (ps : List (List Atom))
    (h : GA10.Path.checkClass GA10.Table.relators c ps = true)
    (a : Arc) (ha : a ∈ c.arcs) :
    ∃ path ∈ ps, checkPath GA10.Table.relators
      (c.words[a.src]?.getD []) (c.words[a.dst]?.getD []) a.cost path = true := by
  unfold GA10.Path.checkClass at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨path, hp, hc⟩ := checked_zip_exists (checkArc GA10.Table.relators c)
    c.arcs ps h.1 h.2 a ha
  unfold checkArc at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨path, hp, hc.2⟩

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The only representation-specific premises are the original twenty
base relator defect bounds. Both finite certificates are explicit. -/
theorem literal_flow_bound
    (F : BaseGenerator → E ≃ₗᵢ[ℝ] E) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbase : ∀ r ∈ baseRelatorList, PointBound (FreeGroup.lift F r) δ)
    (c : FlowClass) (ps : List (List Atom))
    (hc : checkFlow c = true)
    (hp : GA10.Path.checkClass GA10.Table.relators c ps = true) (x : E) :
    let v := fun i : Nat => eval (affineAssign (originalAssign F))
      (c.words[i]?.getD []) x
    ‖(∑ i ∈ Finset.range c.raw.length, (c.raw[i]?.getD 0 : ℝ) • v i) -
      (c.net : ℝ) • v c.root‖ ≤ (flowCost c : ℝ) * δ * ‖x‖ := by
  let v := fun i : Nat => eval (affineAssign (originalAssign F))
    (c.words[i]?.getD []) x
  change ‖(∑ i ∈ Finset.range c.raw.length, (c.raw[i]?.getD 0 : ℝ) • v i) -
    (c.net : ℝ) • v c.root‖ ≤ (flowCost c : ℝ) * δ * ‖x‖
  have hd : ∀ a ∈ c.arcs, ‖v a.src - v a.dst‖ ≤ (a.cost : ℝ) * (δ * ‖x‖) := by
    intro a ha
    obtain ⟨path, _, hpath⟩ := class_checked_path c ps hp a ha
    have h := literal_path_bound F δ hδ hbase
      (c.words[a.src]?.getD []) (c.words[a.dst]?.getD []) a.cost path hpath x
    simpa only [v, mul_assoc] using h
  have h := checked_flow_bound c hc v (δ * ‖x‖) hd
  simpa only [mul_assoc] using h

end
end GA11.FlowBridge

#audit_axioms GA11.FlowBridge.class_checked_path
#audit_axioms GA11.FlowBridge.literal_flow_bound
