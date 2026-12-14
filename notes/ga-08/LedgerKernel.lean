import Lean
import GroupApproximation.Meta.AxiomGuard

/-! Integer certificate of the source-bound GA-06 transport.
Pair distances come from the external path replay. -/
namespace GA08.Ledger

structure Arc where
  src : Nat
  dst : Nat
  mass : Nat
  cost : Nat
deriving DecidableEq

structure FlowClass where
  words : List (List Nat)
  raw : List Int
  root : Nat
  net : Int
  arcs : List Arc
deriving DecidableEq

def massAt (c : FlowClass) (i : Nat) : Int :=
  (c.arcs.map fun a =>
    (if a.src = i then (a.mass : Int) else 0) -
    (if a.dst = i then (a.mass : Int) else 0)).sum

def checkFlow (c : FlowClass) : Bool :=
  decide (c.words.length = c.raw.length) &&
  decide (c.root < c.raw.length) &&
  decide (c.raw.sum = c.net) &&
  c.words.all (fun w => w.all (fun s => decide (s < 18))) &&
  c.arcs.all (fun a => decide
    (a.src < c.raw.length ∧ a.dst < c.raw.length ∧ a.src ≠ a.dst ∧ 0 < a.mass)) &&
  (List.range c.raw.length).all (fun i =>
    decide (massAt c i = (c.raw[i]?.getD 0) - (if i = c.root then c.net else 0)))

def flowCost (c : FlowClass) : Nat :=
  (c.arcs.map fun a => a.mass * a.cost).sum

def charge (c : FlowClass) (j : Nat) : Nat :=
  let w := c.words[c.root]?.getD []
  c.net.toNat * w.length * (w.filter fun s => s % 9 == j).length

structure Summary where
  classes : Nat
  rawCount : Nat
  arcs : Nat
  net : Int
  cost : Nat
  charges : List Nat
deriving DecidableEq

def summarize (cs : List FlowClass) : Summary :=
  ⟨cs.length, (cs.map fun c => c.raw.length).sum,
    (cs.map fun c => c.arcs.length).sum, (cs.map FlowClass.net).sum,
    (cs.map flowCost).sum,
    (List.range 9).map (fun j => (cs.map fun c => charge c j).sum)⟩

def merge (ss : List Summary) : Summary :=
  ⟨(ss.map Summary.classes).sum, (ss.map Summary.rawCount).sum,
    (ss.map Summary.arcs).sum, (ss.map Summary.net).sum,
    (ss.map Summary.cost).sum,
    (List.range 9).map (fun j => (ss.map fun s => s.charges[j]?.getD 0).sum)⟩

def gate (s : Summary) : Bool :=
  decide (s.classes = 21591 ∧ s.rawCount = 51457 ∧ s.arcs = 29905 ∧ s.net = 0 ∧
    s.cost ≤ 100000 * 5000000000000 ∧ s.charges.length = 9) &&
  s.charges.all (fun n => decide (n ≤ 280000000000))

def factorRowOK (row : List Int) : Bool :=
  decide (row.length = 241 ∧ row.sum = 0) &&
  row.all (fun x => decide (x.natAbs ≤ 2302848))

def toy : FlowClass := ⟨[[], [0]], [2, -2], 0, 0, [⟨0, 1, 2, 7⟩]⟩
theorem toy_checked : checkFlow toy = true := by decide +kernel
theorem toy_bad_mass : checkFlow { toy with arcs := [⟨0, 1, 1, 7⟩] } = false := by decide +kernel
theorem toy_bad_root : checkFlow { toy with root := 2 } = false := by decide +kernel
theorem toy_bad_sign : checkFlow { toy with raw := [-2, 2] } = false := by decide +kernel
theorem toy_bad_letter : checkFlow { toy with words := [[], [18]] } = false := by decide +kernel
theorem toy_factor_reject : factorRowOK [1, -1] = false := by decide +kernel

end GA08.Ledger
#audit_closed_axioms GA08.Ledger.toy_checked
#audit_closed_axioms GA08.Ledger.toy_bad_mass
#audit_closed_axioms GA08.Ledger.toy_bad_root
#audit_closed_axioms GA08.Ledger.toy_bad_sign
#audit_closed_axioms GA08.Ledger.toy_bad_letter
#audit_closed_axioms GA08.Ledger.toy_factor_reject
