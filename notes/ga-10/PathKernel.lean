import Lean
import GA08.LedgerKernel
import GA09.GramKernel

/-! GA-10: explicit conjugated-relator products for transport arcs.
The checker does not use a matrix model or a group word-problem oracle.
The input relator table carries externally established defect costs. -/
namespace GA10.Path

open GA09.Gram GA08.Ledger

structure Relator where
  word : Word
  cost : Nat
deriving DecidableEq

structure Atom where
  rel : Nat
  negative : Bool
  conjugator : Word
deriving DecidableEq

def lookup (rs : Array Relator) (i : Nat) : Relator :=
  rs[i]?.getD ⟨[], 0⟩

def atomWord (rs : Array Relator) (a : Atom) : Word :=
  let r := (lookup rs a.rel).word
  a.conjugator ++ (if a.negative then invWord r else r) ++ invWord a.conjugator

def atomOK (rs : Array Relator) (a : Atom) : Bool :=
  decide (a.rel < rs.size) &&
    a.conjugator.all (fun i => decide (i < 18))

def pathWord (rs : Array Relator) (as : List Atom) : Word :=
  (as.map (atomWord rs)).flatten

def pathCost (rs : Array Relator) (as : List Atom) : Nat :=
  (as.map fun a => (lookup rs a.rel).cost).sum

def checkPath (rs : Array Relator) (u v : Word) (budget : Nat)
    (as : List Atom) : Bool :=
  as.all (atomOK rs) &&
    decide (pathCost rs as ≤ budget) &&
    decide (reduceWord (pathWord rs as) = reduceWord (u ++ invWord v))

def checkArc (rs : Array Relator) (c : FlowClass) (a : Arc)
    (as : List Atom) : Bool :=
  decide (a.src < c.words.length ∧ a.dst < c.words.length) &&
  checkPath rs (c.words[a.src]?.getD []) (c.words[a.dst]?.getD []) a.cost as

def checkClass (rs : Array Relator) (c : FlowClass)
    (ps : List (List Atom)) : Bool :=
  decide (c.arcs.length = ps.length) &&
    (List.zipWith (checkArc rs c) c.arcs ps).all id

def checkBatch (rs : Array Relator) (cs : List FlowClass)
    (ps : List (List (List Atom))) : Bool :=
  decide (cs.length = ps.length) &&
    (List.zipWith (checkClass rs) cs ps).all id

def relatorOK (r : Relator) : Bool :=
  decide (0 < r.cost) && r.word.all (fun i => decide (i < 18))

def testTable : Array Relator := #[⟨[0,1,9,10], 7⟩]
def testAtom : Atom := ⟨0, false, []⟩
def testConj : Atom := ⟨0, false, [2]⟩
def testInverse : Atom := ⟨0, true, []⟩

theorem direct_ok : checkPath testTable [0,1] [1,0] 7 [testAtom] = true := by decide +kernel
theorem reverse_ok : checkPath testTable [1,0] [0,1] 7 [testInverse] = true := by decide +kernel
theorem contextual_ok :
    checkPath testTable [2,0,1,3] [2,1,0,3] 7 [testConj] = true := by decide +kernel
theorem compose_ok :
    checkPath testTable [0,1] [0,1] 14 [testAtom,testInverse] = true := by decide +kernel
theorem bad_cost : checkPath testTable [0,1] [1,0] 6 [testAtom] = false := by decide +kernel
theorem bad_orientation :
    checkPath testTable [0,1] [1,0] 7 [testInverse] = false := by decide +kernel
theorem bad_conjugator :
    checkPath testTable [2,0,1,3] [2,1,0,3] 7 [testAtom] = false := by decide +kernel
theorem bad_index :
    checkPath testTable [] [] 0 [⟨1,false,[]⟩] = false := by decide +kernel
theorem bad_letter :
    checkPath testTable [] [] 7 [⟨0,false,[18]⟩] = false := by decide +kernel

end GA10.Path
#audit_closed_axioms GA10.Path.direct_ok
#audit_closed_axioms GA10.Path.reverse_ok
#audit_closed_axioms GA10.Path.contextual_ok
#audit_closed_axioms GA10.Path.compose_ok
#audit_closed_axioms GA10.Path.bad_cost
#audit_closed_axioms GA10.Path.bad_orientation
#audit_closed_axioms GA10.Path.bad_conjugator
#audit_closed_axioms GA10.Path.bad_index
#audit_closed_axioms GA10.Path.bad_letter
