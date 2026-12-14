import Lean
import GA08.LedgerKernel

/-! Exact scalar Gram expansion over the literal signed-word alphabet.
All table values are integers with common denominator 5 * 10^12.
This checker is independent of any matrix realization of the affine group. -/
namespace GA09.Gram

open GA08.Ledger
abbrev Word := List Nat

def invLetter (a : Nat) : Nat := (a + 9) % 18

def invWord (w : Word) : Word := w.reverse.map invLetter

def pushLetter (s : Word) (a : Nat) : Word :=
  match s with
  | [] => [a]
  | b :: bs => if invLetter b == a then bs else a :: s

def reduceWord (w : Word) : Word := (w.foldl pushLetter []).reverse

def dot (a b : List Int) : Int := (List.zipWith (· * ·) a b).sum

def transposeN : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | n+1, rs => (rs.map fun r => r.headD 0) :: transposeN n (rs.map List.tail)

def gramRow (columns : List (List Int)) (i : Nat) : List Int :=
  (columns.drop i).map (dot (columns[i]?.getD []))

def gramEntry (g : Array (Array Int)) (i j : Nat) : Int :=
  if i ≤ j then ((g[i]?.getD #[])[j-i]?.getD 0)
  else ((g[j]?.getD #[])[i-j]?.getD 0)

def nPairs : Nat := 241 * 241
def nTerms : Nat := nPairs + 1 + 18 + 18 * 18
def denominator : Int := 5000000000000
def scaleSq : Int := 1000000000000

/-- The ordered Gram products are terms 0..58080. The remaining terms
are the constant, linear, and ordered quadratic terms of
DEN * (A^2 - (1/5) A). -/
def term (support : Array Word) (g : Array (Array Int)) (k : Nat) : Word × Int :=
  if k < nPairs then
    let i := k / 241
    let j := k % 241
    (reduceWord (invWord (support[i]?.getD []) ++ support[j]?.getD []),
      -5 * gramEntry g i j)
  else
    let q := k - nPairs
    if q = 0 then ([], 324 * denominator - 18 * scaleSq)
    else if q ≤ 18 then ([q-1], -36 * denominator + scaleSq)
    else
      let p := q - 19
      (reduceWord [p/18, p%18], denominator)

/-- All contributions are assigned to their actual freely reduced word
and sum to the ledger coefficient. -/
def checkCoefficient (support : Array Word) (g : Array (Array Int))
    (w : Word) (raw : Int) (ids : List Nat) : Bool :=
  ids.all (fun k => decide (k < nTerms ∧ (term support g k).1 = w)) &&
  decide ((ids.map fun k => (term support g k).2).sum = raw)

def checkClass (support : Array Word) (g : Array (Array Int))
    (c : FlowClass) (ids : List (List Nat)) : Bool :=
  decide (c.words.length = ids.length ∧ c.raw.length = ids.length) &&
  (List.zipWith (fun w x => checkCoefficient support g w x.1 x.2)
    c.words (List.zip c.raw ids)).all id

def checkBatch (support : Array Word) (g : Array (Array Int))
    (cs : List FlowClass) (ids : List (List (List Nat))) : Bool :=
  decide (cs.length = ids.length) &&
  (List.zipWith (checkClass support g) cs ids).all id

def batchRoster (ids : List (List (List Nat))) : List Nat :=
  ids.flatten.flatten

/-- Stable binary radix partition. Unlike the well-founded mergeSort,
this uses only structurally recursive list functions and Nat arithmetic,
so closed certificate checks can reduce in the kernel. -/
def radixPass (xs : List Nat) (d : Nat) : List Nat :=
  let p := fun n => n / d % 2 == 0
  xs.filter p ++ xs.filter (fun n => !(p n))

/-- All term IDs are < 2^16. The permutation property holds for every
input, independently of that range. -/
def rosterSort (xs : List Nat) : List Nat :=
  [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768].foldl
    radixPass xs

def rosterBucket (start count : Nat) (ids : List (List Nat)) : Bool :=
  decide (rosterSort ids.flatten = (List.range count).map (start + ·))

def testSupport : Array Word := #[[], [0]]
def testGram : Array (Array Int) := #[#[2, -2], #[2]]
theorem red_test : reduceWord [0, 2, 11, 9, 4] = [4] := by decide +kernel
theorem dot_test : dot [1, -2, 3] [-3, 1, 4] = 7 := by decide +kernel
theorem upper_entry : gramEntry testGram 0 1 = -2 := by decide +kernel
theorem lower_entry : gramEntry testGram 1 0 = -2 := by decide +kernel
theorem bad_coefficient :
    checkCoefficient testSupport testGram [0] 9 [1] = false := by decide +kernel
theorem correct_coefficient :
    checkCoefficient testSupport testGram [0] 10 [1] = true := by decide +kernel
theorem wrong_word :
    checkCoefficient testSupport testGram [1] 10 [1] = false := by decide +kernel
theorem roster_ok : rosterBucket 0 4 [[0, 2], [1, 3]] = true := by decide +kernel
theorem roster_duplicate : rosterBucket 0 4 [[0, 2], [0, 3]] = false := by decide +kernel
theorem roster_omission : rosterBucket 0 4 [[0, 2], [1]] = false := by decide +kernel

end GA09.Gram
#audit_closed_axioms GA09.Gram.red_test
#audit_closed_axioms GA09.Gram.dot_test
#audit_closed_axioms GA09.Gram.upper_entry
#audit_closed_axioms GA09.Gram.lower_entry
#audit_closed_axioms GA09.Gram.bad_coefficient
#audit_closed_axioms GA09.Gram.correct_coefficient
#audit_closed_axioms GA09.Gram.wrong_word
#audit_closed_axioms GA09.Gram.roster_ok
#audit_closed_axioms GA09.Gram.roster_duplicate
#audit_closed_axioms GA09.Gram.roster_omission
