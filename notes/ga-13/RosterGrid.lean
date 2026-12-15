import GA13.TermAssembly

/-! Row-major and column-major term rosters have the same multiplicities.
The proof uses counts and commuting finite sums, avoiding a single
58,424-element kernel sort. -/
namespace GA13.RosterGrid
open scoped BigOperators
open GA09.Gram GA13.TermAssembly

private theorem count_flatten (a : Nat) (xs : List (List Nat)) :
    xs.flatten.count a = (xs.map fun l => l.count a).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.count_append, ih]

private theorem count_ofFn_flatten {n : Nat} (a : Nat) (f : Fin n → List Nat) :
    (List.ofFn f).flatten.count a = ∑ i, (f i).count a := by
  rw [count_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-- General rectangular-grid assembly: each row can be replaced by its
checked allocation roster, and each column by its checked coverage bucket.
The conclusion accounts for multiplicity, not merely set membership. -/
theorem grid_roster_perm {m n : Nat} (grid : Fin m → Fin n → List Nat)
    (rows : Fin m → List Nat) (cols : Fin n → List Nat)
    (hrow : ∀ i, (rows i).Perm (List.ofFn (grid i)).flatten)
    (hcol : ∀ j, ((List.ofFn fun i => grid i j).flatten).Perm (cols j)) :
    (List.ofFn rows).flatten.Perm (List.ofFn cols).flatten := by
  apply List.perm_iff_count.mpr
  intro a
  rw [count_ofFn_flatten, count_ofFn_flatten]
  calc
    (∑ i, (rows i).count a) = ∑ i, ∑ j, (grid i j).count a := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (List.perm_iff_count.mp (hrow i) a).trans
        (count_ofFn_flatten a (grid i))
    _ = ∑ j, ∑ i, (grid i j).count a := Finset.sum_comm
    _ = ∑ j, (cols j).count a := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (count_ofFn_flatten a (fun i => grid i j)).symm.trans
        (List.perm_iff_count.mp (hcol j) a)

/-- Connect the exact per-shard radix roster equality to a permutation. -/
theorem checked_shard_perm (roster : List Nat) (buckets : List (List Nat))
    (h : rosterSort roster = buckets.flatten) :
    roster.Perm buckets.flatten :=
  (rosterSort_perm roster).symm.trans (List.Perm.of_eq h)

theorem checked_column_range (start count : Nat) (buckets : List (List Nat))
    (h : rosterBucket start count buckets = true) :
    buckets.flatten.Perm (List.range' start count) := by
  rw [List.range'_eq_map_range]
  exact checked_bucket_perm start count buckets h

/-- Contiguous chunks cover a range with the correct multiplicity.
This avoids evaluating or comparing a single enormous range literal. -/
def chunkRanges (start width : Nat) : Nat → List (List Nat)
  | 0 => []
  | n+1 => List.range' start width :: chunkRanges (start+width) width n

theorem chunkRanges_flatten (start width n : Nat) :
    (chunkRanges start width n).flatten = List.range' start (width*n) := by
  induction n generalizing start with
  | zero => simp [chunkRanges]
  | succ n ih =>
      simp only [chunkRanges, List.flatten_cons, ih, Nat.mul_succ]
      rw [List.range'_append_1, Nat.add_comm width (width*n)]

end GA13.RosterGrid

#audit_axioms GA13.RosterGrid.grid_roster_perm
#audit_axioms GA13.RosterGrid.checked_shard_perm
#audit_axioms GA13.RosterGrid.checked_column_range
#audit_axioms GA13.RosterGrid.chunkRanges_flatten
