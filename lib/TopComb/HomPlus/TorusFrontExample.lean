module

public import TopComb.HomPlus.TorusFrontComplex

/-!
# The complex of torus fronts with three northbound and three eastbound edges

The complex of all torus fronts with `m = n = 3` consists of two cubes and six squares and their
faces (`exists_le_cube_or_square`). Each of the six squares contains a vertex that belongs to no
other maximal cell (`squareVertex_le`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.3 and
  Figure 20.6, pp. 362–363.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront.Example

/-- The two cubes: all corners of the two alternating fronts are flipped. -/
def cube (i : Fin 2) : Flip 3 3 where
  north := {(i.val : ZMod (3 + 3)), (i.val : ZMod (3 + 3)) + 2, (i.val : ZMod (3 + 3)) + 4}
  card_north := by revert i; decide
  corners := {(i.val : ZMod (3 + 3)) + 1, (i.val : ZMod (3 + 3)) + 3, (i.val : ZMod (3 + 3)) + 5}
  isNW := by revert i; decide

/-- The six squares: two corners of the front with the northbound edges `j`, `j + 2`, `j + 3` are
flipped. In terms of collections of sets this is `{{j, j + 1}, {j + 2}, {j + 3, j + 4}}`. -/
def square (j : ZMod 6) : Flip 3 3 where
  north := {j, j + 2, j + 3}
  card_north := by revert j; decide
  corners := {j + 1, j + 4}
  isNW := by revert j; decide

/-- The vertex with the northbound edges `j + 1`, `j + 2`, `j + 3`. -/
def squareVertex (j : ZMod 6) : Flip 3 3 where
  north := {j + 1, j + 2, j + 3}
  card_north := by revert j; decide
  corners := ∅
  isNW := by simp

theorem dim_cube (i : Fin 2) : (cube i).dim = 3 := by revert i; decide

theorem dim_square (j : ZMod 6) : (square j).dim = 2 := by revert j; decide

theorem dim_squareVertex (j : ZMod 6) : (squareVertex j).dim = 0 := rfl

/-- For `g = 1` all flips belong to the complex. -/
theorem mem_frontComplex (F : Flip 3 3) : F ∈ frontComplex 3 3 1 :=
  fun _ _ => hasLegs_of_le_one le_rfl

instance (F G : Flip 3 3) : Decidable (F ≤ G) :=
  decidable_of_iff (F.corners ⊆ G.corners ∧ ∃ K ∈ G.corners.powerset,
    Disjoint K F.corners ∧ F.north = flipAt G.north K) (by simp [Flip.le_def])

/-- **Every cell is a face of one of the two cubes or of one of the six squares.** -/
theorem exists_le_cube_or_square (F : Flip 3 3) :
    (∃ i, F ≤ cube i) ∨ ∃ j, F ≤ square j := by
  have key : ∀ S ∈ (univ : Finset (ZMod 6)).powersetCard 3,
      ∀ K ∈ (univ.filter fun i => IsNW S i).powerset,
        (∃ i : Fin 2, K ⊆ (cube i).corners ∧ ∃ L ∈ (cube i).corners.powerset,
          Disjoint L K ∧ S = flipAt (cube i).north L) ∨
        ∃ j : ZMod 6, K ⊆ (square j).corners ∧ ∃ L ∈ (square j).corners.powerset,
          Disjoint L K ∧ S = flipAt (square j).north L := by
    decide +kernel
  have h := key F.north (mem_powersetCard.2 ⟨subset_univ _, F.card_north⟩) F.corners
    (mem_powerset.2 fun i hi => mem_filter.2 ⟨mem_univ _, F.isNW i hi⟩)
  simpa only [Flip.le_def, mem_powerset] using h

/-- **Each square contains a vertex that belongs to no other maximal cell.** -/
theorem squareVertex_le (j : ZMod 6) : squareVertex j ≤ square j ∧
    (∀ i, ¬ squareVertex j ≤ cube i) ∧ ∀ k, squareVertex j ≤ square k → k = j := by
  revert j
  decide +kernel

/-- The two cubes and the six squares are pairwise incomparable, so that they are the maximal
cells. -/
theorem not_le : (∀ i i', cube i ≤ cube i' → i = i') ∧ (∀ i j, ¬ cube i ≤ square j) ∧
    (∀ i j, ¬ square j ≤ cube i) ∧ ∀ j k, square j ≤ square k → j = k := by
  decide +kernel

end TopComb.TorusFront.Example
