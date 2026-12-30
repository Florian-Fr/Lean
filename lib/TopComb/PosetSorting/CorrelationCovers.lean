module

public import TopComb.PosetSorting.CorrelationDeletion
public import TopComb.PosetSorting.CorrelationSubsets

/-!
# Deletion inequalities for minimal elements with unique covers

For each unique cover the corresponding two-point deletion count gives a lower bound
on the number of extensions with the first two labels in a singleton and its upper
closure. Applying the two- and three-subset correlation inequalities to singletons
gives inequalities for the deletion counts.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*, Corollaries
  3.10 and 3.11.
-/

@[expose] public section

open Finset

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] [DecidableEq X] (r : X → X → Prop) [IsPartialOrder X r]
    {x y z u v w : X}

/-- Chan and Pak, Corollary 3.10, equation (3.5). -/
theorem correlation_two_covers (hx : IsMin r x) (hy : IsMin r y) (hxy : x ≠ y)
    (hv : IsUniqueCover r x v) (hw : IsUniqueCover r y w) :
    deletedCount r {x, v} * deletedCount r {y, w} ≤ deletedCount r {x, y} ^ 2 := by
  have : Nonempty X := ⟨x⟩
  have hn : 2 ≤ Fintype.card X := by
    simpa only [card_pair hxy] using card_le_univ ({x, y} : Finset X)
  have hD : (0 : ℝ) < #(linearExtensions r) := Nat.cast_pos.mpr (card_linearExtensions_pos r)
  have h := correlation_two_subsets r hn {x} {y} (by simpa using hxy) (by simpa using hy)
  have h' := (mul_le_mul (deleted_le_pairProb_upperClosure r hx hv)
    (deleted_le_pairProb_upperClosure r hy hw)
    (div_nonneg (Nat.cast_nonneg _) hD.le) (pairProb_nonneg r _ _)).trans h
  rw [pairProb_singleton_eq_deleted r hx hy hxy, div_pow, div_mul_div_comm, ← sq,
    div_le_div_iff_of_pos_right (pow_pos hD 2)] at h'
  exact_mod_cast h'

/-- Chan and Pak, Corollary 3.11, equation (3.6). -/
theorem correlation_three_min_cover (hx : IsMin r x) (hy : IsMin r y) (hz : IsMin r z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hu : IsUniqueCover r z u) :
    deletedCount r {u, z} * deletedCount r {x, y} ≤
      2 * deletedCount r {x, z} * deletedCount r {y, z} := by
  have : Nonempty X := ⟨x⟩
  have hn : 2 ≤ Fintype.card X := by
    simpa only [card_pair hxy] using card_le_univ ({x, y} : Finset X)
  have hD : (0 : ℝ) < #(linearExtensions r) := Nat.cast_pos.mpr (card_linearExtensions_pos r)
  have h := (correlation_three_subsets r hn {x} {y} {z}
    (by simpa using hxy) (by simpa using hxz) (by simpa using hyz)
    (by simpa using hy) (by simpa using hz)).1
  have h' := (mul_le_mul_of_nonneg_right (deleted_le_pairProb_upperClosure r hz hu)
    (pairProb_nonneg r {x} {y})).trans h
  rw [pairProb_singleton_eq_deleted r hx hy hxy, pairProb_singleton_eq_deleted r hx hz hxz,
    pairProb_singleton_eq_deleted r hy hz hyz, ← mul_div_assoc (2 : ℝ),
    div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (mul_pos hD hD)] at h'
  rw [Finset.pair_comm u z]
  exact_mod_cast h'

end TopComb.PosetSorting
