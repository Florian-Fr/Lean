module

public import TopComb.Cohomology.Grassmann.MaximalPower
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength

/-!
# Orientation height and Lusternik–Schnirelmann category

The height of the degree-one orientation class gives a lower bound on mod-two
cup length, hence on normalized LS category. For the ranks singled out by
Berstein's top-power criterion this bound is the dimension of the Grassmannian.
Here each open set of a categorical cover has nullhomotopic inclusion into
the ambient space.
-/

@[expose] public section

noncomputable section

namespace TopComb

open TauCeti

namespace Height

variable {X : Type} [TopologicalSpace X]

/-- The power convention used in the index calculations agrees with the
positive-degree products used for cup length. -/
theorem power_isPositiveDegreeCupProduct (a : H X 1) (j : ℕ) :
    IsPositiveDegreeCupProduct X F (j + 1) (power a j) := by
  induction j with
  | zero => exact .single Nat.one_ne_zero a
  | succ j ih => exact .cup Nat.one_ne_zero (show 1 + (j + 1) = j + 1 + 1 by omega) a ih

/-- A nonzero ordinary power of a mod-two degree-one class gives a cup-length bound. -/
theorem le_lsCupLength_of_mono_ne_zero {a : H X 1} {d : ℕ} (ha : mono a d ≠ 0) :
    (d : ℕ∞) ≤ lsCupLength X F := by
  cases d with
  | zero => simp
  | succ j => exact le_lsCupLength (power_isPositiveDegreeCupProduct a j) ha

private theorem prod_const (a : H X 1) (d : ℕ) : prod (fun _ : Fin d => a) = mono a d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [prod, mono_succ]
    exact congrArg _ ih

/-- A cover by `d` open sets whose inclusions are nullhomotopic kills
every d-th power of a mod-two degree-one class. -/
theorem mono_eq_zero_of_categoricalCover (a : H X 1) {d : ℕ}
    (c : LSCategoricalCover X Set.univ d) : mono a d = 0 := by
  rw [← prod_const]
  apply prod_zero_of_cover _ c.opens
  · intro x
    exact Set.mem_iUnion.mp (c.subset_iUnion (Set.mem_univ x))
  · intro i
    have hz : res (c.opens i : Set X) = 0 :=
      TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic (c.nullhomotopic i) Nat.one_ne_zero
    simp [hz]

end Height

namespace Geometry

variable {k : ℕ+} {N d : ℕ}

/-- Stong's height is a lower bound on the mod-two cup length of the real Grassmannian. -/
theorem stongHeight_le_lsCupLength (hk : k.val ≤ N) :
    (stongHeight k.val N : ℕ∞) ≤ lsCupLength (RGr k.val N) (ZMod 2) :=
  Height.le_lsCupLength_of_mono_ne_zero
    ((grassmann_orientation_mono_ne_zero_iff hk _).mpr le_rfl)

/-- A numerical lower bound on reduced LS category for all positive ranks. -/
theorem stongHeight_le_normalizedLSCategory (hk : k.val ≤ N) :
    (stongHeight k.val N : ℕ∞) ≤ normalizedLSCategory (RGr k.val N) :=
  (stongHeight_le_lsCupLength hk).trans lsCupLength_le_normalizedLSCategory

/-- At lines, hyperplanes and the exceptional ranks two and codimension two,
the reduced LS category is at least the dimension. -/
theorem dimension_le_normalizedLSCategory (hk : k.val < N)
    (h : min k.val (N - k.val) = 1 ∨
        (min k.val (N - k.val) = 2 ∧ ∃ s : ℕ, N - 1 = 2 ^ s)) :
    ((k.val * (N - k.val) : ℕ) : ℕ∞) ≤ normalizedLSCategory (RGr k.val N) :=
  (ENat.natCast_le_natCast.mpr ((dimension_le_stongHeight_iff k.property hk).mpr h)).trans
    (stongHeight_le_normalizedLSCategory hk.le)

/-- Every categorical cover requires strictly more members than the height. -/
theorem stongHeight_lt_categoricalCover_size (hk : k.val ≤ N)
    (c : LSCategoricalCover (RGr k.val N) Set.univ d) : stongHeight k.val N < d := by
  by_contra! h
  exact (grassmann_orientation_mono_ne_zero_iff hk d).mpr h
    (Height.mono_eq_zero_of_categoricalCover _ c)

/-- In the maximal cases at least dimension plus one open sets are needed. -/
theorem dimension_lt_categoricalCover_size (hk : k.val < N)
    (h : min k.val (N - k.val) = 1 ∨
        (min k.val (N - k.val) = 2 ∧ ∃ s : ℕ, N - 1 = 2 ^ s))
    (c : LSCategoricalCover (RGr k.val N) Set.univ d) : k.val * (N - k.val) < d :=
  lt_of_le_of_lt ((dimension_le_stongHeight_iff k.property hk).mpr h)
    (stongHeight_lt_categoricalCover_size hk.le c)

end Geometry
end TopComb
