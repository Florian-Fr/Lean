module

public import TopComb.QuasiIsometries.ExplicitFreeGroupMap
public import TopComb.QuasiIsometries.LargeSpheres
public import TopComb.QuasiIsometries.LeftInvariantMetrics
public import TopComb.QuasiIsometries.LoopLength
public import TopComb.QuasiIsometries.Maps
public import TopComb.QuasiIsometries.OrbitMetrics

/-!
# Quasi-isometries: overview

This module imports the theory of quasi-isometries of metric spaces and finitely generated groups.
The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 8.3.

A map `f` with `L⁻¹ * d (x, y) - C ≤ d (f x, f y) ≤ L * d (x, y) + C` is a
`Metric.IsQuasiIsometricEmbedding L C f`. It is a `Metric.IsQuasiIsometry L C f` if in addition
every point of the target has distance at most `C` from the image. Spaces with such a map are
quasi-isometric, `Metric.IsQuasiIsometric X Y`. A group with a generating set `S` is regarded as the
metric space `Group.WithWordDist S`.

## Metric spaces

* `IsNet`, `IsSeparatedNet`: nets and separated nets. Every space contains a separated net
  (`exists_isSeparatedNet`).
* `isQuasiIsometric_iff_exists_isSeparatedNet`: spaces are quasi-isometric if and only if they
  contain bi-Lipschitz equivalent separated nets. `isQuasiIsometric_iff_exists_biLipschitzWith` is
  the version with spaces at finite Gromov–Hausdorff distance.
* `exists_isQuasiIsometry_one_iff`: finite Gromov–Hausdorff distance means a quasi-isometry with
  constant `L = 1`.
* `isRoughlyGeodesicWith_one_of_isLengthSpace`: length spaces are roughly geodesic.
  `IsLargeScaleGeodesic` is a weaker condition that is invariant under quasi-isometries.
* `finrank_eq_of_isQuasiIsometric_normedSpace`, `finrank_eq_of_isQuasiIsometric_hyperbolicSpace`:
  the dimension of normed spaces and of hyperbolic spaces is invariant under quasi-isometries.
  `not_isQuasiIsometricEmbedding_hyperbolicSpace_normedSpace_of_two_le`: hyperbolic spaces of
  dimension at least `2` have no quasi-isometric embedding into normed spaces of finite dimension.

## Groups

* `exists_isQuasiIsometry_smul`: the lemma of Švarc and Milnor. For an isometric action with
  finitely many elements of bounded displacement and with an orbit that is a net, the orbit map is a
  quasi-isometry and the group is finitely generated.
  `exists_isQuasiIsometry_smul_of_compactSpace_quotient` is the version for cocompact actions on
  length spaces, and `exists_wordDist_le_and_dist_smul_le_of_compactSpace_quotient` is the
  bi-Lipschitz version for free actions.
* `isQuasiIsometric_of_properlyDiscontinuousSMul`: two length spaces with properly discontinuous
  cocompact actions of the same group are quasi-isometric.
* `exists_isQuasiIsometry_monoidHom`: homomorphisms with finite kernel and image of finite index are
  quasi-isometries.
* `Metric.IsQuasiIsometricEmbedding.exists_wordGrowth_le`: the growth of groups is invariant under
  quasi-isometries.
* `isQuasiIsometric_freeGroup`: free groups of finite rank at least `2` are quasi-isometric to each
  other.
* `exists_isQuasiIsometry_freeGroupTwoToThree`: an explicit quasi-isometry from the free group of
  rank `2` onto the free group of rank `3`.
* `loopLength`: the length of the elements of the fundamental group of a metric space.

## Example

The groups `ℤ ^ m` and `ℤ ^ n` are quasi-isometric only for `m = n`, because `ℤ ^ n` is
quasi-isometric to `ℝ ^ n`. The free groups of rank `2` and `3` are quasi-isometric, but not to a
group `ℤ ^ n`.
-/

public section

open Metric Group

namespace TopComb.QuasiIsometries

/-- The groups `ℤ ^ m` and `ℤ ^ n`, with the word metrics of finite generating sets, are
quasi-isometric if and only if `m = n`. -/
theorem isQuasiIsometric_int_pi_iff {m n : ℕ} {S : Set (Multiplicative (Fin m → ℤ))}
    {T : Set (Multiplicative (Fin n → ℤ))} (hS : S.Finite) (hT : T.Finite)
    [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)] :
    IsQuasiIsometric (WithWordDist S) (WithWordDist T) ↔ m = n := by
  constructor
  · intro h
    simpa using finrank_eq_of_isQuasiIsometric_normedSpace
      (((isQuasiIsometric_int_pi (Fin m) hS).symm.trans h).trans
        (isQuasiIsometric_int_pi (Fin n) hT))
  · rintro rfl
    exact isQuasiIsometric_withWordDist hS hT

/-- A free group of finite rank at least `2` is not quasi-isometric to a group `ℤ ^ n`. -/
theorem not_isQuasiIsometric_freeGroup_int_pi {α : Type*} [Finite α] [Nontrivial α] {n : ℕ}
    {S : Set (FreeGroup α)} {T : Set (Multiplicative (Fin n → ℤ))} (hS : S.Finite) (hT : T.Finite)
    [Fact (Subgroup.closure S = ⊤)] [Fact (Subgroup.closure T = ⊤)] :
    ¬ IsQuasiIsometric (WithWordDist S) (WithWordDist T) := by
  intro h
  obtain ⟨_, _, f, hf⟩ := h.trans (isQuasiIsometric_int_pi (Fin n) hT)
  exact not_isQuasiIsometricEmbedding_freeGroup_normedSpace hS f hf.1

end TopComb.QuasiIsometries
