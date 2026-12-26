module

public import TopComb.MetricCones.ConvexSets
public import TopComb.MetricCones.PlanarSector

/-!
# The cone over a shortest path is convex, and flat for the Euclidean cone

Let `σ : [0, L] → X` be a shortest path of length `L ≤ π`, parametrized by arc length.

* `KCone.isMetricallyConvex_range_overPath`: the part of the cone over the image of `σ` is convex,
  for every curvature `κ`.
* `KCone.exists_isometry_planarSector`: for the Euclidean cone it is isometric to the sector of
  angle `L` in the plane, by the map `r e^{iφ} ↦ (r, σ φ)` (D. Burago, Y. Burago, S. Ivanov, *A
  Course in Metric Geometry*, 2001, Lemma 3.6.15).
* `KCone.exists_isometry_modelPlane`: for every `κ` it is isometric to a convex part of the cone
  over the unit circle, the plane of curvature `κ`; for `κ = 1` this is the unit sphere (Exercise
  3.6.22 (2)).
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.Discontinuity

namespace TopComb.MetricCones.KCone

variable {X : Type*} [EMetricSpace X] {L κ : ℝ} {σ : Icc 0 L → X}

/-- **The cone over a shortest path is convex** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 3.6.15 and Exercise 3.6.22 (2)). -/
theorem isMetricallyConvex_range_overPath (hL : 0 ≤ L) (hσ : Isometry σ) :
    IsMetricallyConvex (range (overPath κ hσ)) :=
  have := isGeodesicSpace_interval κ hL
  isMetricallyConvex_range_of_isGeodesicSpace (isometry_overPath κ hσ)

/-- **The Euclidean cone over a shortest path is flat** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Lemma 3.6.15): the map `r e^{iφ} ↦ (r, σ φ)` from the planar sector of
angle `L ≤ π`, with the metric of the plane, preserves distances, and its image is convex. -/
theorem exists_isometry_planarSector (hL : 0 ≤ L) (hL' : L ≤ π) (hσ : Isometry σ) :
    ∃ F : planarSector L → KCone 0 X, Isometry F ∧ IsMetricallyConvex (range F) ∧
      ∀ (r : ℝ) (φ : Icc 0 L) (hr : 0 ≤ r),
        F ⟨r * Complex.exp ((φ : ℝ) * Complex.I), r, φ, hr, φ.2, rfl⟩ = mk 0 r (σ φ) := by
  have : Nonempty (Icc 0 L) := ⟨⟨0, le_rfl, hL⟩⟩
  have hπ : L < 2 * π := by linarith [pi_pos]
  have hs (z : planarSector L) : ∃ q : KCone 0 (Icc 0 L), planarMap q = z := by
    obtain ⟨-, ρ, φ, hρ, hφ, rfl⟩ := z
    exact ⟨mk 0 ρ ⟨φ, hφ⟩, planarMap_mk hρ _⟩
  choose g hg using hs
  have hd (p q : KCone 0 (Icc 0 L)) : dist (planarMap p) (planarMap q) = dist p q := by
    obtain ⟨φ, hφ⟩ := p.exists_eq_mk
    obtain ⟨ψ, hψ⟩ := q.exists_eq_mk
    rw [hφ, hψ]
    exact dist_planarMap_of_le (radius_nonneg p) (radius_nonneg q) (abs_sub_le_iff.2
      ⟨by linarith [φ.2.2, ψ.2.1], by linarith [ψ.2.2, φ.2.1]⟩)
  have hgi : Isometry g := .of_dist_eq fun z w => by rw [← hd, hg, hg, Subtype.dist_eq]
  have hgs : Function.Surjective g := fun p =>
    ⟨⟨planarMap p, planarMap_mem p⟩, injective_planarMap hπ (hg _)⟩
  refine ⟨overPath 0 hσ ∘ g, (isometry_overPath 0 hσ).comp hgi, ?_, fun r φ hr => ?_⟩
  · rw [hgs.range_comp]
    exact isMetricallyConvex_range_overPath hL hσ
  · rw [Function.comp_apply, ← overPath_mk hσ]
    refine congrArg _ (injective_planarMap hπ ?_)
    rw [hg, planarMap_mk hr]

/-- **The cone over a shortest path is a part of the plane of curvature `κ`** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.6.22 (2)): there is an isometry from the
cone over the image of `σ` to a convex subset of the cone over the unit circle. -/
theorem exists_isometry_modelPlane (κ : ℝ) (hL : 0 ≤ L) (hL' : L ≤ π) (hσ : Isometry σ) :
    ∃ F : range (overPath κ hσ) → KCone κ (AngSphere ℂ), Isometry F ∧
      IsMetricallyConvex (range F) := by
  have := isGeodesicSpace_interval κ hL
  have h := isometry_map_circlePoint κ (a := 0) (b := L) (by linarith)
  let e := (isometry_overPath κ hσ).isometryEquivOnRange
  refine ⟨_, h.comp e.symm.isometry, ?_⟩
  rw [e.symm.surjective.range_comp]
  exact isMetricallyConvex_range_of_isGeodesicSpace h

end TopComb.MetricCones.KCone
