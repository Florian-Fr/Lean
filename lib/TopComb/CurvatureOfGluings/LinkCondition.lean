module

public import TopComb.PolyhedralSpaces.Surfaces
public import TopComb.ConeCurvature.ConeTheorem
public import TopComb.ModelSpaces.Subspaces

/-!
# Curvature bounds of polyhedral spaces and links

Let `P` be a space that is glued from polyhedra of a space of constant curvature `κ`, where every
point belongs to only finitely many cells or the cells have only finitely many isometry types. Near
a point `x` it is isometric to the cone of curvature `κ` over the link of `x`. Hence `P` has
curvature at most `κ` if and only if the cones over all links are CAT(κ) spaces, that is, if and
only if the links with the metric `min d π` are CAT(1) spaces. Likewise `P` has curvature at least
`κ` if and only if the links are CBB(1) spaces in which the triangles have perimeter at most `2π`.
There is no condition on the dimension.

* `CellAtlas.HasConeLinks`: the properties of the links that are used;
  `HasConeLinks.of_finite`, `HasConeLinks.of_isPolyhedral`, `HasConeLinks.of_hasPattern`.
* `HasConeLinks.curvatureLE_iff`, `HasConeLinks.curvatureLE_iff_angleSpace`
* `HasConeLinks.curvatureGE_iff`, `HasConeLinks.curvatureGE_iff_angleSpace`

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 4.2.3 and 4.7.
* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ConeCurvature
  TopComb.ModelSpaces TopComb.PolyhedralSpaces
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A} {κ : ℝ} {K : ∀ t, ConeCharts κ (X t)}

/-- Every point has a cone radius, and different points of a link have a positive distance. -/
structure HasConeLinks (C : CellAtlas P D A) (K : ∀ t, ConeCharts κ (X t)) : Prop where
  exists_isConeRadius (x : P) : ∃ ρ, C.IsConeRadius K x ρ
  eq_of_edist_eq_zero (x : P) (ξ η : C.Link K x) : edist ξ η = 0 → ξ = η

namespace HasConeLinks

/-- A space with a finite polyhedral pattern. -/
theorem of_hasPattern {𝓡 : GluingPattern D} (h : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral)
    (K : ∀ t, ConeCharts κ (X t)) : HasConeLinks C K where
  exists_isConeRadius := h.exists_isConeRadius h𝓡 K
  eq_of_edist_eq_zero x ξ η hξ := by
    obtain ⟨t, a, p, hx⟩ := C.exists_eq_carries x
    exact (h.linkAtlas (K := K) h𝓡 hx).eq_of_edist_eq_zero (C.isGlued_linkAtlas K x) hξ

/-- A polyhedral space with finitely many isometry types of cells. -/
theorem of_isPolyhedral {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
    {A : T → Type*} {C : CellAtlas P D A} {H : ∀ t, Set (X t × X t)} (h : C.IsPolyhedral κ H)
    [Finite T] [∀ t, IsModelSpace κ (X t)] (K : ∀ t, ConeCharts κ (X t)) : HasConeLinks C K :=
  let ⟨_, _, h𝓡, hP⟩ := h.exists_hasPattern
  of_hasPattern hP h𝓡 K

/-- A polyhedral space in which every point belongs to only finitely many cells. -/
theorem of_finite {H : ∀ t, Set (X t × X t)} (h : C.IsPolyhedral κ H)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) (K : ∀ t, ConeCharts κ (X t)) :
    HasConeLinks C K where
  exists_isConeRadius x := h.exists_isConeRadius_of_finite K
    (by simpa only [CellAtlas.mem_range_chart_iff] using hfin x)
  eq_of_edist_eq_zero x ξ η hξ := by
    obtain ⟨𝓡, -, hL⟩ := h.exists_hasPattern_linkAtlas K (hfin x)
    exact hL.eq_of_edist_eq_zero (C.isGlued_linkAtlas K x) hξ

variable (h : HasConeLinks C K)

/-- The metric of a link, with values in `[0, ∞]`. -/
@[instance_reducible]
noncomputable def linkMetric (x : P) : EMetricSpace (C.Link K x) where
  eq_of_edist_eq_zero := h.eq_of_edist_eq_zero x _ _

variable [MetricSpace P] (hC : C.IsGlued)
include h hC

/-- The curvature is at most `κ` near `x` if and only if the cone over the link is a CAT(κ)
space. -/
theorem exists_isCATOn_iff (x : P) :
    (∃ U ∈ 𝓝 x, IsCATOn κ U) ↔ IsCATSpace κ (KCone κ (C.Link K x)) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius x
  let _ := h.linkMetric x
  rw [exists_isCATOn_iff_of_isLocalIsometryAt (hρ.isLocalIsometryAt_logMap hC), hρ.logMap_self]
  exact (isCATSpace_kCone_tfae κ (C.Link K x)).out 3 1

/-- The curvature is at least `κ` near `x` if and only if the cone over the link is a CBB(κ)
space. -/
theorem exists_isCBBOn_iff (x : P) :
    (∃ U ∈ 𝓝 x, IsCBBOn κ U) ↔ IsCBBSpace κ (KCone κ (C.Link K x)) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius x
  let _ := h.linkMetric x
  rw [exists_isCBBOn_iff_of_isLocalIsometryAt (hρ.isLocalIsometryAt_logMap hC), hρ.logMap_self]
  exact (isCBBSpace_kCone_tfae κ (C.Link K x)).out 3 1

/-- **The link condition, curvature at most `κ`**: the cones over all links are CAT(κ) spaces. -/
theorem curvatureLE_iff : CurvatureLE κ P ↔ ∀ x, IsCATSpace κ (KCone κ (C.Link K x)) :=
  ⟨fun H x => (h.exists_isCATOn_iff hC x).1 (H.exists_isCATOn x),
    fun H => ⟨fun x => (h.exists_isCATOn_iff hC x).2 (H x)⟩⟩

/-- **The link condition, curvature at least `κ`**: the cones over all links are CBB(κ) spaces. -/
theorem curvatureGE_iff : CurvatureGE κ P ↔ ∀ x, IsCBBSpace κ (KCone κ (C.Link K x)) :=
  ⟨fun H x => (h.exists_isCBBOn_iff hC x).1 (H.exists_isCBBOn x),
    fun H => ⟨fun x => (h.exists_isCBBOn_iff hC x).2 (H x)⟩⟩

/-- **The link condition, curvature at most `κ`** (M. Bridson, A. Haefliger, *Metric Spaces of
Non-Positive Curvature*, 1999): the links with the metric `min d π` are CAT(1)
spaces. -/
theorem curvatureLE_iff_angleSpace : CurvatureLE κ P ↔ ∀ x,
    letI := h.linkMetric x
    IsCATSpace 1 (AngleSpace (C.Link K x)) :=
  (h.curvatureLE_iff hC).trans (forall_congr' fun x =>
    let _ := h.linkMetric x
    isCATSpace_kCone_iff)

/-- **The link condition, curvature at least `κ`**: the links with the metric `min d π` are CBB(1)
spaces, and the perimeters of the triangles are at most `2π`. -/
theorem curvatureGE_iff_angleSpace : CurvatureGE κ P ↔ ∀ x,
    letI := h.linkMetric x
    IsCBBSpace 1 (AngleSpace (C.Link K x)) ∧
      ∀ ξ η ζ : C.Link K x, angDist ξ η + angDist η ζ + angDist ζ ξ ≤ 2 * π :=
  (h.curvatureGE_iff hC).trans (forall_congr' fun x =>
    let _ := h.linkMetric x
    isCBBSpace_kCone_iff)

end HasConeLinks

end TopComb.CurvatureOfGluings
