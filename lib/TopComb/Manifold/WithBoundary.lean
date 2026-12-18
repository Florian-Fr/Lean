module

public import TauCeti.Geometry.Manifold.Boundary.Invariance
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Topological manifolds with boundary, without a chosen atlas

A topological space `X` is a manifold with boundary of dimension `k + 1` when every point has an
open neighbourhood homeomorphic to an open subset of the half-space
`EuclideanHalfSpace (k + 1) = {x ∈ ℝᵏ⁺¹ | 0 ≤ x₀}`. The dimension is written `k + 1` so that the
model needs no `NeZero` argument. This is a property of `X`, not a structure on it: no atlas is
chosen. A point is a boundary point when some such homeomorphism sends it to the hyperplane
`x₀ = 0`; by invariance of domain (TauCeti's `OpenPartialHomeomorph.isBoundaryPoint_iff`) every
homeomorphism of this kind then does.

## Main definitions

* `TopComb.IsManifoldWithBoundaryOfDim X k`: every point of `X` has an open neighbourhood
  homeomorphic to an open subset of `EuclideanHalfSpace (k + 1)`.
* `TopComb.manifoldBoundary X k`: the points that some such homeomorphism sends to the boundary
  hyperplane.

## Main results

* `TopComb.isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace`: the predicate holds exactly
  when `X` admits a `ChartedSpace (EuclideanHalfSpace (k + 1)) X` structure, and
  `TopComb.manifoldBoundary_eq_boundary` identifies `manifoldBoundary X k` with Mathlib's boundary
  `(𝓡∂ (k + 1)).boundary X` for every such structure.
* `TopComb.mem_manifoldBoundary_iff_of_chart` and
  `TopComb.mem_manifoldBoundary_iff_of_homeomorph`: a boundary point is detected by every chart.
* `TopComb.IsManifoldWithBoundaryOfDim.of_isOpenEmbedding` and
  `TopComb.mem_manifoldBoundary_iff_of_isOpenEmbedding`: open subspaces inherit the predicate and
  the boundary; `TopComb.isManifoldWithBoundaryOfDim_congr` and
  `TopComb.preimage_manifoldBoundary_of_homeomorph` do the same for homeomorphisms.
-/

@[expose] public section

open Set Topology

open scoped Manifold

namespace TopComb

variable (X : Type*) [TopologicalSpace X] (k : ℕ)

/-- **Manifold with boundary of dimension `k + 1`.** Every point of `X` has an open neighbourhood
homeomorphic to an open subset of the half-space `EuclideanHalfSpace (k + 1)`. -/
def IsManifoldWithBoundaryOfDim : Prop :=
  ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanHalfSpace (k + 1))), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧
    Nonempty (U ≃ₜ V)

/-- **The boundary of a manifold with boundary.** The points `x` of `X` which some homeomorphism
`e` of an open neighbourhood of `x` onto an open subset of `EuclideanHalfSpace (k + 1)` sends to
the hyperplane `x₀ = 0`. For a manifold with boundary, every such `e` does
(`TopComb.mem_manifoldBoundary_iff_of_homeomorph`). -/
def manifoldBoundary : Set X :=
  {x | ∃ (U : Set X) (V : Set (EuclideanHalfSpace (k + 1))) (e : U ≃ₜ V) (hx : x ∈ U),
    IsOpen U ∧ IsOpen V ∧ (e ⟨x, hx⟩ : EuclideanHalfSpace (k + 1)).1 0 = 0}

variable {X k}

/-- **Charts as open partial homeomorphisms.** `X` is a manifold with boundary of dimension
`k + 1` exactly when every point lies in the source of an open partial homeomorphism of `X` into
`EuclideanHalfSpace (k + 1)`. -/
theorem isManifoldWithBoundaryOfDim_iff_forall_exists_chart :
    IsManifoldWithBoundaryOfDim X k ↔
      ∀ x : X, ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1)), x ∈ c.source := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨U, V, hU, hx, hV, ⟨e⟩⟩ := h x
    obtain ⟨c, hc, -, -⟩ :=
      OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph hU hV e ⟨x, hx⟩
    exact ⟨c, hc ▸ hx⟩
  · obtain ⟨c, hx⟩ := h x
    exact ⟨c.source, c.target, c.open_source, hx, c.open_target, ⟨c.toHomeomorphSourceTarget⟩⟩

/-- **Boundary points through open partial homeomorphisms.** A point is a boundary point exactly
when some open partial homeomorphism of `X` into `EuclideanHalfSpace (k + 1)` defined at it sends
it to the boundary hyperplane. -/
theorem mem_manifoldBoundary_iff_exists_chart {x : X} :
    x ∈ manifoldBoundary X k ↔
      ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1)), x ∈ c.source ∧
        (c x).1 0 = 0 := by
  refine ⟨fun ⟨U, V, e, hx, hU, hV, h0⟩ => ?_, fun ⟨c, hx, h0⟩ => ?_⟩
  · obtain ⟨c, hc, -, hce⟩ :=
      OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph hU hV e ⟨x, hx⟩
    exact ⟨c, hc ▸ hx, by rw [hce ⟨x, hx⟩]; exact h0⟩
  · exact ⟨c.source, c.target, c.toHomeomorphSourceTarget, hx, c.open_source, c.open_target, h0⟩

/-- **A charted space is a manifold with boundary.** -/
theorem isManifoldWithBoundaryOfDim_of_chartedSpace
    [ChartedSpace (EuclideanHalfSpace (k + 1)) X] : IsManifoldWithBoundaryOfDim X k :=
  isManifoldWithBoundaryOfDim_iff_forall_exists_chart.2 fun x =>
    ⟨chartAt (EuclideanHalfSpace (k + 1)) x, mem_chart_source _ x⟩

/-- The charted space structure on a manifold with boundary given by a choice of a chart at every
point. -/
@[instance_reducible]
noncomputable def IsManifoldWithBoundaryOfDim.chartedSpace (h : IsManifoldWithBoundaryOfDim X k) :
    ChartedSpace (EuclideanHalfSpace (k + 1)) X where
  atlas := range fun x => (isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x).choose
  chartAt x := (isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x).choose
  mem_chart_source x := (isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x).choose_spec
  chart_mem_atlas x := mem_range_self x

/-- **Bridge to `ChartedSpace`.** `X` is a manifold with boundary of dimension `k + 1` exactly when
it admits a charted space structure modelled on `EuclideanHalfSpace (k + 1)`. -/
theorem isManifoldWithBoundaryOfDim_iff_nonempty_chartedSpace :
    IsManifoldWithBoundaryOfDim X k ↔ Nonempty (ChartedSpace (EuclideanHalfSpace (k + 1)) X) :=
  ⟨fun h => ⟨h.chartedSpace⟩, fun ⟨_⟩ => isManifoldWithBoundaryOfDim_of_chartedSpace⟩

/-- In any charted space structure on `X` modelled on the half-space, a point is a boundary point
in Mathlib's sense exactly when a given chart at it sends it to the boundary hyperplane. -/
theorem isBoundaryPoint_iff_of_chart [ChartedSpace (EuclideanHalfSpace (k + 1)) X]
    (c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1))) {x : X} (hx : x ∈ c.source) :
    (𝓡∂ (k + 1)).IsBoundaryPoint x ↔ (c x).1 0 = 0 := by
  rw [c.isBoundaryPoint_iff_mem_frontier_range (𝓡∂ (k + 1)) hx,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
    modelWithCornersEuclideanHalfSpace_apply, eq_comm]

/-- **Bridge to Mathlib's boundary.** For every charted space structure on `X` modelled on
`EuclideanHalfSpace (k + 1)`, the boundary `manifoldBoundary X k` is Mathlib's boundary
`(𝓡∂ (k + 1)).boundary X`; in particular the latter does not depend on the atlas. -/
theorem manifoldBoundary_eq_boundary [ChartedSpace (EuclideanHalfSpace (k + 1)) X] :
    manifoldBoundary X k = (𝓡∂ (k + 1)).boundary X := by
  ext x
  rw [mem_manifoldBoundary_iff_exists_chart]
  refine ⟨fun ⟨c, hx, h0⟩ => (isBoundaryPoint_iff_of_chart c hx).2 h0, fun h => ?_⟩
  exact ⟨chartAt _ x, mem_chart_source _ x,
    (isBoundaryPoint_iff_of_chart (chartAt _ x) (mem_chart_source _ x)).1 h⟩

/-- **Invariance of the boundary.** On a manifold with boundary, every chart at a point detects
whether the point is a boundary point. -/
theorem mem_manifoldBoundary_iff_of_chart (h : IsManifoldWithBoundaryOfDim X k)
    (c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1))) {x : X} (hx : x ∈ c.source) :
    x ∈ manifoldBoundary X k ↔ (c x).1 0 = 0 := by
  let := h.chartedSpace
  rw [manifoldBoundary_eq_boundary]
  exact isBoundaryPoint_iff_of_chart c hx

/-- **Invariance of the boundary, homeomorphism form.** On a manifold with boundary, every
homeomorphism of an open neighbourhood of `x` onto an open subset of the half-space detects
whether `x` is a boundary point. -/
theorem mem_manifoldBoundary_iff_of_homeomorph (h : IsManifoldWithBoundaryOfDim X k) {U : Set X}
    {V : Set (EuclideanHalfSpace (k + 1))} (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) {x : X}
    (hx : x ∈ U) :
    x ∈ manifoldBoundary X k ↔ (e ⟨x, hx⟩ : EuclideanHalfSpace (k + 1)).1 0 = 0 := by
  obtain ⟨c, hc, -, hce⟩ :=
    OpenPartialHomeomorph.exists_source_eq_target_eq_of_homeomorph hU hV e ⟨x, hx⟩
  rw [mem_manifoldBoundary_iff_of_chart h c (hc ▸ hx), hce ⟨x, hx⟩]

/-- **The boundary is closed.** -/
theorem isClosed_manifoldBoundary (h : IsManifoldWithBoundaryOfDim X k) :
    IsClosed (manifoldBoundary X k) := by
  let := h.chartedSpace
  rw [manifoldBoundary_eq_boundary]
  exact (𝓡∂ (k + 1)).isClosed_boundary_of_finiteDimensional

section OpenEmbedding

variable {W : Type*} [TopologicalSpace W] {f : W → X}

/-- **Open subspaces are manifolds with boundary.** A space with an open embedding into a manifold
with boundary of dimension `k + 1` is one. -/
theorem IsManifoldWithBoundaryOfDim.of_isOpenEmbedding (h : IsManifoldWithBoundaryOfDim X k)
    (hf : IsOpenEmbedding f) : IsManifoldWithBoundaryOfDim W k := by
  rw [isManifoldWithBoundaryOfDim_iff_forall_exists_chart] at h ⊢
  intro w
  have : Nonempty W := ⟨w⟩
  obtain ⟨c, hc⟩ := h (f w)
  exact ⟨(hf.toOpenPartialHomeomorph f).trans c, by simpa using hc⟩

/-- **The boundary of an open subspace.** For an open embedding `f` of `W` into `X`, a point `w`
is a boundary point of `W` exactly when `f w` is a boundary point of `X`. -/
theorem mem_manifoldBoundary_iff_of_isOpenEmbedding (hf : IsOpenEmbedding f) (w : W) :
    f w ∈ manifoldBoundary X k ↔ w ∈ manifoldBoundary W k := by
  have : Nonempty W := ⟨w⟩
  simp only [mem_manifoldBoundary_iff_exists_chart]
  refine ⟨fun ⟨c, hc, h0⟩ => ⟨(hf.toOpenPartialHomeomorph f).trans c, by simpa using hc,
    by simpa using h0⟩, fun ⟨c, hc, h0⟩ => ⟨(hf.toOpenPartialHomeomorph f).symm.trans c, ?_, ?_⟩⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_range_self,
      mem_preimage, true_and]
    rwa [hf.toOpenPartialHomeomorph_left_inv]
  · simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rwa [hf.toOpenPartialHomeomorph_left_inv]

/-- **Open subsets are manifolds with boundary.** -/
theorem IsManifoldWithBoundaryOfDim.subtype (h : IsManifoldWithBoundaryOfDim X k) {U : Set X}
    (hU : IsOpen U) : IsManifoldWithBoundaryOfDim U k :=
  h.of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

/-- **The boundary of an open subset** is the trace of the boundary. -/
theorem manifoldBoundary_subtype {U : Set X} (hU : IsOpen U) :
    manifoldBoundary U k = (↑) ⁻¹' manifoldBoundary X k := by
  ext w
  exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal w).symm

end OpenEmbedding

section Homeomorph

variable {Y : Type*} [TopologicalSpace Y]

/-- **Homeomorphisms preserve manifolds with boundary.** -/
theorem isManifoldWithBoundaryOfDim_congr (e : X ≃ₜ Y) :
    IsManifoldWithBoundaryOfDim X k ↔ IsManifoldWithBoundaryOfDim Y k :=
  ⟨fun h => h.of_isOpenEmbedding e.symm.isOpenEmbedding,
    fun h => h.of_isOpenEmbedding e.isOpenEmbedding⟩

/-- **Homeomorphisms preserve the boundary.** -/
theorem preimage_manifoldBoundary_of_homeomorph (e : X ≃ₜ Y) :
    e ⁻¹' manifoldBoundary Y k = manifoldBoundary X k := by
  ext x
  exact mem_manifoldBoundary_iff_of_isOpenEmbedding e.isOpenEmbedding x

end Homeomorph

end TopComb
