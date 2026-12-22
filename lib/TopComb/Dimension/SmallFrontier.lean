module

public import TopComb.Dimension.ManifoldDimension
public import Mathlib.Topology.UnitInterval

/-!
# Small frontiers in manifold charts

For the construction of orbit representatives in Kushkuley and Balanov, *Geometric Methods
in Degree Theory for Equivariant Maps*, Lemma 2.2, one needs neighbourhoods with a
lower-dimensional frontier. The locally Euclidean case of Lemma 1.3 follows from the
covering dimension of the boundary sphere in a chart.
-/

@[expose] public section

open Topology TopologicalSpace Set Module Metric unitInterval

namespace TopComb

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The interior of a cylinder on a manifold is locally Euclidean of dimension one
higher than the base. This concerns points in the closed cylinder away from the ends. -/
theorem isLocallyEuclideanAt_cylinder {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (hE : finrank ℝ E = n) (x : M) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    IsLocallyEuclideanAt (x, t) (n + 1) := by
  have hx : IsLocallyEuclideanAt x n := hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x
  refine hx.prod ?_
  have ht : IsLocallyEuclideanAt (t : ℝ) 1 := by
    simpa using isLocallyEuclideanAt_finiteDimensional (t : ℝ)
  have hw : (I : Set ℝ) ∈ 𝓝 (t : ℝ) :=
    Icc_mem_nhds (unitInterval.pos_iff_ne_zero.mpr h0) (unitInterval.lt_one_iff_ne_one.mpr h1)
  obtain ⟨φ, hφ, ⟨v, hv⟩, hu⟩ := ht.exists_subset hw
  have h (a) := hu (mem_range_self a)
  refine ⟨Set.codRestrict φ I h, ?_, v, Subtype.ext hv⟩
  exact ⟨hφ.isEmbedding.codRestrict I h, (hφ.isOpenMap.codRestrict h).isOpen_range⟩

/-- **Small frontier at a locally Euclidean point** (Kushkuley and Balanov,
Lemma 1.3). Shrink a chart into the prescribed neighbourhood and take the image
of the unit ball. Its frontier embeds into the unit sphere. -/
theorem IsLocallyEuclideanAt.exists_open_small_frontier [T2Space X] {x : X}
    (hx : IsLocallyEuclideanAt x (n + 1)) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ W ∧ HasCoveringDimLE (frontier U) n := by
  obtain ⟨φ, hφ, ⟨v, hv⟩, hs⟩ := hx.exists_subset hW
  let f := φ ∘ Homeomorph.addRight v
  have hf : IsOpenEmbedding f := hφ.comp (Homeomorph.addRight v).isOpenEmbedding
  let U := f '' ball 0 1
  have ho : IsOpen U := hf.isOpenMap _ isOpen_ball
  have hc : closure U ⊆ f '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hf.continuous).isClosed
  have hsub : closure U ⊆ range f := hc.trans (image_subset_range _ _)
  refine ⟨U, ho, ⟨0, mem_ball_self one_pos, ?_⟩, hsub.trans ?_, ?_⟩
  · simpa [f] using hv
  · rintro _ ⟨y, rfl⟩
    exact hs ⟨_, rfl⟩
  · have hfr : f ⁻¹' frontier U ⊆ sphere 0 1 := by
      rw [ho.frontier_eq, ← closedBall_sdiff_ball]
      intro y hy
      exact ⟨(hf.injective.mem_set_image).mp (hc hy.1),
        fun h => hy.2 (mem_image_of_mem _ h)⟩
    let e := hf.isEmbedding.homeomorphOfSubsetRange (frontier_subset_closure.trans hsub)
    exact ((IsEmbedding.inclusion hfr).comp e.symm.isEmbedding).hasCoveringDimLE
      (hasCoveringDimLE_sphere n)

end TopComb
