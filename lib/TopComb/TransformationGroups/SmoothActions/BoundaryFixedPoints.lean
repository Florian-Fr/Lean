module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.Manifold.WithBoundary
public import TopComb.TransformationGroups.SmoothActions.HalfSpaceLinearization
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Fixed points of finite groups on manifolds with boundary

Let a finite group `G` act by `C¹` maps on a manifold with boundary `M`, modelled with corners `I`
whose range is the half-space `0 ≤ ℓ` of a continuous linear functional `ℓ ≠ 0` (this covers
`𝓡∂ n` and `(𝓡 n).prod (𝓡∂ 1)`). The fixed point set `M^G` is locally a manifold with boundary:

* `exists_fixedPoints_chart_of_isBoundaryPoint`: near a fixed point of `∂M` there is a chart of
  `M^G` in a half-space `EuclideanHalfSpace (k + 1)`, in which `M^G ∩ ∂M` corresponds to the
  boundary hyperplane;
* `exists_isLocallyEuclideanAt_of_isInteriorPoint`: near an interior point `M^G` is locally
  Euclidean.

The dimension may depend on the point. No assumption on the boundary is needed: a `C¹`
diffeomorphism of finite order fixing a boundary point preserves the inward normal direction there
modulo the tangent space of the boundary (`HalfSpaceGerm.apply_derivative`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Module

open scoped Manifold ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M]

variable (I) in
/-- The action in the chart at `x`. -/
def chartAction (x : M) (a : G) (v : E) : E := extChartAt I x (a • (extChartAt I x).symm v)

variable (hsm : ∀ a : G, ContMDiff I I 1 fun y : M => a • y) {x : M} (hx : x ∈ fixedPoints G M)

include hsm hx

/-- Near the image of a fixed point `x`, the points of the chart stay in it under the group. -/
theorem eventually_smul_mem_extChartAt_source (a : G) :
    ∀ᶠ v in 𝓝[range I] extChartAt I x x, a • (extChartAt I x).symm v ∈ (extChartAt I x).source := by
  have h1 : ∀ᶠ y in 𝓝 x, a • y ∈ (extChartAt I x).source := by
    refine (hsm a).continuous.continuousAt.eventually ?_
    change ∀ᶠ y in 𝓝 (a • x), y ∈ (extChartAt I x).source
    rw [hx a]
    exact extChartAt_source_mem_nhds x
  rwa [← map_extChartAt_symm_nhdsWithin_range (I := I), eventually_map] at h1

/-- **The germ of the action in a chart**, for a functional whose half-space agrees with the range
of the model near the image of the fixed point. -/
theorem halfSpaceGerm_chartAction {ℓ : E →L[ℝ] ℝ} (h0 : ℓ (extChartAt I x x) = 0)
    (hR : 𝓝[{v | 0 ≤ ℓ v}] extChartAt I x x = 𝓝[range I] extChartAt I x x)
    (hr : ∀ v ∈ range I, 0 ≤ ℓ v) :
    HalfSpaceGerm G ℓ (extChartAt I x x) (chartAction I x) where
  apply_center := h0
  contDiffWithinAt a := by
    have h1 := (contMDiffAt_iff.1 (hsm a x)).2
    rw [hx a] at h1
    exact ContDiffWithinAt.mono_of_mem_nhdsWithin h1
      (hR ▸ self_mem_nhdsWithin)
  map_center a := by rw [chartAction, extChartAt_to_inv, hx a]
  nonneg a := .of_forall fun _ => hr _ (mem_range_self _)
  map_one := by
    rw [hR]
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with v hv
    rw [chartAction, one_smul, (extChartAt I x).right_inv hv]
  map_mul a b := by
    rw [hR]
    filter_upwards [eventually_smul_mem_extChartAt_source hsm hx b] with v hv
    rw [chartAction, chartAction, (extChartAt I x).left_inv hv, smul_smul, chartAction]

/-- **The chart of the fixed point set near a fixed point**, for a functional `ℓ` whose half-space
agrees with the range of the model near the image of the point: an open embedding `j` of an open
neighbourhood of `x` in `M^G` into the half-space `0 ≤ ℓ` of a linear subspace `W`. It carries `ℓ`
on the chart to `ℓ`, and `ℓ` takes on `W` all its values. -/
theorem exists_fixedPoints_isOpenEmbedding [Finite G] [CompleteSpace E] {ℓ : E →L[ℝ] ℝ}
    (h0 : ℓ (extChartAt I x x) = 0)
    (hR : 𝓝[{v | 0 ≤ ℓ v}] extChartAt I x x = 𝓝[range I] extChartAt I x x)
    (hr : ∀ v ∈ range I, 0 ≤ ℓ v) :
    ∃ (W : Submodule ℝ E) (O : Set (fixedPoints G M)), IsOpen O ∧ ⟨x, hx⟩ ∈ O ∧
      (∀ y ∈ O, (y : M) ∈ (chartAt H x).source) ∧ (∀ v, ∃ w ∈ W, ℓ w = ℓ v) ∧
      ∃ j : O → {w : W | 0 ≤ ℓ w}, IsOpenEmbedding j ∧
        ∀ y, ℓ (j y).1 = ℓ (extChartAt I x (y : fixedPoints G M)) := by
  have := Fintype.ofFinite G
  have hg := halfSpaceGerm_chartAction hsm hx h0 hR hr
  have hev : ∀ᶠ v in 𝓝[{v | 0 ≤ ℓ v}] extChartAt I x x, v ∈ (extChartAt I x).target ∧
      ∀ a : G, a • (extChartAt I x).symm v ∈ (extChartAt I x).source := by
    rw [hR]
    exact Eventually.and (extChartAt_target_mem_nhdsWithin x)
      (eventually_all.2 (eventually_smul_mem_extChartAt_source hsm hx))
  obtain ⟨N, hN, hNe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨U, hUN, hU, hcU, j, hj, hjl⟩ := hg.exists_isOpenEmbedding hN
  let S := U ∩ {v | 0 ≤ ℓ v ∧ ∀ a : G, chartAction I x a v = v}
  have hS : ∀ v ∈ S, v ∈ (extChartAt I x).target ∧
      ∀ a : G, a • (extChartAt I x).symm v ∈ (extChartAt I x).source :=
    fun v hv => hNe ⟨hUN hv.1, hv.2.1⟩
  -- the chart is a homeomorphism of an open part of `M^G` onto the fixed points in the chart
  let O : Set (fixedPoints G M) :=
    Subtype.val ⁻¹' ((extChartAt I x).source ∩ extChartAt I x ⁻¹' U)
  have hO : IsOpen O := ((continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) hU).preimage continuous_subtype_val
  have hOS : ∀ y : O, extChartAt I x (y : fixedPoints G M) ∈ S := fun y =>
    ⟨y.2.2, hr _ (mem_range_self _), fun a => by
      rw [chartAction, (extChartAt I x).left_inv y.2.1, y.1.2 a]⟩
  have hSF : ∀ v : S, (extChartAt I x).symm v ∈ fixedPoints G M := fun v (a : G) => by
    refine (extChartAt I x).injOn ((hS v v.2).2 a)
      ((extChartAt I x).map_target (hS v v.2).1) ?_
    rw [(extChartAt I x).right_inv (hS v v.2).1]
    exact v.2.2.2 a
  let e : O ≃ₜ S :=
    { toFun := fun y => ⟨extChartAt I x (y : fixedPoints G M), hOS y⟩
      invFun := fun v => ⟨⟨(extChartAt I x).symm v, hSF v⟩,
        (extChartAt I x).map_target (hS v v.2).1, by
          rw [mem_preimage, (extChartAt I x).right_inv (hS v v.2).1]
          exact v.2.1⟩
      left_inv := fun y => Subtype.ext (Subtype.ext ((extChartAt I x).left_inv y.2.1))
      right_inv := fun v => Subtype.ext ((extChartAt I x).right_inv (hS v v.2).1)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuousOn_extChartAt x).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuousOn_extChartAt_symm x).comp_continuous continuous_subtype_val
          fun v => (hS v v.2).1 }
  refine ⟨LinearMap.range (HalfSpaceGerm.projection ℓ (extChartAt I x x)
    (chartAction I x)).toLinearMap, O, hO, ⟨mem_extChartAt_source x, hcU⟩, fun y hy => ?_,
    fun v => ⟨_, ⟨v, rfl⟩, hg.apply_projection v⟩, j ∘ e, hj.comp e.isOpenEmbedding,
    fun y => hjl (e y)⟩
  exact extChartAt_source I x ▸ hy.1

omit hsm hx in
/-- The boundary points of a manifold modelled on a half-space `0 ≤ ℓ` are detected by `ℓ` in every
chart. -/
theorem isBoundaryPoint_iff_apply_eq_zero [IsManifold I 1 M] {ℓ : E →L[ℝ] ℝ} (hl : ℓ ≠ 0)
    (hI : range I = {v | 0 ≤ ℓ v}) {x y : M} (hy : y ∈ (chartAt H x).source) :
    I.IsBoundaryPoint y ↔ ℓ (extChartAt I x y) = 0 := by
  have hyt : extChartAt I x y ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source (by rwa [extChartAt_source])
  have hy0 : 0 ≤ ℓ (extChartAt I x y) := by
    have : extChartAt I x y ∈ range I := mem_range_self _
    rwa [hI] at this
  have hint : interior {v | 0 ≤ ℓ v} = {v | 0 < ℓ v} := by
    have := (ℓ.isOpenMap_of_ne_zero hl).preimage_interior_eq_interior_preimage ℓ.continuous (Ici 0)
    rw [interior_Ici] at this
    exact this.symm
  rw [← not_iff_not, ← I.isInteriorPoint_iff_not_isBoundaryPoint,
    I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H x) hy]
  change extChartAt I x y ∈ interior (extChartAt I x).target ↔ _
  refine ⟨fun h h0 => ?_, fun h => ?_⟩
  · have h1 := interior_mono (extChartAt_target_subset_range x) h
    rw [hI, hint, mem_ofPred_eq, h0] at h1
    exact lt_irrefl _ h1
  · have h1 : extChartAt I x y ∈ interior (range I) := by
      rw [hI, hint]
      exact lt_of_le_of_ne hy0 (Ne.symm h)
    have h2 := extChartAt_target_mem_nhdsWithin_of_mem hyt
    rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 h1)] at h2
    exact mem_interior_iff_mem_nhds.2 h2

/-- **The fixed point set near a boundary point.** Let a finite group `G` act by `C¹` maps on a
manifold `M` modelled on the half-space `0 ≤ ℓ`, and let `x ∈ ∂M` be fixed by `G`. Then `x` has an
open neighbourhood `O` in `M^G` with an open embedding into a half-space `EuclideanHalfSpace (k+1)`,
under which the points of `∂M` in `O` are those of the boundary hyperplane. -/
theorem exists_fixedPoints_chart_of_isBoundaryPoint [Finite G] [FiniteDimensional ℝ E]
    [IsManifold I 1 M] {ℓ : E →L[ℝ] ℝ} (hl : ℓ ≠ 0) (hI : range I = {v | 0 ≤ ℓ v})
    (hxb : I.IsBoundaryPoint x) :
    ∃ (k : ℕ) (O : Set (fixedPoints G M)), IsOpen O ∧ ⟨x, hx⟩ ∈ O ∧
      ∃ j : O → EuclideanHalfSpace (k + 1), IsOpenEmbedding j ∧
        ∀ y : O, I.IsBoundaryPoint (y : fixedPoints G M).1 ↔ (j y).1 0 = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W, O, hO, hxO, hOs, hW, j, hj, hjl⟩ := exists_fixedPoints_isOpenEmbedding hsm hx
    ((isBoundaryPoint_iff_apply_eq_zero hl hI (mem_chart_source H x)).1 hxb) (by rw [hI])
    (fun v hv => by rwa [hI] at hv)
  have hl' : ℓ.toLinearMap ∘ₗ W.subtype ≠ 0 := fun h => hl (ContinuousLinearMap.ext fun v => by
    obtain ⟨w, hw, hwv⟩ := hW v
    rw [← hwv]
    exact LinearMap.congr_fun h ⟨w, hw⟩)
  obtain ⟨k, e, he⟩ := exists_continuousLinearEquiv_apply_zero hl'
  let e' : {w : W | 0 ≤ ℓ w} ≃ₜ EuclideanHalfSpace (k + 1) :=
    e.toHomeomorph.subtype fun w => by
      change 0 ≤ ℓ w ↔ 0 ≤ e w 0
      rw [he]
      rfl
  refine ⟨k, O, hO, hxO, e' ∘ j, e'.isOpenEmbedding.comp hj, fun y => ?_⟩
  rw [isBoundaryPoint_iff_apply_eq_zero hl hI (hOs _ y.2), ← hjl]
  exact (he (j y).1).symm ▸ Iff.rfl

/-- **The fixed point set near an interior point** is locally Euclidean. -/
theorem exists_isLocallyEuclideanAt_of_isInteriorPoint [Finite G] [FiniteDimensional ℝ E]
    (hxi : I.IsInteriorPoint x) : ∃ m, IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) m := by
  have := FiniteDimensional.completeSpace ℝ E
  have hu : {v : E | 0 ≤ (0 : E →L[ℝ] ℝ) v} = univ :=
    eq_univ_of_forall fun _ => le_refl (0 : ℝ)
  obtain ⟨W, O, hO, hxO, -, -, j, hj, -⟩ := exists_fixedPoints_isOpenEmbedding hsm hx
    (ℓ := 0) rfl (by rw [hu, nhdsWithin_univ, nhdsWithin_eq_nhds.2
      (mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x)
        (I.isInteriorPoint_iff.1 hxi)))])
    (fun _ _ => le_refl (0 : ℝ))
  let e : {w : W | 0 ≤ (0 : E →L[ℝ] ℝ) w} ≃ₜ W :=
    (Homeomorph.setCongr (eq_univ_of_forall fun _ => le_refl (0 : ℝ))).trans (Homeomorph.Set.univ W)
  have h1 := isLocallyEuclideanAt_finiteDimensional (e (j ⟨_, hxO⟩))
  exact ⟨_, (h1.of_map (e.isOpenEmbedding.comp hj)).map hO.isOpenEmbedding_subtypeVal⟩

end TopComb
