module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
public import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
public import TopComb.TransformationGroups.SmoothActions.TwistedManifold

/-!
# Representations of a closed subgroup along smooth maps into the group

Let `H` be a closed subgroup of a Lie group `G` and `V` a finite-dimensional representation of `H`.

* `extendedRep H V`: the map `G → End(V)` which is the representation on `H` and zero elsewhere;
* `contMDiffWithinAt_extendedRep`: if a smooth map `σ` from a set in a manifold to `G` takes values
  in `H`, then the linear map given by the action of `σ(y)` on `V` depends smoothly on `y`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Manifold Module TauCeti

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] (H : Subgroup G) (V : Type*) [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction H V] [SMulCommClass H ℝ V]

open scoped Classical in
/-- The map `G → End(V)` which is the representation on the subgroup `H` and zero elsewhere. -/
def extendedRep (g : G) : V →L[ℝ] V :=
  if h : g ∈ H then LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ V (⟨g, h⟩ : H))
  else 0

variable {H V}

theorem extendedRep_apply {g : G} (h : g ∈ H) (v : V) :
    extendedRep H V g v = (⟨g, h⟩ : H) • v := by
  rw [extendedRep, dite_eq_left h]
  rfl

@[simp]
theorem extendedRep_coe (h : H) (v : V) : extendedRep H V (h : G) v = h • v :=
  extendedRep_apply h.2 v

@[simp]
theorem extendedRep_one (v : V) : extendedRep H V (1 : G) v = v :=
  (extendedRep_coe (1 : H) v).trans (one_smul H v)

theorem extendedRep_mul {g g' : G} (h : g ∈ H) (h' : g' ∈ H) (v : V) :
    extendedRep H V (g * g') v = extendedRep H V g (extendedRep H V g' v) := by
  rw [extendedRep_apply h', extendedRep_apply h, extendedRep_apply (H.mul_mem h h'), smul_smul]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG) [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G] [T2Space G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- Let `σ` be a smooth map from a set in a manifold to the Lie group `G` with values in the closed
subgroup `H`. The action of `σ(y)` on the representation `V` of `H` depends smoothly on `y`. -/
theorem contMDiffWithinAt_extendedRep [ContinuousSMul H V] (hH : IsClosed (H : Set G)) {σ : N → G}
    {s : Set N} {y : N} (hy : y ∈ s) (hσ : ContMDiffWithinAt J I ∞ σ s y) (hs : ∀ z ∈ s, σ z ∈ H) :
    ContMDiffWithinAt J 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z ↦ extendedRep H V (σ z)) s y := by
  let _ := subgroupChartedSpace I hH
  have := lieGroup_subgroupChartedSpace I hH
  have hV : ContMDiffSMul 𝓘(ℝ, SubgroupModelSpace I H) 𝓘(ℝ, V) ∞ H V :=
    isSmoothSubgroupAction_linear I hH V
  have hi : IsSmoothEmbedding 𝓘(ℝ, SubgroupModelSpace I H) I ∞ (fun k : H ↦ (k : G)) :=
    (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH).isSmoothEmbedding_subtypeVal
  obtain ⟨W, hW, hyW, r, hr, hrf⟩ :=
    (hi.isImmersion.isImmersionAt ⟨σ y, hs y hy⟩).exists_contMDiffOn_retraction hi.isEmbedding
  refine contMDiffWithinAt_clm_apply.2 fun v ↦ ?_
  have h1 : ContMDiffWithinAt J 𝓘(ℝ, SubgroupModelSpace I H) ∞ (r ∘ σ) s y :=
    (hr.contMDiffAt (hW.mem_nhds hyW)).comp_contMDiffWithinAt y hσ
  have h2 : ContMDiffWithinAt J 𝓘(ℝ, V) ∞ (fun z ↦ r (σ z) • v) s y :=
    h1.smul contMDiffWithinAt_const
  refine h2.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [hσ.continuousWithinAt.preimage_mem_nhdsWithin (hW.mem_nhds hyW),
    self_mem_nhdsWithin] with z hz hzs
  rw [extendedRep_apply (hs z hzs)]
  exact congrArg (· • v) (hrf ⟨σ z, hs z hzs⟩ hz).symm

end TopComb
