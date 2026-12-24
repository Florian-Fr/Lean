module

public import TopComb.TransformationGroups.SmoothKnots.ModelOrbitMap

/-!
# Smooth structures on orbit spaces with prescribed charts along a subset

Let `φ : M → X` be an orbit map and `Z ⊆ X` a closed subset. Charts of `X` that identify, off `Z`,
the functions with smooth composite `f ∘ φ` with the smooth functions of the model, and that are
compatible with each other at the points of `Z`, define a smooth structure on `X` for which `φ` is
an orbit map that is smooth off `Z`. In this way G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 334, defines the differentiable structure of `M/G`
for an `O(n)`-knot manifold `M`.

* `TopComb.IsOrbitSpaceChartOff`: the condition on the charts off `Z`;
* `TopComb.exists_isSmoothOrbitMapOff_of_charts`: the smooth structure.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X]

variable (IM IX) in
/-- **Orbit charts off a subset `Z`.** A chart `e` of `X` such that `e ∘ φ` is smooth off `φ⁻¹(Z)`,
and such that a function `f` on an open set `U ⊆ X - Z` for which `f ∘ φ` is smooth is a smooth
function in the chart. -/
structure IsOrbitSpaceChartOff (Z : Set X) (φ : M → X) (e : OpenPartialHomeomorph X HX) : Prop where
  smooth : ContMDiffOn IM 𝓘(ℝ, EX) ∞ (IX ∘ e ∘ φ) (φ ⁻¹' (e.source \ Z))
  smooth_symm : ∀ U : Set X, IsOpen U → Disjoint U Z → ∀ f : X → ℝ,
    ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ (f ∘ φ) (φ ⁻¹' U) →
      ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

/-- An orbit chart, restricted to an open set, is an orbit chart off `Z`. -/
theorem IsOrbitSpaceChart.restr_off {φ : M → X} {e : OpenPartialHomeomorph X HX}
    (h : IsOrbitSpaceChart IM IX φ e) (Z : Set X) {O : Set X} (hO : IsOpen O) :
    IsOrbitSpaceChartOff IM IX Z φ (e.restrOpen O hO) := by
  refine ⟨h.smooth.mono fun p hp ↦ hp.1.1, fun U hU _ f hf ↦ ?_⟩
  exact (h.smooth_symm U hU f hf).mono fun z hz ↦ ⟨hz.1.1, hz.2⟩

/-- **The smooth structure defined by charts that are orbit charts off `Z`** and are compatible at
the points of `Z`. -/
theorem exists_isSmoothOrbitMapOff_of_charts [FiniteDimensional ℝ EX] {φ : M → X}
    (hφ : IsOrbitMap G φ) {Z : Set X} (hZ : IsClosed Z) {ι : Type*}
    {c : ι → OpenPartialHomeomorph X HX} (hcov : ∀ x, ∃ i, x ∈ (c i).source)
    (hc : ∀ i, IsOrbitSpaceChartOff IM IX Z φ (c i))
    (hcomp : ∀ i j, ∀ x ∈ Z, x ∈ (c i).source → x ∈ (c j).source →
      ContMDiffAt IX 𝓘(ℝ, EX) ∞ (IX ∘ c j ∘ (c i).symm) (c i x)) :
    ∃ cs : ChartedSpace HX X, IsManifold IX ∞ X ∧ IsSmoothOrbitMapOff G IM IX Z φ ∧
      ∀ i, c i ∈ cs.atlas := by
  choose a ha using hcov
  let cs : ChartedSpace HX X :=
    { atlas := range c
      chartAt := fun x ↦ c (a x)
      mem_chart_source := ha
      chart_mem_atlas := fun x ↦ mem_range_self _ }
  have hsymm : ∀ (i : ι) (U : Set X), IsOpen U → Disjoint U Z → ∀ f : X → EX,
      ContMDiffOn IM 𝓘(ℝ, EX) ∞ (f ∘ φ) (φ ⁻¹' U) →
        ContMDiffOn IX 𝓘(ℝ, EX) ∞ (f ∘ (c i).symm) ((c i).target ∩ (c i).symm ⁻¹' U) := by
    intro i U hU hUZ f hf
    rw [contMDiffOn_iff_forall_dual] at hf ⊢
    exact fun l ↦ (hc i).smooth_symm U hU hUZ (l ∘ f) (hf l)
  have hman : IsManifold IX ∞ X := by
    refine isManifold_of_contDiffOn IX ∞ X ?_
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn IX 𝓘(ℝ, EX) ∞ (IX ∘ c j ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' (c j).source) := by
      rintro z ⟨hz, hz'⟩
      refine ContMDiffAt.contMDiffWithinAt ?_
      by_cases hzZ : (c i).symm z ∈ Z
      · have h2 := hcomp i j _ hzZ ((c i).map_target hz) hz'
        rwa [(c i).right_inv hz] at h2
      · have hO : IsOpen ((c j).source \ Z) := (c j).open_source.sdiff hZ
        exact (hsymm i _ hO disjoint_sdiff_left (IX ∘ c j) (hc j).smooth).contMDiffAt
          (((c i).isOpen_inter_preimage_symm hO).mem_nhds ⟨hz, hz', hzZ⟩)
    refine h1.comp (IX.contMDiffOn_symm.mono inter_subset_right) ?_
    rintro z ⟨hz, -⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source] at hz
    exact hz
  refine ⟨cs, hman, { hφ with
    smooth_iff := fun U hU hUZ f ↦ ⟨fun hf p hp ↦ ?_, fun hf x hx ↦ ?_⟩ }, mem_range_self⟩
  · let e := c (a (φ p))
    have hO : IsOpen (e.source \ Z) := e.open_source.sdiff hZ
    have h1 : ContMDiffOn IM IX ∞ (e ∘ φ) (φ ⁻¹' (e.source \ Z)) := by
      refine (IX.contMDiffOn_symm.comp (hc (a (φ p))).smooth fun q _ ↦ mem_range_self _).congr
        fun q _ ↦ ?_
      exact (IX.left_inv _).symm
    have h2 : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
      hf.comp ((contMDiffOn_chart_symm (I := IX) (x := φ p)).mono inter_subset_left)
        inter_subset_right
    have h3 : ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ ((f ∘ e.symm) ∘ (e ∘ φ)) (φ ⁻¹' (U ∩ e.source)) := by
      refine h2.comp (h1.mono fun q hq ↦ ⟨hq.2, disjoint_left.1 hUZ hq.1⟩)
        fun q hq ↦ ⟨e.map_source hq.2, ?_⟩
      change e.symm (e (φ q)) ∈ U
      rw [e.left_inv hq.2]
      exact hq.1
    have hn : φ ⁻¹' (U ∩ e.source) ∈ 𝓝 p := hφ.continuous.continuousAt.preimage_mem_nhds
      ((hU.inter e.open_source).mem_nhds ⟨hp, ha (φ p)⟩)
    refine ((h3.contMDiffAt hn).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hn] with q hq
    exact congrArg f (e.left_inv hq.2).symm
  · let e := c (a x)
    have h1 := (hc (a x)).smooth_symm U hU hUZ f hf
    have h2 : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ ((f ∘ e.symm) ∘ e) (U ∩ e.source) := by
      refine h1.comp ((contMDiffOn_chart (I := IX) (x := x)).mono inter_subset_right)
        fun q hq ↦ ⟨e.map_source hq.2, ?_⟩
      change e.symm (e q) ∈ U
      rw [e.left_inv hq.2]
      exact hq.1
    have hn : U ∩ e.source ∈ 𝓝 x := (hU.inter e.open_source).mem_nhds ⟨hx, ha x⟩
    refine ((h2.contMDiffAt hn).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hn] with q hq
    exact congrArg f (e.left_inv hq.2).symm

end TopComb
