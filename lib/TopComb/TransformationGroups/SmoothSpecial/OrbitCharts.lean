module

public import TopComb.TransformationGroups.SmoothSpecial.OrbitMap
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth structures on orbit spaces

Let `φ : M → X` be an orbit map of a smooth `G`-manifold. An **orbit chart** is a chart of `X` with
values in a model with corners that identifies the smooth functions on `X` (the functions whose
composites with `φ` are smooth) with the smooth functions of the model. If `X` is covered by orbit
charts, then `X` has a unique structure of a smooth manifold for which `φ` is a smooth orbit map.
This is the principle behind the statement that the orbit space of a special `G`-manifold is a
smooth manifold with boundary (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Section VI.6, p. 327).

* `TopComb.IsOrbitSpaceChart`: orbit charts;
* `TopComb.exists_isSmoothOrbitMap_of_isOrbitChart`: the smooth structure;
* `TopComb.IsSmoothOrbitMap.contMDiff_of_comp_eq`: its uniqueness.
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
/-- **Orbit charts.** A chart `e` of `X` with values in the model `HX` such that `e ∘ φ` is smooth
and such that a function `f` on an open set `U ⊆ X` in the domain of `e` for which `f ∘ φ` is smooth
is a smooth function in the chart. -/
structure IsOrbitSpaceChart (φ : M → X) (e : OpenPartialHomeomorph X HX) : Prop where
  smooth : ContMDiffOn IM 𝓘(ℝ, EX) ∞ (IX ∘ e ∘ φ) (φ ⁻¹' e.source)
  smooth_symm : ∀ U : Set X, IsOpen U → ∀ f : X → ℝ,
    ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ (f ∘ φ) (φ ⁻¹' U) →
      ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

/-- **The smooth structure of an orbit space covered by orbit charts.** -/
theorem exists_isSmoothOrbitMap_of_isOrbitChart [FiniteDimensional ℝ EX] {φ : M → X}
    (hφ : IsOrbitMap G φ)
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X HX, x ∈ e.source ∧ IsOrbitSpaceChart IM IX φ e) :
    ∃ _ : ChartedSpace HX X, IsManifold IX ∞ X ∧ IsSmoothOrbitMap G IM IX φ := by
  choose c hc hcφ using h
  let cs : ChartedSpace HX X :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := mem_range_self }
  have hsymm : ∀ (x : X) (U : Set X), IsOpen U → ∀ f : X → EX,
      ContMDiffOn IM 𝓘(ℝ, EX) ∞ (f ∘ φ) (φ ⁻¹' U) →
        ContMDiffOn IX 𝓘(ℝ, EX) ∞ (f ∘ (c x).symm) ((c x).target ∩ (c x).symm ⁻¹' U) := by
    intro x U hU f hf
    rw [contMDiffOn_iff_forall_dual] at hf ⊢
    exact fun l ↦ (hcφ x).smooth_symm U hU (l ∘ f) (hf l)
  have hman : IsManifold IX ∞ X := by
    refine isManifold_of_contDiffOn IX ∞ X ?_
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    rw [← contMDiffOn_iff_contDiffOn]
    refine (hsymm x _ (c x').open_source (IX ∘ c x') (hcφ x').smooth).comp
      (IX.contMDiffOn_symm.mono inter_subset_right) ?_
    rintro z ⟨hz, -⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source] at hz
    exact hz
  refine ⟨cs, hman, { hφ with smooth_iff := fun U hU f ↦ ⟨fun hf p hp ↦ ?_, fun hf x hx ↦ ?_⟩ }⟩
  · -- In the chart `c` at `φ(p)`, `f ∘ φ = (f ∘ c⁻¹) ∘ (c ∘ φ)`.
    let e := c (φ p)
    have h1 : ContMDiffOn IM IX ∞ (e ∘ φ) (φ ⁻¹' e.source) := by
      refine (IX.contMDiffOn_symm.comp (hcφ (φ p)).smooth fun q _ ↦ mem_range_self _).congr
        fun q _ ↦ ?_
      exact (IX.left_inv _).symm
    have h2 : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
      hf.comp ((contMDiffOn_chart_symm (I := IX) (x := φ p)).mono inter_subset_left)
        inter_subset_right
    have h3 : ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ ((f ∘ e.symm) ∘ (e ∘ φ)) (φ ⁻¹' (U ∩ e.source)) := by
      refine h2.comp (h1.mono fun q hq ↦ hq.2) fun q hq ↦ ⟨e.map_source hq.2, ?_⟩
      change e.symm (e (φ q)) ∈ U
      rw [e.left_inv hq.2]
      exact hq.1
    refine ((h3 p ⟨hp, hc (φ p)⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (hφ.continuous.continuousAt.preimage_mem_nhds
        ((hU.inter e.open_source).mem_nhds ⟨hp, hc (φ p)⟩)))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (hφ.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hc (φ p))))]
        with q hq
      exact congrArg f (e.left_inv hq).symm
    · exact congrArg f (e.left_inv (hc (φ p))).symm
  · let e := c x
    have h1 := (hcφ x).smooth_symm U hU f hf
    have h2 : ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ ((f ∘ e.symm) ∘ e) (U ∩ e.source) := by
      refine h1.comp ((contMDiffOn_chart (I := IX) (x := x)).mono inter_subset_right)
        fun q hq ↦ ⟨e.map_source hq.2, ?_⟩
      change e.symm (e q) ∈ U
      rw [e.left_inv hq.2]
      exact hq.1
    refine ((h2 x ⟨hx, hc x⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((hU.inter e.open_source).mem_nhds ⟨hx, hc x⟩))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds (hc x))] with q hq
      exact congrArg f (e.left_inv hq).symm
    · exact congrArg f (e.left_inv (hc x)).symm

/-- **Uniqueness of the smooth structure of an orbit space.** Let `φ : M → X` and `φ' : M → X'` be
smooth orbit maps. A map `j : X → X'` with `j ∘ φ = φ'` is smooth. -/
theorem IsSmoothOrbitMap.contMDiff_of_comp_eq [ChartedSpace HX X] {φ : M → X}
    (hφ : IsSmoothOrbitMap G IM IX φ)
    {EX' : Type*} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX']
    {HX' : Type*} [TopologicalSpace HX'] {IX' : ModelWithCorners ℝ EX' HX'}
    {X' : Type*} [TopologicalSpace X'] [ChartedSpace HX' X'] [IsManifold IX' ∞ X'] {φ' : M → X'}
    (hφ' : IsSmoothOrbitMap G IM IX' φ') {j : X → X'} (hj : ∀ p, j (φ p) = φ' p) :
    ContMDiff IX IX' ∞ j := by
  have hjc : Continuous j := by
    refine hφ.isOpenQuotientMap.isQuotientMap.continuous_iff.2 ?_
    rw [show j ∘ φ = φ' from funext hj]
    exact hφ'.continuous
  intro x
  have hU : IsOpen (extChartAt IX' (j x)).source := isOpen_extChartAt_source (j x)
  have h1 : ContMDiffOn IX 𝓘(ℝ, EX') ∞ (extChartAt IX' (j x) ∘ j)
      (j ⁻¹' (extChartAt IX' (j x)).source) := by
    refine (hφ.contMDiffOn_iff_comp (hU.preimage hjc)).2 ?_
    have h2 := (hφ'.contMDiffOn_iff_comp (f := extChartAt IX' (j x)) hU).1 (by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt)
    have h3 : j ∘ φ = φ' := funext hj
    rw [comp_assoc, h3, ← preimage_comp, h3]
    exact h2
  have h2 := (contMDiffOn_extChartAt_symm (I := IX') (n := ∞) (j x)).comp h1 fun q hq ↦
    (extChartAt IX' (j x)).map_source hq
  refine (h2.congr fun q hq ↦ ?_).contMDiffAt ((hU.preimage hjc).mem_nhds
    (mem_extChartAt_source (j x)))
  exact ((extChartAt IX' (j x)).left_inv hq).symm

end TopComb
