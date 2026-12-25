module

public import TopComb.Index.RegularDomain.Param
public import TopComb.Manifold.WithBoundary

/-!
# The smooth structure of a regular domain

Let `h` be a smooth function on a smooth manifold `X` with boundary such that `{h ≥ 0}` has
coordinates as in `TopComb.DomainParam` near each of its points. Then `{h ≥ 0}` is a smooth manifold
with boundary `{h = 0}`, embedded in `X`. It may touch the boundary of `X`.

* `TopComb.IsRegularDomain`: the condition on `h`;
* `TopComb.IsRegularDomain.exists_chartedSpace`: the smooth structure; its charts are restrictions
  of smooth maps on open subsets of `X`;
* `TopComb.IsDomainStructure.injective_mfderiv`, `TopComb.IsDomainStructure.contMDiff_iff`: the
  inclusion is an immersion, and a map to `{h ≥ 0}` is smooth if and only if it is smooth as a map
  to `X`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module

open scoped ContDiff Manifold

namespace TopComb

open Whitney

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

variable (m) in
/-- **Regular domains.** The function `h` is smooth, and `{h ≥ 0}` has coordinates near each of its
points. -/
structure IsRegularDomain (h : X → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ h
  exists_param : ∀ x, 0 ≤ h x → ∃ θ : DomainParam (m := m) h, x ∈ θ.nhd

namespace DomainParam

variable {h : X → ℝ} (θ : DomainParam (m := m) h)

/-- The coordinates `(t, y)` of the points of the model half-space. -/
def modelCoord (w : EuclideanHalfSpace (m + 1)) : ℝ × EuclideanSpace ℝ (Fin m) :=
  splitFirst m ((𝓡∂ (m + 1)) w)

theorem modelCoord_mem (w : EuclideanHalfSpace (m + 1)) :
    modelCoord w ∈ halfSpace (EuclideanSpace ℝ (Fin m)) := splitFirst_nonneg w

theorem continuous_modelCoord : Continuous (modelCoord (m := m)) :=
  contMDiff_splitFirst.continuous

open Classical in
/-- The parametrization as a map from the model half-space to `{h ≥ 0}`. The point `x₀` is the value
outside of the domain of definition. -/
def domainInv (x₀ : {x // 0 ≤ h x}) (w : EuclideanHalfSpace (m + 1)) : {x // 0 ≤ h x} :=
  if hw : 0 ≤ h (θ.toFun (modelCoord w)) then ⟨θ.toFun (modelCoord w), hw⟩ else x₀

theorem coe_domainInv (x₀ : {x // 0 ≤ h x}) {w : EuclideanHalfSpace (m + 1)}
    (hw : modelCoord w ∈ θ.dom) : (θ.domainInv x₀ w : X) = θ.toFun (modelCoord w) := by
  rw [domainInv, dite_eq_left (θ.map_mem _ ⟨modelCoord_mem w, hw⟩).2.1]

theorem modelCoord_halfSpacePoint {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : 0 ≤ p.1) :
    modelCoord (halfSpacePoint p) = p := splitFirst_halfSpacePoint hp

/-- **The chart of `{h ≥ 0}`** given by a parametrization. The point `x₀` plays no role. -/
def domainChart (x₀ : {x // 0 ≤ h x}) :
    OpenPartialHomeomorph {x // 0 ≤ h x} (EuclideanHalfSpace (m + 1)) where
  toFun z := halfSpacePoint (θ.invFun z)
  invFun := θ.domainInv x₀
  source := {z | (z : X) ∈ θ.nhd}
  target := {w | modelCoord w ∈ θ.dom}
  map_source' z hz := by
    have h1 := (θ.inv_mem z hz z.2).1
    rw [mem_ofPred_eq, modelCoord_halfSpacePoint h1.1]
    exact h1.2
  map_target' w hw := by
    rw [mem_ofPred_eq, θ.coe_domainInv x₀ hw]
    exact (θ.map_mem _ ⟨modelCoord_mem w, hw⟩).1
  left_inv' z hz := by
    obtain ⟨h1, h2⟩ := θ.inv_mem z hz z.2
    have h3 := modelCoord_halfSpacePoint h1.1
    refine Subtype.ext ?_
    rw [θ.coe_domainInv x₀ (by rw [h3]; exact h1.2), h3, h2]
  right_inv' w hw := by
    rw [θ.coe_domainInv x₀ hw, (θ.map_mem _ ⟨modelCoord_mem w, hw⟩).2.2]
    exact halfSpacePoint_splitFirst w
  open_source := θ.isOpen_nhd.preimage continuous_subtype_val
  open_target := θ.isOpen_dom.preimage continuous_modelCoord
  continuousOn_toFun := continuous_halfSpacePoint.comp_continuousOn
    (θ.smooth_invFun.continuousOn.comp continuous_subtype_val.continuousOn fun _ hz => hz)
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal (t := {x | 0 ≤ h x})).continuousOn_iff.2 ?_
    exact (θ.smooth_toFun.continuousOn.comp continuous_modelCoord.continuousOn
      fun w hw => ⟨modelCoord_mem w, hw⟩).congr fun w hw => θ.coe_domainInv x₀ hw

/-- The chart is the restriction of a smooth map. -/
theorem model_domainChart (x₀ : {x // 0 ≤ h x}) {z : {x // 0 ≤ h x}} (hz : (z : X) ∈ θ.nhd) :
    (𝓡∂ (m + 1)) (θ.domainChart x₀ z) = (splitFirst m).symm (θ.invFun z) :=
  coe_halfSpacePoint (θ.inv_mem z hz z.2).1.1

theorem smooth_symm (x₀ : {x // 0 ≤ h x}) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Subtype.val ∘ (θ.domainChart x₀).symm)
      (θ.domainChart x₀).target :=
  (θ.smooth_toFun.comp contMDiff_splitFirst.contMDiffOn
    fun w hw => ⟨modelCoord_mem w, hw⟩).congr fun _ hw => θ.coe_domainInv x₀ hw

theorem smooth_extension :
    ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      ((splitFirst m).symm ∘ θ.invFun) θ.nhd :=
  (splitFirst m).symm.contDiff.contMDiff.comp_contMDiffOn θ.smooth_invFun

/-- The first coordinate of the chart vanishes exactly at the zeros of `h`. -/
theorem domainChart_zero_iff (x₀ : {x // 0 ≤ h x}) {z : {x // 0 ≤ h x}} (hz : (z : X) ∈ θ.nhd) :
    (θ.domainChart x₀ z).1 0 = 0 ↔ h z = 0 := by
  obtain ⟨h1, h2⟩ := θ.inv_mem z hz z.2
  have h3 : (θ.domainChart x₀ z).1 0 = (θ.invFun z).1 := by
    have h4 := congrArg (fun v => v 0) (θ.model_domainChart x₀ hz)
    simpa using h4
  rw [h3]
  rcases θ.coordinate with hc | hc
  · rw [← hc _ h1, h2]
  · have h4 := hc _ h1
    rw [h2] at h4
    exact iff_of_false h4.1.ne' h4.2.ne'

end DomainParam

variable (m) in
/-- **Smooth structures of domains.** The inclusion of `{h ≥ 0}` in `X` is smooth, the charts of
`{h ≥ 0}` are restrictions of smooth maps on open subsets of `X`, and the boundary is `{h = 0}`. -/
structure IsDomainStructure (h : X → ℝ)
    [ChartedSpace (EuclideanHalfSpace (m + 1)) {x // 0 ≤ h x}] : Prop where
  isManifold : IsManifold (𝓡∂ (m + 1)) ∞ {x // 0 ≤ h x}
  contMDiff_val : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Subtype.val : {x // 0 ≤ h x} → X)
  exists_extension : ∀ y : {x // 0 ≤ h x}, ∃ (W : Set X) (e : X → EuclideanSpace ℝ (Fin (m + 1))),
    IsOpen W ∧ (y : X) ∈ W ∧ ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ e W ∧
      ∀ z : {x // 0 ≤ h x}, (z : X) ∈ W → extChartAt (𝓡∂ (m + 1)) y z = e z
  boundary_eq : (𝓡∂ (m + 1)).boundary {x // 0 ≤ h x} = {z : {x // 0 ≤ h x} | h z = 0}

/-- **The smooth structure of a regular domain.** -/
theorem IsRegularDomain.exists_chartedSpace {h : X → ℝ} (hh : IsRegularDomain m h) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (m + 1)) {x // 0 ≤ h x},
      IsDomainStructure m h := by
  choose θ hθ using fun z : {x // 0 ≤ h x} => hh.exists_param z z.2
  let cs : ChartedSpace (EuclideanHalfSpace (m + 1)) {x // 0 ≤ h x} :=
    { atlas := range fun z => (θ z).domainChart z
      chartAt := fun z => (θ z).domainChart z
      mem_chart_source := hθ
      chart_mem_atlas := mem_range_self }
  have hman : IsManifold (𝓡∂ (m + 1)) ∞ {x // 0 ≤ h x} := by
    refine isManifold_of_contDiffOn (𝓡∂ (m + 1)) ∞ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    have h1 : ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (((splitFirst m).symm ∘ (θ x').invFun) ∘ (Subtype.val ∘ ((θ x).domainChart x).symm))
        (((θ x).domainChart x).target ∩
          ((θ x).domainChart x).symm ⁻¹' ((θ x').domainChart x').source) :=
      (θ x').smooth_extension.comp (((θ x).smooth_symm x).mono inter_subset_left)
        fun _ hz => hz.2
    refine (contMDiffOn_iff_contDiffOn.1 (h1.comp
      ((𝓡∂ (m + 1)).contMDiffOn_symm.mono inter_subset_right) fun v hv => hv.1)).congr ?_
    intro v hv
    exact (θ x').model_domainChart x' hv.1.2
  refine ⟨cs, hman, fun y => ?_, fun y => ?_, ?_⟩
  · have h1 : ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
        ((Subtype.val ∘ ((θ y).domainChart y).symm) ∘ (θ y).domainChart y)
        ((θ y).domainChart y).source :=
      ((θ y).smooth_symm y).comp (contMDiffOn_chart (I := 𝓡∂ (m + 1)) (x := y))
        fun z hz => ((θ y).domainChart y).map_source hz
    exact (h1.congr fun z hz => congrArg Subtype.val
      (((θ y).domainChart y).left_inv hz).symm).contMDiffAt
      (((θ y).domainChart y).open_source.mem_nhds (hθ y))
  · exact ⟨(θ y).nhd, (splitFirst m).symm ∘ (θ y).invFun,
      (θ y).isOpen_nhd, hθ y, (θ y).smooth_extension, fun z hz =>
      (θ y).model_domainChart y hz⟩
  · ext z
    exact (isBoundaryPoint_iff_of_chart ((θ z).domainChart z) (hθ z)).trans
      ((θ z).domainChart_zero_iff z (hθ z))

namespace IsDomainStructure

variable {h : X → ℝ} [ChartedSpace (EuclideanHalfSpace (m + 1)) {x // 0 ≤ h x}]
  (hs : IsDomainStructure m h)

include hs

/-- The inclusion of the domain is an immersion. -/
theorem injective_mfderiv (y : {x // 0 ≤ h x}) :
    Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (Subtype.val : {x // 0 ≤ h x} → X) y) := by
  have := hs.isManifold
  have : IsManifold (𝓡∂ (m + 1)) 1 {x // 0 ≤ h x} := .of_le (n := ∞) (by simp)
  obtain ⟨W, e, hW, hy, he, hez⟩ := hs.exists_extension y
  have h1 := ((he.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((hs.contMDiff_val y).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : extChartAt (𝓡∂ (m + 1)) y =ᶠ[𝓝 y] e ∘ Subtype.val :=
    Filter.mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds hy) hez
  have h3 := (h1.congr_of_eventuallyEq h2).mfderiv
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ (m + 1))
    (mem_extChartAt_source (I := 𝓡∂ (m + 1)) y)
  intro v w hvw
  refine L.injective ?_
  have h4 : ∀ u, L u = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) e y
      (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (Subtype.val : {x // 0 ≤ h x} → X) y u) := fun u =>
    DFunLike.congr_fun (hL.trans h3) u
  rw [h4, h4, hvw]

/-- **Smooth maps to a domain** are the maps that are smooth as maps to `X`. -/
theorem contMDiff_iff {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → {x // 0 ≤ h x}} :
    ContMDiff J (𝓡∂ (m + 1)) ∞ f ↔ ContMDiff J (𝓡∂ (m + 1)) ∞ fun x => (f x : X) := by
  refine ⟨fun hf => hs.contMDiff_val.comp hf, fun hf x => ?_⟩
  have hc : Continuous f := continuous_induced_rng.2 hf.continuous
  obtain ⟨W, e, hW, hy, he, hez⟩ := hs.exists_extension (f x)
  refine contMDiffAt_iff_target.2 ⟨hc.continuousAt, ?_⟩
  refine ((he.contMDiffAt (hW.mem_nhds hy)).comp x (hf x)).congr_of_eventuallyEq ?_
  exact Filter.mem_of_superset
    ((hW.preimage (continuous_subtype_val.comp hc)).mem_nhds hy) fun z hz => hez _ hz

end IsDomainStructure

end TopComb
