module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.RepresentationTheory.Compact.Haar
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Smooth `G`-vector bundles and their invariant inner products

A smooth `G`-vector bundle over a `G`-manifold `B` is a smooth vector bundle `ξ` over `B` with a
smooth action of `G` on the total space that maps the fibre over `x` linearly onto the fibre over
`g x`.

* `TopComb.IsSmoothGVectorBundle I IB G F ξ`: this notion;
* `TopComb.IsSmoothGVectorBundle.fiberMap`: the linear maps `ξ x → ξ (g x)`;
* `TopComb.IsInvariantMetric G γ`: the inner product `γ` on the fibres is invariant;
* `TopComb.IsSmoothGVectorBundle.exists_isInvariantMetric`: for a compact Lie group `G` a smooth
  `G`-vector bundle has a smooth invariant inner product (G. E. Bredon, *Introduction to Compact
  Transformation Groups*, Academic Press, 1972, Theorem VI.2.1, p. 304). It is the average over `G`
  of a smooth inner product.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter MeasureTheory Function Manifold Module

open scoped Topology ContDiff Manifold

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [MulAction G B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ξ : B → Type*) [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ]

omit [ChartedSpace HB B] in
/-- The fibres of a vector bundle are topological groups. -/
theorem isTopologicalAddGroup_fiber [VectorBundle ℝ F ξ] (x : B) : IsTopologicalAddGroup (ξ x) :=
  let e := VectorBundle.continuousLinearEquivAt ℝ F ξ x
  e.toHomeomorph.isInducing.isTopologicalAddGroup e.toLinearEquiv

omit [ChartedSpace HB B] in
/-- The scalar multiplication in the fibres of a vector bundle is continuous. -/
theorem continuousSMul_fiber [VectorBundle ℝ F ξ] (x : B) : ContinuousSMul ℝ (ξ x) :=
  let e := VectorBundle.continuousLinearEquivAt ℝ F ξ x
  e.toHomeomorph.isInducing.continuousSMul continuous_id (map_smul e _ _)

/-- **Smooth `G`-vector bundle.** The action of `G` on the total space of the vector bundle `ξ`
over the `G`-manifold `B` is smooth, and `g` maps the fibre over `x` by a linear map into the fibre
over `g x`. -/
structure IsSmoothGVectorBundle [MulAction G (TotalSpace F ξ)] : Prop where
  /-- On the fibre over `x` the element `g` is a linear map into the fibre over `g x`. -/
  exists_linearMap : ∀ (g : G) (x : B), ∃ L : ξ x →ₗ[ℝ] ξ (g • x),
    ∀ v : ξ x, g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨g • x, L v⟩
  /-- The action `G × E(ξ) → E(ξ)` is smooth. -/
  contMDiff_smul : ContMDiff (I.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
    (fun p : G × TotalSpace F ξ ↦ p.1 • p.2)

variable {F ξ}

/-- **Invariant inner product.** The inner product `γ` on the fibres of `ξ` is invariant under the
action of `G` on the total space: `⟨g v, g w⟩ = ⟨v, w⟩` for `v` and `w` in one fibre. -/
def IsInvariantMetric [MulAction G (TotalSpace F ξ)] [VectorBundle ℝ F ξ]
    {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
    (γ : ContMDiffRiemannianMetric IB n F ξ) : Prop :=
  ∀ (g : G) (x y : B) (v w : ξ x) (v' w' : ξ y),
    g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨y, v'⟩ → g • (⟨x, w⟩ : TotalSpace F ξ) = ⟨y, w'⟩ →
      γ.inner y v' w' = γ.inner x v w

variable {I IB G}

namespace IsSmoothGVectorBundle

variable [MulAction G (TotalSpace F ξ)] (h : IsSmoothGVectorBundle I IB G F ξ)

include h

/-- The linear map `ξ x → ξ (g x)` by which `g` acts on the fibre over `x`. -/
def fiberMap (g : G) (x : B) : ξ x →ₗ[ℝ] ξ (g • x) :=
  (h.exists_linearMap g x).choose

/-- The action on the total space in terms of the fibre maps. -/
theorem smul_mk (g : G) (x : B) (v : ξ x) :
    g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨g • x, h.fiberMap g x v⟩ :=
  (h.exists_linearMap g x).choose_spec v

/-- The projection of the bundle is equivariant. -/
theorem proj_smul (g : G) (p : TotalSpace F ξ) : (g • p).proj = g • p.proj := by
  obtain ⟨x, v⟩ := p
  rw [h.smul_mk]

/-- The zero section is equivariant. -/
theorem smul_zero (g : G) (x : B) :
    g • (⟨x, 0⟩ : TotalSpace F ξ) = ⟨g • x, 0⟩ := by
  rw [h.smul_mk, map_zero]

/-- The action commutes with the multiplication by scalars in the fibres. -/
theorem smul_mk_smul (g : G) (x : B) (c : ℝ) (v : ξ x) :
    g • (⟨x, c • v⟩ : TotalSpace F ξ) = ⟨g • x, c • h.fiberMap g x v⟩ := by
  rw [h.smul_mk, map_smul]

/-- The fibre maps are injective. -/
theorem fiberMap_injective (g : G) (x : B) : Injective (h.fiberMap g x) := by
  intro v w hvw
  have h1 : g • (⟨x, v⟩ : TotalSpace F ξ) = g • (⟨x, w⟩ : TotalSpace F ξ) := by
    rw [h.smul_mk, h.smul_mk, hvw]
  simpa using MulAction.injective g h1

/-- Every element of `G` acts on the total space by a smooth map. -/
theorem contMDiff_const_smul (g : G) : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞
    (fun p : TotalSpace F ξ ↦ g • p) :=
  h.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-- The action of `G` on the base of a smooth `G`-vector bundle is smooth. -/
theorem contMDiff_smul_base [VectorBundle ℝ F ξ] :
    ContMDiff (I.prod IB) IB ∞ (fun p : G × B ↦ p.1 • p.2) := by
  have h1 : ContMDiff (I.prod IB) (I.prod (IB.prod 𝓘(ℝ, F))) ∞
      (fun p : G × B ↦ (p.1, (⟨p.2, 0⟩ : TotalSpace F ξ))) :=
    contMDiff_fst.prodMk ((contMDiff_zeroSection ℝ ξ).comp contMDiff_snd)
  exact ((contMDiff_proj ξ).comp (h.contMDiff_smul.comp h1)).congr fun p ↦ by
    simp [h.smul_mk]

/-- The invariance of an inner product in terms of the fibre maps. -/
theorem isInvariantMetric_iff [VectorBundle ℝ F ξ] {n : ℕ∞ω}
    (γ : ContMDiffRiemannianMetric IB n F ξ) :
    IsInvariantMetric G γ ↔ ∀ (g : G) (x : B) (v w : ξ x),
      γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w) = γ.inner x v w := by
  refine ⟨fun H g x v w ↦ H g x _ v w _ _ (h.smul_mk g x v) (h.smul_mk g x w), ?_⟩
  intro H g x y v w v' w' hv hw
  rw [h.smul_mk] at hv hw
  obtain rfl : g • x = y := congrArg TotalSpace.proj hv
  obtain rfl : h.fiberMap g x v = v' := by simpa using hv
  obtain rfl : h.fiberMap g x w = w' := by simpa using hw
  exact H g x v w

end IsSmoothGVectorBundle

section Pairing

variable [VectorBundle ℝ F ξ] {n : ℕ∞ω}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The inner product of two smooth maps into the same fibres is smooth. -/
theorem contMDiffWithinAt_metric_inner (γ : ContMDiffRiemannianMetric IB n F ξ)
    {b : M → B} {v w : ∀ m, ξ (b m)} {s : Set M} {m₀ : M}
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ (⟨b m, v m⟩ : TotalSpace F ξ)) s m₀)
    (hw : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ (⟨b m, w m⟩ : TotalSpace F ξ)) s m₀) :
    ContMDiffWithinAt IM 𝓘(ℝ, ℝ) n (fun m ↦ γ.inner (b m) (v m) (w m)) s m₀ := by
  have hb : ContMDiffWithinAt IM IB n b s m₀ := by
    simp only [contMDiffWithinAt_totalSpace_iff] at hv
    exact hv.1
  have : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ)) n
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (γ.inner (b m) (v m) (w m)))
      s m₀ := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
    · exact ContMDiffAt.comp_contMDiffWithinAt m₀ γ.contMDiff.contMDiffAt hb
    · exact hv
    · exact hw
  simp only [contMDiffWithinAt_totalSpace_iff] at this
  exact this.2

end Pairing

section Smoothness

variable [VectorBundle ℝ F ξ] {n : ℕ∞ω} [FiniteDimensional ℝ F] [ContMDiffVectorBundle n F ξ IB]

/-- A field of bilinear forms on the fibres of a smooth vector bundle is smooth if its values on
all pairs of smooth sections over open sets are smooth. -/
theorem contMDiff_bilinear_of_sections {A : ∀ x : B, ξ x →L[ℝ] ξ x →L[ℝ] ℝ}
    (hA : ∀ (u : Set B) (s t : ∀ x, ξ x), IsOpen u →
      ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun x ↦ (⟨x, s x⟩ : TotalSpace F ξ)) u →
      ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun x ↦ (⟨x, t x⟩ : TotalSpace F ξ)) u →
      ContMDiffOn IB 𝓘(ℝ, ℝ) n (fun x ↦ A x (s x) (t x)) u) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ ξ x →L[ℝ] ξ x →L[ℝ] ℝ) x (A x)) := by
  intro x
  let e := trivializationAt F ξ x
  let b := Module.Basis.ofVectorSpace ℝ F
  let e' := trivializationAt (F →L[ℝ] ℝ) (fun x ↦ ξ x →L[ℝ] ℝ) x
  let eℝ := trivializationAt ℝ (Bundle.Trivial B ℝ) x
  have he' : e'.baseSet = e.baseSet := by simp [e', e]
  have : ∀ y, IsTopologicalAddGroup (ξ y →L[ℝ] ℝ) := fun y ↦ inferInstance
  have : ∀ y, ContinuousSMul ℝ (ξ y →L[ℝ] ℝ) := fun y ↦ inferInstance
  have hform : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ (⟨y, A y⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y ↦ ξ y →L[ℝ] ξ y →L[ℝ] ℝ))) e.baseSet := by
    apply TauCeti.Manifold.contMDiffOn_hom_of_localFrame
      (I := IB) (n := n) (V := ξ) (V' := fun x ↦ ξ x →L[ℝ] ℝ) (F' := F →L[ℝ] ℝ)
      (e := e) (e' := e') b (J := IB) (f := fun y ↦ y) (u := e.baseSet)
      contMDiffOn_id (fun y hy ↦ ⟨hy, he' ▸ hy⟩)
    intro i
    apply TauCeti.Manifold.contMDiffOn_hom_of_localFrame
      (I := IB) (n := n) (V := ξ) (V' := Bundle.Trivial B ℝ) (F' := ℝ) (e := e) (e' := eℝ) b
      (J := IB) (f := fun y ↦ y) (u := e.baseSet) contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [eℝ]⟩)
    intro j
    have hpair := hA e.baseSet (e.localFrame b i) (e.localFrame b j) e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet n b i) (e.contMDiffOn_localFrame_baseSet n b j)
    intro y hy
    apply Bundle.contMDiffWithinAt_totalSpace_iff.mpr
    refine ⟨contMDiffWithinAt_id, ?_⟩
    simpa [Trivial.fiberBundle_trivializationAt'] using hpair y hy
  exact hform.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))

end Smoothness

namespace IsSmoothGVectorBundle

variable [MulAction G (TotalSpace F ξ)] [VectorBundle ℝ F ξ]
  (h : IsSmoothGVectorBundle I IB G F ξ)

/-- The inner product of two translated sections is a smooth function on `G × u`. -/
theorem contMDiffAt_inner_fiberMap (γ : ContMDiffRiemannianMetric IB ∞ F ξ) {u : Set B}
    (hu : IsOpen u) {s t : ∀ x, ξ x}
    (hs : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F ξ)) u)
    (ht : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, t x⟩ : TotalSpace F ξ)) u)
    {x₀ : B} (hx₀ : x₀ ∈ u) (g₀ : G) :
    ContMDiffAt (IB.prod I) 𝓘(ℝ, ℝ) ∞
      (uncurry fun (x : B) (g : G) ↦
        γ.inner (g • x) (h.fiberMap g x (s x)) (h.fiberMap g x (t x))) (x₀, g₀) := by
  have key : ∀ {r : ∀ x, ξ x},
      ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, r x⟩ : TotalSpace F ξ)) u →
      ContMDiffAt (IB.prod I) (IB.prod 𝓘(ℝ, F)) ∞
        (fun p : B × G ↦ (⟨p.2 • p.1, h.fiberMap p.2 p.1 (r p.1)⟩ : TotalSpace F ξ))
        (x₀, g₀) := fun {r} hr ↦ by
    have h1 : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, r x⟩ : TotalSpace F ξ)) x₀ :=
      hr.contMDiffAt (hu.mem_nhds hx₀)
    have h2 : ContMDiffAt (IB.prod I) (I.prod (IB.prod 𝓘(ℝ, F))) ∞
        (fun p : B × G ↦ (p.2, (⟨p.1, r p.1⟩ : TotalSpace F ξ))) (x₀, g₀) :=
      contMDiffAt_snd.prodMk (ContMDiffAt.comp (x₀, g₀) (f := Prod.fst) h1 contMDiffAt_fst)
    refine ((h.contMDiff_smul _).comp (x₀, g₀) h2).congr_of_eventuallyEq
      (.of_forall fun p ↦ ?_)
    exact (h.smul_mk p.2 p.1 (r p.1)).symm
  exact contMDiffWithinAt_metric_inner γ (b := fun p : B × G ↦ p.2 • p.1) (s := univ)
    (v := fun p ↦ h.fiberMap p.2 p.1 (s p.1)) (w := fun p ↦ h.fiberMap p.2 p.1 (t p.1))
    (key hs) (key ht)

/-- The inner product of two translated vectors is a continuous function on `G`. -/
theorem continuous_inner_fiberMap (γ : ContMDiffRiemannianMetric IB ∞ F ξ) (x : B) (v w : ξ x) :
    Continuous fun g : G ↦ γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w) := by
  have key : ∀ r : ξ x, ContMDiff I (IB.prod 𝓘(ℝ, F)) ∞
      (fun g : G ↦ (⟨g • x, h.fiberMap g x r⟩ : TotalSpace F ξ)) := fun r ↦
    (h.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).congr fun g ↦
      (h.smul_mk g x r).symm
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ContMDiffAt.continuousAt (I := I)
    (I' := 𝓘(ℝ, ℝ)) (n := ∞) ?_
  exact contMDiffWithinAt_metric_inner γ (b := fun g : G ↦ g • x) (s := univ)
    (v := fun g ↦ h.fiberMap g x v) (w := fun g ↦ h.fiberMap g x w) (key v g₀) (key w g₀)

variable [CompactSpace G] [T2Space G]

section Average

variable [MeasurableSpace G] [BorelSpace G]

include h in
/-- The inner product of two translated vectors is integrable over `G`. -/
theorem integrable_inner_fiberMap (μ : Measure G) [IsProbabilityMeasure μ]
    (γ : ContMDiffRiemannianMetric IB ∞ F ξ) (x : B) (v w : ξ x) :
    Integrable (fun g : G ↦ γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w)) μ :=
  integrableOn_univ.1
    ((h.continuous_inner_fiberMap γ x v w).continuousOn.integrableOn_compact isCompact_univ)

/-- The average over `G` of the translates of an inner product, as a bilinear form on the fibre
over `x`. -/
def averageForm (μ : Measure G) [IsProbabilityMeasure μ]
    (γ : ContMDiffRiemannianMetric IB ∞ F ξ) (x : B) : ξ x →ₗ[ℝ] ξ x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ ∫ g, γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w) ∂μ)
    (fun v v' w ↦ by
      simp only [map_add, add_apply]
      exact integral_add (h.integrable_inner_fiberMap μ γ x v w)
        (h.integrable_inner_fiberMap μ γ x v' w))
    (fun c v w ↦ by
      simp only [map_smul, smul_apply]
      exact integral_smul c _)
    (fun v w w' ↦ by
      simp only [map_add]
      exact integral_add (h.integrable_inner_fiberMap μ γ x v w)
        (h.integrable_inner_fiberMap μ γ x v w'))
    (fun c v w ↦ by
      simp only [map_smul]
      exact integral_smul c _)

/-- The value of the averaged form. -/
theorem averageForm_apply (μ : Measure G) [IsProbabilityMeasure μ]
    (γ : ContMDiffRiemannianMetric IB ∞ F ξ) (x : B) (v w : ξ x) :
    h.averageForm μ γ x v w =
      ∫ g, γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w) ∂μ :=
  rfl

end Average

include h in
/-- **Invariant inner products (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.2.1, p. 304).** Let `G` be a compact Lie group and let `ξ` be a smooth `G`-vector bundle
over a `σ`-compact Hausdorff `G`-manifold `B`. Then `ξ` has a smooth inner product that is
invariant under `G`. -/
theorem exists_isInvariantMetric [ContMDiffVectorBundle ∞ F ξ IB]
    [FiniteDimensional ℝ F] [LieGroup I ∞ G] [FiniteDimensional ℝ EB]
    [IB.Boundaryless] [T2Space B] [SigmaCompactSpace B] [IsManifold IB ∞ B] :
    ∃ γ : ContMDiffRiemannianMetric IB ∞ F ξ, IsInvariantMetric G γ := by
  borelize G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := isTopologicalAddGroup_fiber F ξ
  have := continuousSMul_fiber F ξ
  obtain ⟨γ⟩ : Nonempty (ContMDiffRiemannianMetric IB ∞ F ξ) :=
    TauCeti.nonempty_contMDiffRiemannianMetric (n := ⊤)
  let μ : Measure G := TauCeti.haarProb G
  have hfin : ∀ x, FiniteDimensional ℝ (ξ x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).symm.toLinearEquiv.finiteDimensional
  have hT2 : ∀ x, T2Space (ξ x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).toHomeomorph.symm.t2Space
  let A : ∀ x, ξ x →L[ℝ] ξ x →L[ℝ] ℝ := fun x ↦ (h.averageForm μ γ x).toContinuousBilinearMap
  have hA : ∀ x (v w : ξ x), A x v w =
      ∫ g, γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w) ∂μ := fun x v w ↦ rfl
  have hsm := contMDiff_bilinear_of_sections (IB := IB) (n := ∞) (F := F) (ξ := ξ) (A := A)
    fun u s t hu hs ht x₀ hx₀ ↦ by
      refine ContMDiffAt.contMDiffWithinAt ?_
      exact TauCeti.contMDiffAt_parametric_integral (n := ⊤) (J := I) (μ := μ)
        (f := fun (x : B) (g : G) ↦
          γ.inner (g • x) (h.fiberMap g x (s x)) (h.fiberMap g x (t x)))
        fun g₀ ↦ h.contMDiffAt_inner_fiberMap γ hu hs ht hx₀ g₀
  refine ⟨ContMDiffRiemannianMetric.ofPositiveDefiniteSection ⟨A, hsm⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦ ?_, fun x v hv ↦ ?_⟩), ?_⟩
  · change A x v w = A x w v
    rw [hA, hA]
    exact integral_congr_ae (.of_forall fun g ↦ γ.symm _ _ _)
  · change 0 < A x v v
    have hpos : ∀ g : G, 0 < γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x v) := fun g ↦
      γ.pos _ _ ((map_ne_zero_iff _ (h.fiberMap_injective g x)).2 hv)
    rw [hA, integral_pos_iff_support_of_nonneg (fun g ↦ (hpos g).le)
      (h.integrable_inner_fiberMap μ γ x v v), support_eq_univ fun g ↦ (hpos g).ne']
    simp
  · refine (h.isInvariantMetric_iff _).2 fun b x v w ↦ ?_
    simp only [ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
    change A (b • x) _ _ = A x v w
    rw [hA, hA, ← integral_mul_right_eq_self (μ := μ) (fun g : G ↦
      γ.inner (g • x) (h.fiberMap g x v) (h.fiberMap g x w)) b]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    -- Compare the translates of `v` and `w` in the total space.
    have key : ∀ r : ξ x, (⟨g • b • x, h.fiberMap g (b • x) (h.fiberMap b x r)⟩ : TotalSpace F ξ) =
        ⟨(g * b) • x, h.fiberMap (g * b) x r⟩ := fun r ↦ by
      rw [← h.smul_mk, ← h.smul_mk, ← h.smul_mk, mul_smul]
    have hcongr : ∀ {y z : B} {v₁ w₁ : ξ y} {v₂ w₂ : ξ z},
        (⟨y, v₁⟩ : TotalSpace F ξ) = ⟨z, v₂⟩ → (⟨y, w₁⟩ : TotalSpace F ξ) = ⟨z, w₂⟩ →
          γ.inner y v₁ w₁ = γ.inner z v₂ w₂ := by
      intro y z v₁ w₁ v₂ w₂ h1 h2
      obtain rfl : y = z := congrArg TotalSpace.proj h1
      obtain rfl : v₁ = v₂ := by simpa using h1
      obtain rfl : w₁ = w₂ := by simpa using h2
      rfl
    exact hcongr (key v) (key w)

end IsSmoothGVectorBundle

end TopComb
