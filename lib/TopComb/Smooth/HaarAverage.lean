module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Smooth averages over a compact group

Averaging over a compact group with its Haar measure is the basic tool of the smooth theory of
compact transformation groups (G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Chapter VI). This file provides the averaging of functions and of tangent
vector fields.

* `TopComb.contMDiff_integral_haar`: for a compact manifold `N` with a finite measure (for
  instance a compact Lie group with its Haar measure) and a jointly `C^n` family `(x, a) ↦ f x a`
  with values in a normed space, the average `x ↦ ∫ f x a da` is `C^n` (TauCeti's
  `ContMDiff.parametric_integral`).
* `TopComb.contMDiff_totalSpace_integral`: the same for a jointly `C^n` family of tangent vectors
  `V y a ∈ T_{b y} M` along a map `b : P → M`; the average `y ↦ ∫ V y a da ∈ T_{b y} M` is a `C^n`
  field along `b`. The integral is taken in the model space, which is the tangent space; read in
  a trivialization of the tangent bundle, it is the average of the trivialized vectors.
* `TopComb.averageVectorField μ X`: the average `x ↦ ∫ d(a⁻¹)_{a x} X(a x) dμ(a)` of a vector
  field `X` on a manifold with an action of a group `G`, against a measure `μ` on `G`.
* `TopComb.contMDiff_averageVectorField_family`: for a smooth action of a compact Lie group, the
  average of a jointly `C^n` family of vector fields (for instance a time-dependent vector
  field) is again a jointly `C^n` family; `TopComb.contMDiff_averageVectorField` is the case of a
  single vector field.
* `TopComb.mfderiv_smul_averageVectorField`: for a right-invariant measure the averaged field is
  `G`-invariant, `d(h)_x (Y x) = Y (h x)`.
* `TopComb.averageVectorField_eq_of_forall`: at a point where `d(a⁻¹)_{a x} X(a x) = X x` for all
  `a`, the average against a probability measure is `X x`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Function Bundle
open scoped Topology ContDiff Manifold

namespace TopComb

section Integral

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [OpensMeasurableSpace N] {μ : Measure N} [IsFiniteMeasure μ]
  {n : ℕ∞} [IsManifold IP n P] [IsManifold J n N]

/-- **Smooth averages of functions.** For a compact manifold `N` carrying a finite measure `μ`
(for instance a compact Lie group with its normalized Haar measure) and a jointly `C^n` family
`(y, a) ↦ f y a` of a point of a boundaryless manifold `P` and of `a ∈ N`, with values in a
normed space, the average `y ↦ ∫ f y a dμ(a)` is `C^n`. -/
theorem contMDiff_integral_haar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → N → F} (hf : ContMDiff (IP.prod J) 𝓘(ℝ, F) n (uncurry f)) :
    ContMDiff IP 𝓘(ℝ, F) n (fun y ↦ ∫ a, f y a ∂μ) :=
  hf.parametric_integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Smooth averages of tangent vectors.** Let `V y a ∈ T_{b y} M` be tangent vectors along a map
`b : P → M` from a boundaryless manifold, depending on a parameter `a` of a nonempty compact
manifold `N` with a finite measure `μ`, such that `(y, a) ↦ V y a` is jointly `C^n` as a map into
the tangent bundle. Then the average `y ↦ ∫ V y a dμ(a) ∈ T_{b y} M` is a `C^n` field along `b`.
-/
theorem contMDiff_totalSpace_integral [Nonempty N] {b : P → M} {V : P → N → E}
    (hV : ContMDiff (IP.prod J) I.tangent n
      (fun q : P × N ↦ (⟨b q.1, V q.1 q.2⟩ : TangentBundle I M))) :
    ContMDiff IP I.tangent n (fun y ↦ (⟨b y, (∫ a, V y a ∂μ : E)⟩ : TangentBundle I M)) := by
  intro y₀
  obtain ⟨a₀⟩ := (inferInstance : Nonempty N)
  have hb : ContMDiff IP I n b := by
    have h := (contMDiff_proj (TangentSpace I : M → Type _)).comp
      (hV.comp ((contMDiff_id (I := IP)).prodMk (contMDiff_const (c := a₀))))
    exact h.congr fun _ ↦ rfl
  set e := trivializationAt E (TangentSpace I : M → Type _) (b y₀)
  refine contMDiffAt_totalSpace_iff.2 ⟨hb y₀, ?_⟩
  -- The trivialized integrand is jointly `C^n` at every `(y₀, a)`.
  have hint : ∀ a, ContMDiffAt (IP.prod J) 𝓘(ℝ, E) n
      (uncurry fun y a ↦ (e ⟨b y, V y a⟩).2) (y₀, a) := fun a ↦
    (contMDiffAt_totalSpace_iff.1 (hV (y₀, a))).2
  refine (TauCeti.contMDiffAt_parametric_integral (μ := μ) hint).congr_of_eventuallyEq ?_
  have hnhds : b ⁻¹' e.baseSet ∈ 𝓝 y₀ :=
    (hb.continuous.continuousAt).preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (b y₀)))
  filter_upwards [hnhds] with y hy
  -- In the fibre over `b y`, the trivialization is a continuous linear equivalence.
  let L : E ≃L[ℝ] E :=
    (tangentSpaceCastModel I (b y)).symm.trans (e.continuousLinearEquivAt ℝ (b y) hy)
  have hL : ∀ v : E, (e ⟨b y, v⟩).2 = L v := fun _ ↦ rfl
  simp only [hL]
  exact (L.integral_comp_comm _).symm

end Integral

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] [MeasurableSpace G]

variable (I) in
/-- The vector `d(a⁻¹)_{a x} X(a x) ∈ T_x M`, read in the model space `E`: the integrand of
`TopComb.averageVectorField`. -/
def averageVectorFieldIntegrand (X : (x : M) → TangentSpace I x) (x : M) (a : G) : E :=
  mfderiv I I (fun y : M ↦ a⁻¹ • y) (a • x) (X (a • x))

variable (I) in
/-- **The average of a vector field over a group action**: for a measure `μ` on a group `G`
acting on `M` and a vector field `X` on `M`, the vector field
`x ↦ ∫ d(a⁻¹)_{a x} X(a x) dμ(a)`. The integral is taken in the model space `E`, which is every
tangent space of `M`. -/
def averageVectorField (μ : Measure G) (X : (x : M) → TangentSpace I x) (x : M) :
    TangentSpace I x :=
  (∫ a, averageVectorFieldIntegrand I X x a ∂μ : E)

/-- The tangent vectors at two equal points, with the same coordinates, give the same point of
the tangent bundle. -/
theorem tangentBundle_mk_congr {x y : M} (h : x = y) (v : E) :
    (⟨x, v⟩ : TangentBundle I M) = ⟨y, v⟩ := by
  subst h
  rfl

/-- The differential of a map at two equal points, applied to the same coordinates. -/
theorem mfderiv_apply_congr_point {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM']
    {HM' : Type*} [TopologicalSpace HM'] {I' : ModelWithCorners ℝ EM' HM'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM' M'] (f : M → M') {x y : M}
    (h : x = y) (v : E) :
    (mfderiv I I' f x v : EM') = mfderiv I I' f y v := by
  subst h
  rfl

/-- The differential of two equal maps at a point, applied to the same coordinates. -/
theorem mfderiv_apply_congr_map {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM']
    {HM' : Type*} [TopologicalSpace HM'] {I' : ModelWithCorners ℝ EM' HM'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM' M'] {f g : M → M'} (h : f = g)
    (x : M) (v : E) :
    (mfderiv I I' f x v : EM') = mfderiv I I' g x v := by
  subst h
  rfl

/-- At a point `x` where `d(a⁻¹)_{a x} X(a x) = X x` for every `a`, the average of `X` against a
probability measure is `X x`. -/
theorem averageVectorField_eq_of_forall [CompleteSpace E] (μ : Measure G) [IsProbabilityMeasure μ]
    {X : (x : M) → TangentSpace I x} {x : M}
    (hx : ∀ a : G, averageVectorFieldIntegrand I X x a = X x) :
    averageVectorField I μ X x = X x := by
  simp only [averageVectorField, hx]
  exact (integral_const (E := E) (μ := μ) (X x)).trans
    (by rw [probReal_univ]; exact one_smul ℝ (X x : E))

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {J : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [IsManifold I ∞ M]
  [ContMDiffSMul J I ∞ G M]

include J

omit [LieGroup J ∞ G] [IsManifold I ∞ M] in
/-- **The averaged vector field is invariant.** For a right-invariant measure `μ` on a Lie group
`G` acting smoothly on `M`, the average `Y` of a vector field satisfies `d(h)_x (Y x) = Y (h x)`
for all `h ∈ G` and `x ∈ M`. -/
theorem mfderiv_smul_averageVectorField [MeasurableMul G] (μ : Measure G)
    [μ.IsMulRightInvariant] (X : (x : M) → TangentSpace I x) (h : G) (x : M) :
    mfderiv I I (fun y : M ↦ h • y) x (averageVectorField I μ X x) =
      averageVectorField I μ X (h • x) := by
  have hsm : ∀ (c : G) (y : M), MDifferentiableAt I I (fun z : M ↦ c • z) y := fun c y ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (n := ∞) c) y).mdifferentiableAt
      (by simp)
  -- The differential of `h •` at `x` is a continuous linear equivalence.
  let D : E ≃L[ℝ] E :=
    ((tangentSpaceCastModel I x).symm.trans
      ((Diffeomorph.smul J I ∞ h).mfderivToContinuousLinearEquiv (by simp) x)).trans
      (tangentSpaceCastModel I (h • x))
  have hD : ∀ v : E, (D v : E) = mfderiv I I (fun y : M ↦ h • y) x v := fun v ↦ by
    change ((Diffeomorph.smul J I ∞ h).mfderivToContinuousLinearEquiv (by simp) x :
      TangentSpace I x →L[ℝ] TangentSpace I ((Diffeomorph.smul J I ∞ h) x)) v = _
    rw [Diffeomorph.mfderivToContinuousLinearEquiv_coe]
    rfl
  have hX : ∀ (p p' : M), p = p' → ∀ f : M → M,
      (mfderiv I I f p (X p) : E) = mfderiv I I f p' (X p') := by
    rintro p _ rfl f
    rfl
  have key : ∀ a : G, averageVectorFieldIntegrand I X (h • x) (a * h⁻¹) =
      D (averageVectorFieldIntegrand I X x a) := fun a ↦ by
    have hpt : (a * h⁻¹) • h • x = a • x := by rw [smul_smul, inv_mul_cancel_right]
    have hcomp : (fun y : M ↦ (a * h⁻¹)⁻¹ • y) =
        (fun y : M ↦ h • y) ∘ (fun y : M ↦ a⁻¹ • y) := by
      funext y
      simp only [comp_apply, mul_inv_rev, inv_inv, smul_smul]
    simp only [averageVectorFieldIntegrand]
    rw [hX _ _ hpt]
    refine (mfderiv_apply_congr_map (I := I) (I' := I) hcomp (a • x) (X (a • x))).trans ?_
    refine (mfderiv_comp_apply (a • x) (hsm _ _) (hsm _ _) (X (a • x))).trans ?_
    refine (mfderiv_apply_congr_point (I := I) (I' := I) _ (inv_smul_smul a x) _).trans ?_
    exact (hD _).symm
  refine (hD _).symm.trans ?_
  rw [averageVectorField, averageVectorField, ← D.integral_comp_comm,
    ← integral_mul_right_eq_self (μ := μ) (averageVectorFieldIntegrand I X (h • x)) h⁻¹]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (key a).symm)

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  [CompactSpace G] [T2Space G] [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
  {n : ℕ∞} [IsManifold IP n P] [I.Boundaryless]

/-- **Smoothness of averaged families of vector fields.** For a smooth action of a compact Lie
group `G` on a boundaryless manifold `M`, a finite measure `μ` on `G`, and a family `X q` of
vector fields on `M` depending on a parameter `q` of a boundaryless manifold `P` (for instance a
time-dependent vector field, `P = ℝ`), jointly `C^n` in `(q, x)`, the averaged fields
`averageVectorField I μ (X q)` form again a jointly `C^n` family. -/
theorem contMDiff_averageVectorField_family {X : P → (x : M) → TangentSpace I x}
    (hX : ContMDiff (IP.prod I) I.tangent n
      (fun q : P × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M))) :
    ContMDiff (IP.prod I) I.tangent n
      (fun q : P × M ↦ (⟨q.2, averageVectorField I μ (X q.1) q.2⟩ : TangentBundle I M)) := by
  have hn : ((n : ℕ∞ω) + 1) ≤ ∞ := by exact_mod_cast le_top
  have hn' : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have : IsManifold J n G := IsManifold.of_le (n := ∞) hn'
  have : IsManifold I n M := IsManifold.of_le (n := ∞) hn'
  have : IsManifold (IP.prod I) n (P × M) := inferInstance
  -- The maps `a⁻¹ •` form a smooth family; their tangent maps form a `C^n` family.
  have hf : ContMDiff (J.prod I) I ∞ (uncurry fun (a : G) (y : M) ↦ a⁻¹ • y) :=
    (contMDiff_smul (I := J) (I' := I)).comp
      (((contMDiff_inv J (n := ∞)).comp contMDiff_fst).prodMk contMDiff_snd)
  have hT := hf.contMDiff_tangentMap_family (n := n) hn
  -- The vectors `X q (a • x)` form a `C^n` family along `(q, x, a) ↦ a • x`.
  have hact : ContMDiff ((IP.prod I).prod J) I n (fun p : (P × M) × G ↦ p.2 • p.1.2) :=
    ((contMDiff_smul (I := J) (I' := I) (n := ∞)).comp
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).of_le hn'
  have hXa : ContMDiff ((IP.prod I).prod J) I.tangent n
      (fun p : (P × M) × G ↦ (⟨p.2 • p.1.2, X p.1.1 (p.2 • p.1.2)⟩ : TangentBundle I M)) :=
    hX.comp ((contMDiff_fst.comp contMDiff_fst).prodMk hact)
  have hV := hT.comp (contMDiff_snd.prodMk hXa)
  refine contMDiff_totalSpace_integral (μ := μ) (b := Prod.snd)
    (V := fun q a ↦ averageVectorFieldIntegrand I (X q.1) q.2 a)
    (hV.congr fun p ↦ ?_)
  exact (tangentBundle_mk_congr (inv_smul_smul p.2 p.1.2) _).symm

/-- **Smoothness of an averaged vector field.** For a smooth action of a compact Lie group `G` on
a boundaryless manifold `M` and a finite measure `μ` on `G`, the average of a `C^n` vector field
is a `C^n` vector field. -/
theorem contMDiff_averageVectorField {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent n (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent n
      (fun x : M ↦ (⟨x, averageVectorField I μ X x⟩ : TangentBundle I M)) := by
  have h := contMDiff_averageVectorField_family (J := J) (μ := μ) (IP := 𝓘(ℝ, ℝ)) (P := ℝ)
    (X := fun _ ↦ X) (hX.comp contMDiff_snd)
  exact h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

end Average

end TopComb
