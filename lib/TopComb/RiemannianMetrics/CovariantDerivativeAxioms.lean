module

public import TopComb.RiemannianMetrics.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# Covariant differentiation, characterized by axioms

Covariant differentiation on a Riemannian manifold is a pair of operations: `∇_T W` for a tangent
vector `T` at a point and a vector field `W` near this point, and `D V / dt` for a vector field `V`
along a curve. `IsCovariantDifferentiation` lists the properties: linearity, the product rule for
functions, `D (W ∘ γ) / dt = ∇_{γ'} W`, linearity of `∇` in the vector, the product rule for the
Riemannian metric, and the symmetry `∇_V W = ∇_W V` for commuting fields. Two fields commute near a
point if they are the images of the coordinate fields under a smooth map of the plane.

All fields are smooth at the points considered.

## Main results

* `isCovariantDifferentiation_leviCivitaConnection`: the Levi-Civita connection has the properties.
* `IsCovariantDifferentiation.nabla_eq`, `IsCovariantDifferentiation.along_eq`: **uniqueness**: two
  operations with the properties agree on smooth fields.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.2.1.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions

variable [IsManifold I ∞ M]

variable (I) in
/-- A vector field `V` along the curve `γ` is **smooth at the time `t`** if it is a smooth map to the
tangent bundle near `t`. In particular `γ` is smooth at `t`. -/
def SmoothAlongAt (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun s ↦ (⟨γ s, V s⟩ : TangentBundle I M)) t

variable (I) in
/-- A vector field `W` is **smooth at the point `p`** if it is a smooth map to the tangent bundle near
`p`. -/
def SmoothFieldAt (W : ∀ x : M, TangentSpace I x) (p : M) : Prop :=
  ContMDiffAt I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) p

variable (I) in
/-- Two vector fields `V`, `W` **commute near the point `φ q`**, with the smooth map `φ` of the
plane, if they are the images of the coordinate fields under `φ` at the points near `q`. -/
structure CommuteAlong (V W : ∀ x : M, TangentSpace I x) (φ : ℝ × ℝ → M) (q : ℝ × ℝ) : Prop where
  /-- The map `φ` is smooth. -/
  contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ φ q
  /-- The first field is the image of `∂/∂x`. -/
  fst_eq : ∀ᶠ z in 𝓝 q, V (φ z) = coordVector I φ z (1, 0)
  /-- The second field is the image of `∂/∂y`. -/
  snd_eq : ∀ᶠ z in 𝓝 q, W (φ z) = coordVector I φ z (0, 1)

variable (I) in
/-- The properties (1)–(6) of **covariant differentiation**: `D γ V t` is the covariant derivative
`D V / dt` at the time `t` of a vector field `V` along the curve `γ`, and `nabla p T W` is the
covariant derivative `∇_T W` of a vector field `W` in the direction `T` at the point `p`. -/
structure IsCovariantDifferentiation [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (D : ∀ γ : ℝ → M, (∀ t, TangentSpace I (γ t)) → ∀ t, TangentSpace I (γ t))
    (nabla : ∀ p : M, TangentSpace I p → (∀ x : M, TangentSpace I x) → TangentSpace I p) :
    Prop where
  /-- (1) Linearity. -/
  linear {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ} (hV : SmoothAlongAt I γ V t)
    (hW : SmoothAlongAt I γ W t) (a b : ℝ) :
    D γ (fun s ↦ a • V s + b • W s) t = a • D γ V t + b • D γ W t
  /-- (2) The product rule for a function and a field. -/
  smul {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ} (hV : SmoothAlongAt I γ V t)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    D γ (fun s ↦ f s • V s) t = f t • D γ V t + deriv f t • V t
  /-- (3) The derivative of the restriction of a vector field `W` to a curve depends only on the
  velocity of the curve, and is `∇_{γ'} W`. -/
  restrict {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) {W : ∀ x : M, TangentSpace I x}
    (hW : SmoothFieldAt I W (γ t)) :
    D γ (fun s ↦ W (γ s)) t = nabla (γ t) (curveVelocity I γ t) W
  /-- (4) Linearity of `∇` in the direction. -/
  linear_left {p : M} {W : ∀ x : M, TangentSpace I x} (hW : SmoothFieldAt I W p)
    (S T : TangentSpace I p) (a b : ℝ) :
    nabla p (a • T + b • S) W = a • nabla p T W + b • nabla p S W
  /-- (5) The product rule for the scalar product. -/
  inner {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ} (hV : SmoothAlongAt I γ V t)
    (hW : SmoothAlongAt I γ W t) :
    HasDerivAt (fun s ↦ inner ℝ (V s) (W s))
      (inner ℝ (D γ V t) (W t) + inner ℝ (V t) (D γ W t)) t
  /-- (6) Symmetry. -/
  symm {V W : ∀ x : M, TangentSpace I x} {φ : ℝ × ℝ → M} {q : ℝ × ℝ}
    (hV : SmoothFieldAt I V (φ q)) (hW : SmoothFieldAt I W (φ q)) (h : CommuteAlong I V W φ q) :
    nabla (φ q) (V (φ q)) W = nabla (φ q) (W (φ q)) V

theorem SmoothAlongAt.contMDiffAt {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (h : SmoothAlongAt I γ V t) : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t :=
  (contMDiffAt_totalSpace_iff.1 h).1

/-- The restriction of a smooth vector field to a smooth curve is smooth. -/
theorem SmoothFieldAt.smoothAlongAt {γ : ℝ → M} {t : ℝ} {W : ∀ x : M, TangentSpace I x}
    (hW : SmoothFieldAt I W (γ t)) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) :
    SmoothAlongAt I γ (fun s ↦ W (γ s)) t :=
  ContMDiffAt.comp (g := fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) t hW hγ

end Definitions

section Existence

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem SmoothAlongAt.differentiableAt_sectionCoord {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {t : ℝ} (h : SmoothAlongAt I γ V t) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t := by
  have := contDiffWithinAt_sectionCoord_iff (I := I) (n := ∞) (F := E) (s := univ) (x := γ t) γ V
    h.contMDiffAt.contMDiffWithinAt (FiberBundle.mem_baseSet_trivializationAt' (γ t))
  exact ((this.2 h.contMDiffWithinAt).contDiffAt univ_mem).differentiableAt (by simp)

variable (I M) in
/-- **The covariant derivatives of the Levi-Civita connection have the properties (1)–(6)** of
covariant differentiation. -/
theorem isCovariantDifferentiation_leviCivitaConnection :
    IsCovariantDifferentiation I (M := M)
      (fun γ V t ↦ alongCurve (leviCivitaConnection I M) γ V t)
      (fun p T W ↦ leviCivitaConnection I M W p T) where
  linear {γ V W t} hV hW a b := by
    have h1 : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ a • V s) (γ t)) t := by
      rw [show (fun s ↦ a • V s) = fun s ↦ (fun _ : ℝ ↦ a) s • V s from rfl, sectionCoord_fun_smul]
      exact (differentiableAt_const a).smul hV.differentiableAt_sectionCoord
    have h2 : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ b • W s) (γ t)) t := by
      rw [show (fun s ↦ b • W s) = fun s ↦ (fun _ : ℝ ↦ b) s • W s from rfl, sectionCoord_fun_smul]
      exact (differentiableAt_const b).smul hW.differentiableAt_sectionCoord
    rw [← alongCurve_const_smul, ← alongCurve_const_smul]
    exact alongCurve_add _ _ _ _ h1 h2
  smul {γ V t} hV f hf := by
    rw [add_comm]
    exact alongCurve_smul _ _ _ f (hf.differentiableAt (by simp)) hV.differentiableAt_sectionCoord
  restrict hγ W hW := alongCurve_pullback _ _ W
    (hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt (by simp))) (hW.mdifferentiableAt (by simp))
  linear_left _ S T a b := by simp
  inner hV hW := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (hV.contMDiffAt.mdifferentiableAt (by simp)) hV.differentiableAt_sectionCoord
      hW.differentiableAt_sectionCoord
  symm {V W φ q} hV hW h := by
    obtain ⟨x, y⟩ := q
    have hφ : ∀ᶠ z in 𝓝 (x, y), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (h.contMDiffAt.of_le (by simp))).mono
        fun z hz ↦ hz.mdifferentiableAt (by simp)
    have hc1 : ContinuousAt (fun s : ℝ ↦ (s, y)) x := by fun_prop
    have hc2 : ContinuousAt (fun r : ℝ ↦ (x, r)) y := by fun_prop
    have h1 (z : ℝ × ℝ) (hz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z) :
        curveVelocity I (fun s : ℝ ↦ φ (s, z.2)) z.1 = coordVector I φ z (1, 0) :=
      curveVelocity_eq_mfderiv_fst (f := fun s r ↦ φ (s, r)) hz
    have h2 (z : ℝ × ℝ) (hz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z) :
        curveVelocity I (fun r : ℝ ↦ φ (z.1, r)) z.2 = coordVector I φ z (0, 1) :=
      curveVelocity_eq_mfderiv_snd (f := fun s r ↦ φ (s, r)) hz
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ φ (s, y)) x :=
      hφ.self_of_nhds.comp (f := fun s : ℝ ↦ (s, y)) x
        (differentiableAt_id.prodMk (differentiableAt_const y)).mdifferentiableAt
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r : ℝ ↦ φ (x, r)) y :=
      hφ.self_of_nhds.comp (f := fun r : ℝ ↦ (x, r)) y
        ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
    have h3 := alongCurve_pullback (leviCivitaConnection I M) _ W (hasMFDerivAt_curveVelocity hd1)
      (hW.mdifferentiableAt (by simp))
    have h4 := alongCurve_pullback (leviCivitaConnection I M) _ V (hasMFDerivAt_curveVelocity hd2)
      (hV.mdifferentiableAt (by simp))
    have h5 : ∀ᶠ s in 𝓝 x, W (φ (s, y)) = curveVelocity I (fun r ↦ φ (s, r)) y := by
      filter_upwards [hc1.eventually h.snd_eq, hc1.eventually hφ] with s hs hs'
      rw [hs]; exact (h2 (s, y) hs').symm
    have h6 : ∀ᶠ r in 𝓝 y, V (φ (x, r)) = curveVelocity I (fun s ↦ φ (s, r)) x := by
      filter_upwards [hc2.eventually h.fst_eq, hc2.eventually hφ] with s hs hs'
      rw [hs]; exact (h1 (x, s) hs').symm
    rw [h.fst_eq.self_of_nhds, h.snd_eq.self_of_nhds]
    rw [h1 (x, y) hφ.self_of_nhds] at h3
    rw [h2 (x, y) hφ.self_of_nhds] at h4
    refine h3.symm.trans (Eq.trans ?_ h4)
    rw [alongCurve_congr _ _ _ h5, alongCurve_congr _ _ _ h6]
    have : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (alongCurve_curveVelocity_comm (leviCivitaConnection I M)
      ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
      (f := fun s r ↦ φ (s, r)) (u := x) (v := y) (h.contMDiffAt.of_le (by simp))).symm

end Existence

section Uniqueness

variable [I.Boundaryless] [IsManifold I ∞ M]

variable (I) in
/-- The vector field with constant coordinates `w` in the chart at `p`. -/
private def coordField (p : M) (w : E) (x : M) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) p).symm x w

omit [I.Boundaryless] in
private theorem coordField_self (p : M) (w : E) : coordField I p w p = w :=
  TangentBundle.trivializationAt_symm_apply_self p w

omit [I.Boundaryless] in
private theorem smoothFieldAt_coordField (p : M) (w : E) : SmoothFieldAt I (coordField I p w) p := by
  refine (contMDiffAt_section_iff p).2 ((contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_)
  have hp := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) p
  filter_upwards [(trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds hp] with x hx
  exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) p).apply_mk_symm hx w)

private theorem coordField_symm {p : M} {e : E} (he : e ∈ (extChartAt I p).target) (w : E) :
    coordField I p w ((extChartAt I p).symm e) = coordVector I (extChartAt I p).symm e w := by
  have hs := (extChartAt I p).map_target he
  rw [extChartAt_source] at hs
  have h := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := I) hs
  rw [(extChartAt I p).right_inv he, I.range_eq_univ, mfderivWithin_univ] at h
  have hb : (extChartAt I p).symm e ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [coordField, ← (trivializationAt E (TangentSpace I) p).symmL_apply (R := ℝ) hb w, h]
  rfl

/-- The coordinate vectors of the affine map `z ↦ x + A z` followed by the inverse of a chart. -/
private theorem coordVector_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : M}
    (A : F →L[ℝ] E) {e : E} {z : F} (he : e + A z ∈ (extChartAt I p).target) (v : F) :
    coordVector I (fun z ↦ (extChartAt I p).symm (e + A z)) z v =
      coordField I p (A v) ((extChartAt I p).symm (e + A z)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (e + A z) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds he)).mdifferentiableAt (by simp)
  have h2 : HasFDerivAt (fun z ↦ e + A z) A z := A.hasFDerivAt.const_add e
  rw [coordField_symm he]
  have h3 := coordVector_comp (φ := (extChartAt I p).symm) (ψ := fun z ↦ e + A z) h1
    h2.differentiableAt v
  rw [h2.fderiv] at h3
  exact h3

omit [IsManifold I ∞ M] in
private theorem eventually_mem_target {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : M)
    (A : F →L[ℝ] E) : ∀ᶠ z in 𝓝 (0 : F), extChartAt I p p + A z ∈ (extChartAt I p).target := by
  have h : ContinuousAt (fun z ↦ extChartAt I p p + A z) 0 := by fun_prop
  refine h.eventually ((isOpen_extChartAt_target p).mem_nhds ?_)
  simp only [map_zero, add_zero]
  exact mem_extChartAt_target p

private theorem contMDiffAt_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : M)
    (A : F →L[ℝ] E) :
    ContMDiffAt 𝓘(ℝ, F) I ∞ (fun z ↦ (extChartAt I p).symm (extChartAt I p p + A z)) 0 :=
  ContMDiffAt.comp (g := (extChartAt I p).symm) (0 : F)
    ((contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds
      (eventually_mem_target p A).self_of_nhds))
    (contDiff_const.add A.contDiff).contMDiff.contMDiffAt

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem affine_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : M)
    (A : F →L[ℝ] E) : (extChartAt I p).symm (extChartAt I p p + A 0) = p := by
  rw [map_zero, add_zero, extChartAt_to_inv]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {D D' : ∀ γ : ℝ → M, (∀ t, TangentSpace I (γ t)) → ∀ t, TangentSpace I (γ t)}
  {nabla nabla' : ∀ p : M, TangentSpace I p → (∀ x : M, TangentSpace I x) → TangentSpace I p}

/-- Symmetry for the coordinate fields of a chart. -/
private theorem nabla_coordField_comm (h : IsCovariantDifferentiation I D nabla) (p : M) (u w : E) :
    nabla p (coordField I p u p) (coordField I p w) =
      nabla p (coordField I p w p) (coordField I p u) := by
  set A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have h1 : A (1, 0) = u := by simp [A]
  have h2 : A (0, 1) = w := by simp [A]
  have h0 := affine_zero (I := I) p A
  have key := h.symm (V := coordField I p u) (W := coordField I p w) (q := 0)
    (φ := fun z ↦ (extChartAt I p).symm (extChartAt I p p + A z))
    (by rw [h0]; exact smoothFieldAt_coordField p u) (by rw [h0]; exact smoothFieldAt_coordField p w)
    ⟨contMDiffAt_affine p A, (eventually_mem_target p A).mono fun z hz ↦ by
        rw [coordVector_affine A hz, h1],
      (eventually_mem_target p A).mono fun z hz ↦ by rw [coordVector_affine A hz, h2]⟩
  beta_reduce at key
  rwa [h0] at key

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- A coordinate line with a given velocity. -/
private theorem exists_curve (p : M) (u : E) : ∃ c : ℝ → M, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 ∧ c 0 = p ∧
    curveVelocity I c 0 = coordField I p u (c 0) := by
  set A : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight u
  have h1 : A 1 = u := by simp [A]
  refine ⟨fun t ↦ (extChartAt I p).symm (extChartAt I p p + A t), contMDiffAt_affine p A,
    affine_zero p A, ?_⟩
  have h2 := coordVector_affine (I := I) A (eventually_mem_target p A).self_of_nhds 1
  rw [h1] at h2
  refine Eq.trans ?_ h2
  rw [curveVelocity_apply]; rfl

/-- The product rule for the coordinate fields of a chart. -/
private theorem exists_inner_nabla_coordField (p : M) (u w z : E) : ∃ d : ℝ,
    ∀ D nabla, IsCovariantDifferentiation I (M := M) D nabla →
      inner ℝ (nabla p (coordField I p u p) (coordField I p w)) (coordField I p z p) +
        inner ℝ (coordField I p w p) (nabla p (coordField I p u p) (coordField I p z)) = d := by
  obtain ⟨c, hcs, h0, hv⟩ := exists_curve (I := I) p u
  have hs (w : E) : SmoothFieldAt I (coordField I p w) (c 0) := by
    rw [h0]; exact smoothFieldAt_coordField p w
  refine ⟨deriv (fun s ↦ inner ℝ (coordField I p w (c s)) (coordField I p z (c s))) 0,
    fun D nabla h ↦ ?_⟩
  have key := (h.inner ((hs w).smoothAlongAt hcs) ((hs z).smoothAlongAt hcs)).deriv
  rw [h.restrict hcs (hs w), h.restrict hcs (hs z), hv] at key
  rw [key, h0]

private theorem inner_sub_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A A' B B' W Z : V} {d : ℝ} (h : inner ℝ A Z + inner ℝ W B = d)
    (h' : inner ℝ A' Z + inner ℝ W B' = d) : inner ℝ (A - A') Z = -inner ℝ (B - B') W := by
  rw [inner_sub_left, inner_sub_left, real_inner_comm W B, real_inner_comm W B']
  linarith

private theorem eq_zero_of_symm {α : Type*} {a : α → α → α → ℝ} (h1 : ∀ u w z, a u w z = -a u z w)
    (h2 : ∀ u w z, a u w z = a w u z) (u w z : α) : a u w z = 0 := by
  linarith [h1 u w z, h2 u z w, h1 z u w, h2 z w u, h1 w z u, h2 w u z]

private theorem nabla_coordField_eq (h : IsCovariantDifferentiation I D nabla)
    (h' : IsCovariantDifferentiation I D' nabla') (p : M) (T : TangentSpace I p) (w : E) :
    nabla p T (coordField I p w) = nabla' p T (coordField I p w) := by
  have key := eq_zero_of_symm (α := E) (a := fun u w z : E ↦
    inner ℝ (nabla p (coordField I p u p) (coordField I p w) -
      nabla' p (coordField I p u p) (coordField I p w)) (coordField I p z p))
    (fun u w z ↦ by
      obtain ⟨d, hd⟩ := exists_inner_nabla_coordField (I := I) p u w z
      exact inner_sub_eq (V := TangentSpace I p) (hd D nabla h) (hd D' nabla' h'))
    (fun u w z ↦ by
      rw [nabla_coordField_comm h, nabla_coordField_comm h'])
  have h1 := key T w (nabla p T (coordField I p w) - nabla' p T (coordField I p w))
  have hT : coordField I p T p = T := coordField_self (I := I) p T
  have hZ : coordField I p (nabla p T (coordField I p w) - nabla' p T (coordField I p w)) p =
    nabla p T (coordField I p w) - nabla' p T (coordField I p w) := coordField_self (I := I) p _
  beta_reduce at h1
  rw [hT, hZ] at h1
  exact sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 h1)

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem smoothAlongAt_iff {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) :
    SmoothAlongAt I γ V t ↔ ContDiffAt ℝ ∞ (sectionCoord ℝ (F := E) γ V (γ t)) t := by
  have := contDiffWithinAt_sectionCoord_iff (I := I) (n := ∞) (F := E) (s := univ) (x := γ t) γ V
    hγ.contMDiffWithinAt (FiberBundle.mem_baseSet_trivializationAt' (γ t))
  rw [contDiffWithinAt_univ, contMDiffWithinAt_univ] at this
  exact this.symm

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem SmoothAlongAt.smul {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hV : SmoothAlongAt I γ V t) {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    SmoothAlongAt I γ (fun s ↦ f s • V s) t := by
  have h1 := (smoothAlongAt_iff hV.contMDiffAt).1 hV
  refine (smoothAlongAt_iff hV.contMDiffAt).2 ?_
  rw [sectionCoord_fun_smul]
  exact ContDiffAt.smul hf h1

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem SmoothAlongAt.add {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (hV : SmoothAlongAt I γ V t) (hW : SmoothAlongAt I γ W t) :
    SmoothAlongAt I γ (fun s ↦ V s + W s) t := by
  have h1 := (smoothAlongAt_iff hV.contMDiffAt).1 hV
  have h2 := (smoothAlongAt_iff hV.contMDiffAt).1 hW
  refine (smoothAlongAt_iff hV.contMDiffAt).2 ?_
  rw [sectionCoord_fun_add]
  exact ContDiffAt.add h1 h2

omit [I.Boundaryless] in
private theorem along_add (h : IsCovariantDifferentiation I D nabla) {γ : ℝ → M}
    {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ} (hV : SmoothAlongAt I γ V t)
    (hW : SmoothAlongAt I γ W t) : D γ (fun s ↦ V s + W s) t = D γ V t + D γ W t := by
  simpa only [one_smul] using h.linear hV hW 1 1

omit [I.Boundaryless] in
/-- The derivatives along curves are local. -/
private theorem along_congr (h : IsCovariantDifferentiation I D nabla) {γ : ℝ → M}
    {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ} (hV : SmoothAlongAt I γ V t)
    (hW : SmoothAlongAt I γ W t) (hVW : ∀ᶠ s in 𝓝 t, V s = W s) : D γ V t = D γ W t := by
  classical
  have hW' := hW.smul (contDiffAt_const (c := (-1 : ℝ)))
  have hU := hV.add hW'
  have h1 := along_add h hV hW'
  have h2 := h.smul hW (contDiffAt_const (c := (-1 : ℝ)))
  set f : ℝ → ℝ := fun s ↦ if V s = W s then 0 else 1 with hf
  have hf0 : f =ᶠ[𝓝 t] fun _ ↦ 0 := hVW.mono fun s hs ↦ by simp [hf, hs]
  have h3 := h.smul hU (contDiffAt_const.congr_of_eventuallyEq hf0)
  have h4 : (fun s ↦ f s • (V s + (-1 : ℝ) • W s)) = fun s ↦ V s + (-1 : ℝ) • W s :=
    funext fun s ↦ by
      by_cases hs : V s = W s
      · simp [hs]
      · simp [hf, hs]
  rw [h4, hf0.deriv_eq, hf0.eq_of_nhds, deriv_const, zero_smul, zero_smul, add_zero, h1, h2,
    deriv_const, zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg] at h3
  exact sub_eq_zero.1 h3

omit [I.Boundaryless] in
/-- The derivative of a linear combination of coordinate fields. -/
private theorem along_sum (h : IsCovariantDifferentiation I D nabla) {ι : Type*} (A : Finset ι)
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) t) (w : ι → E) :
    SmoothAlongAt I γ (fun s ↦ ∑ i ∈ A, f i s • coordField I (γ t) (w i) (γ s)) t ∧
    D γ (fun s ↦ ∑ i ∈ A, f i s • coordField I (γ t) (w i) (γ s)) t =
      ∑ i ∈ A, (f i t • nabla (γ t) (curveVelocity I γ t) (coordField I (γ t) (w i)) +
        deriv (f i) t • coordField I (γ t) (w i) (γ t)) := by
  classical
  have hs (w : E) : SmoothAlongAt I γ (fun s ↦ coordField I (γ t) w (γ s)) t :=
    (smoothFieldAt_coordField (γ t) w).smoothAlongAt hγ
  induction A using Finset.induction_on with
  | empty =>
    have h1 : SmoothAlongAt I γ (fun s ↦ (0 : ℝ) • coordField I (γ t) 0 (γ s)) t :=
      (hs 0).smul contDiffAt_const
    have h2 := h.smul (hs 0) (contDiffAt_const (c := (0 : ℝ)))
    simp only [zero_smul, deriv_const, add_zero] at h1 h2
    simpa only [Finset.sum_empty] using ⟨h1, h2⟩
  | insert i A hi ih =>
    have h1 := (hs (w i)).smul (hf i)
    simp only [Finset.sum_insert hi]
    refine ⟨h1.add ih.1, ?_⟩
    rw [along_add h h1 ih.1, ih.2, h.smul (hs (w i)) (hf i),
      h.restrict hγ (smoothFieldAt_coordField _ _)]

/-- **Uniqueness of the covariant derivative along curves**: two operations with the properties of
covariant differentiation agree on smooth fields along curves. -/
theorem IsCovariantDifferentiation.along_eq [FiniteDimensional ℝ E]
    (h : IsCovariantDifferentiation I D nabla) (h' : IsCovariantDifferentiation I D' nabla')
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {t : ℝ} (hV : SmoothAlongAt I γ V t) :
    D γ V t = D' γ V t := by
  have hγ := hV.contMDiffAt
  set b := Module.finBasis ℝ E
  set f := fun i s ↦ b.repr (sectionCoord ℝ (F := E) γ V (γ t) s) i
  have hf (i) : ContDiffAt ℝ ∞ (f i) t :=
    (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp t ((smoothAlongAt_iff hγ).1 hV)
  have hp := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) (γ t)
  have hsum : ∀ᶠ s in 𝓝 t, V s = ∑ i, f i s • coordField I (γ t) (b i) (γ s) := by
    filter_upwards [hγ.continuousAt.eventually
      ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hp)] with s hs
    have h1 (w : E) : coordField I (γ t) w (γ s) =
        (trivializationAt E (TangentSpace I) (γ t)).symmL ℝ (γ s) w :=
      ((trivializationAt E (TangentSpace I) (γ t)).symmL_apply (R := ℝ) hs w).symm
    simp only [h1, ← map_smul, ← map_sum]
    rw [b.sum_repr, sectionCoord_apply,
      (trivializationAt E (TangentSpace I) (γ t)).symmL_continuousLinearMapAt (R := ℝ) hs]
  obtain ⟨h1, h2⟩ := along_sum h Finset.univ hγ hf b
  obtain ⟨-, h3⟩ := along_sum h' Finset.univ hγ hf b
  rw [along_congr h hV h1 hsum, along_congr h' hV h1 hsum, h2, h3]
  simp only [nabla_coordField_eq h h']

/-- **Uniqueness of the covariant derivative of vector fields** (the lemma of Levi-Civita): two
operations with the properties of covariant differentiation agree on smooth fields. -/
theorem IsCovariantDifferentiation.nabla_eq [FiniteDimensional ℝ E]
    (h : IsCovariantDifferentiation I D nabla) (h' : IsCovariantDifferentiation I D' nabla')
    {p : M} (T : TangentSpace I p) {W : ∀ x : M, TangentSpace I x} (hW : SmoothFieldAt I W p) :
    nabla p T W = nabla' p T W := by
  obtain ⟨c, hc, h0, hv⟩ := exists_curve (I := I) p T
  have hW' : SmoothFieldAt I W (c 0) := by rwa [h0]
  have key := h.along_eq h' (hW'.smoothAlongAt hc)
  rw [h.restrict hc hW', h'.restrict hc hW', hv] at key
  have h1 : ∀ y, y = p → nabla y (coordField I p T y) W = nabla' y (coordField I p T y) W →
      nabla p T W = nabla' p T W := by
    rintro y rfl h2
    have hT : coordField I y T y = T := coordField_self (I := I) y T
    rwa [hT] at h2
  exact h1 _ h0 key

end Uniqueness

end TopComb.RiemannianMetrics
