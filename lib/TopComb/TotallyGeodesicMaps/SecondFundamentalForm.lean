module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.NormalBundle
public import TopComb.TotallyGeodesicMaps.FieldsInCoordinates
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory

/-!
# The second fundamental form and totally geodesic maps

Let `f : N → M` be a smooth map of Riemannian manifolds that preserves the lengths of tangent
vectors, for example the inclusion of a submanifold with the induced metric. The second fundamental
form of `f` at `p` is the bilinear map `secondFundamentalForm I' I f p` on the tangent space of `N`
with values in the normal space of `f`. It is the normal component of the covariant derivative in
`M` of a field that is tangent to `N` (`starProjection_alongCurve`).

* `secondFundamentalForm_comm`, `secondFundamentalForm_add_right`,
  `secondFundamentalForm_smul_right`: it is symmetric and bilinear.
* `starProjection_acceleration_comp`: the normal component of the acceleration of `f ∘ c` is
  `secondFundamentalForm I' I f (c t) c' c'`; `acceleration_comp_of_acceleration_eq_zero`: if `c` is
  a geodesic, then this is the whole acceleration.
* `forall_secondFundamentalForm_eq_zero_iff`: **the second fundamental form vanishes if and only if
  `f` maps the geodesics of `N` to geodesics of `M`**.
* `secondFundamentalForm_eq_zero_iff_principalCurvature`: the form vanishes if and only if all
  principal curvatures are zero.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Remark 3.6.8.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.TotallyGeodesicMaps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {f : N → M} {p : N}

variable (I' I) in
/-- The **second fundamental form** of a map `f : N → M` into a Riemannian manifold at `p`: the
normal component of the covariant Hessian of `f` in the canonical chart at `p`. -/
def secondFundamentalForm (f : N → M) (p : N) (u v : TangentSpace I' p) : TangentSpace I (f p) :=
  (orthogonalNormalSpace I' I f p).starProjection
    (coordHessian I (f ∘ (extChartAt I' p).symm) (extChartAt I' p p) u v : E)

omit [IsManifold I' ∞ N] [FiniteDimensional ℝ E'] in
private theorem extChartAt_target_mem (p : N) : (extChartAt I' p).target ∈ 𝓝 (extChartAt I' p p) :=
  extChartAt_target_mem_nhds p

omit [FiniteDimensional ℝ E'] in
private theorem contMDiffAt_symm (p : N) {z : E'} (hz : z ∈ (extChartAt I' p).target) :
    ContMDiffAt 𝓘(ℝ, E') I' ∞ (extChartAt I' p).symm z :=
  (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffAt_comp_symm (hf : ContMDiff I' I ∞ f) (p : N) {z : E'}
    (hz : z ∈ (extChartAt I' p).target) :
    ContMDiffAt 𝓘(ℝ, E') I ∞ (f ∘ (extChartAt I' p).symm) z :=
  (hf _).comp z (contMDiffAt_symm p hz)

/-- **The Gauss formula.** For a field `V` along a curve `c` in `N`, the normal component of the
covariant derivative of the field `df(V)` along `f ∘ c` is the second fundamental form of `c'` and
`V`. -/
theorem starProjection_alongCurve (hf : ContMDiff I' I ∞ f) {c : ℝ → N}
    {V : ∀ r, TangentSpace I' (c r)} {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) I' 2 c t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E') c V (c t)) t) :
    (orthogonalNormalSpace I' I f (c t)).starProjection
        (alongCurve (leviCivitaConnection I M) (f ∘ c) (fun r ↦ mfderiv I' I f (c r) (V r)) t) =
      secondFundamentalForm I' I f (c t) (curveVelocity I' c t) (V t) := by
  set q := c t with hq
  set φ := (extChartAt I' q).symm
  set x : ℝ → E' := extChartAt I' q ∘ c with hx
  set v : ℝ → E' := sectionCoord ℝ (F := E') c V q with hv
  have hsrc : ∀ᶠ r in 𝓝 t, c r ∈ (extChartAt I' q).source :=
    hc.continuousAt.eventually (extChartAt_source_mem_nhds (I := I') q)
  have hxt : x t = extChartAt I' q q := rfl
  have hx2 : ContDiffAt ℝ 2 x t := by
    refine ContMDiffAt.contDiffAt ?_
    exact ContMDiffAt.comp (g := extChartAt I' q) t contMDiffAt_extChartAt hc
  have hψ : ContMDiffAt 𝓘(ℝ, E') I 2 (f ∘ φ) (x t) :=
    (contMDiffAt_comp_symm hf q (hxt ▸ mem_extChartAt_target q)).of_le (by norm_cast)
  -- the field in coordinates
  have hfield : ∀ᶠ r in 𝓝 t, (mfderiv I' I f (c r) (V r) : E) =
      coordVector I (f ∘ φ) (x r) (v r) := by
    filter_upwards [hsrc] with r hr
    have h1 : φ (x r) = c r := (extChartAt I' q).left_inv hr
    have hxr : x r ∈ (extChartAt I' q).target := (extChartAt I' q).map_source hr
    have hr' : c r ∈ (chartAt H' q).source := by rwa [extChartAt_source] at hr
    have h2 : (mfderiv 𝓘(ℝ, E') I' φ (x r) (v r) : E') = V r := by
      have h3 := (trivializationAt E' (TangentSpace I') q).symmL_continuousLinearMapAt (R := ℝ)
        (by simpa using hr') (V r)
      rw [TangentBundle.symmL_trivializationAt hr', I'.range_eq_univ, mfderivWithin_univ] at h3
      rw [hv, sectionCoord_apply]
      exact h3
    have h4 : (coordVector I (f ∘ φ) (x r) (v r) : E) =
        mfderiv I' I f (φ (x r)) (mfderiv 𝓘(ℝ, E') I' φ (x r) (v r)) := by
      rw [coordVector_apply, mfderiv_comp (x r) ((hf _).mdifferentiableAt (by simp))
        ((contMDiffAt_symm q hxr).mdifferentiableAt (by simp))]
      rfl
    have key {a b : N} (hab : a = b) (A : TangentSpace I' a) (B : TangentSpace I' b)
        (h : (A : E') = B) : (mfderiv I' I f a A : E) = mfderiv I' I f b B := by
      subst hab; exact congrArg _ h
    exact (key h1.symm _ _ h2.symm).trans h4.symm
  have h5 := eq_of_heq (alongCurve_congr_heq (leviCivitaConnection I M) (t := t) (γ := f ∘ c)
    (δ := (f ∘ φ) ∘ x) (fun r ↦ mfderiv I' I f (c r) (V r))
    (W := fun r ↦ coordVector I (f ∘ φ) (x r) (v r)) (by
      filter_upwards [hsrc] with r hr
      exact congrArg f ((extChartAt I' q).left_inv hr).symm)
    (hfield.mono fun r hr ↦ heq_of_eq hr))
  have h6 := alongCurve_coordVector hψ hx2 hV
  -- the velocity and the field at the time `t`
  have hvt : v t = V t := by
    rw [hv, sectionCoord_apply]
    exact continuousLinearMapAt_trivializationAt_self (I := I') q (V t)
  have hxt' : deriv x t = curveVelocity I' c t := by
    have h := derivWithin_extChartAt_comp (I := I') c (x := q) (s := univ) (t := t)
      (w := curveVelocity I' c t) (mem_baseSet_trivializationAt E' (TangentSpace I') (c t))
      uniqueDiffWithinAt_univ
      (hasMFDerivAt_curveVelocity (hc.mdifferentiableAt two_ne_zero)).hasMFDerivWithinAt
    rw [derivWithin_univ] at h
    exact h.trans (continuousLinearMapAt_trivializationAt_self (I := I') q _)
  -- the tangential term
  have h7 : (coordVector I (f ∘ φ) (x t) (deriv v t) : E) = mfderiv I' I f q (deriv v t) := by
    have h8 := (hf (φ (extChartAt I' q q))).mdifferentiableAt (n := ∞) (by simp)
    rw [coordVector_apply, hxt, mfderiv_comp _ h8
      (hasMFDerivAt_extChartAt_symm_self (I := I') q).mdifferentiableAt,
      (hasMFDerivAt_extChartAt_symm_self (I := I') q).mfderiv]
    have key {a : N} (ha : a = q) (A : E') :
        (mfderiv I' I f a A : E) = mfderiv I' I f q A := by subst ha; rfl
    exact key (extChartAt_to_inv q) _
  let B : TangentSpace I (f q) :=
    (coordHessian I (f ∘ φ) (extChartAt I' q q) (curveVelocity I' c t) (V t) : E)
  have h9 : (alongCurve (leviCivitaConnection I M) (f ∘ c)
      (fun r ↦ mfderiv I' I f (c r) (V r)) t : TangentSpace I (f q)) =
      mfderiv I' I f q (deriv v t) + B := by
    refine h5.trans (h6.trans ?_)
    rw [hxt', hvt]
    exact congrArg₂ (fun a b : E ↦ a + b) h7 rfl
  refine (congrArg _ h9).trans ?_
  rw [map_add, starProjection_orthogonalNormalSpace_mfderiv, zero_add]
  rfl

/-! ### Algebraic properties -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffAt_two (hf : ContMDiff I' I ∞ f) (p : N) :
    ContMDiffAt 𝓘(ℝ, E') I 2 (f ∘ (extChartAt I' p).symm) (extChartAt I' p p) :=
  (contMDiffAt_comp_symm hf p (mem_extChartAt_target p)).of_le (by norm_cast)

/-- **The second fundamental form is symmetric.** -/
theorem secondFundamentalForm_comm (hf : ContMDiff I' I ∞ f) (p : N) (u v : TangentSpace I' p) :
    secondFundamentalForm I' I f p u v = secondFundamentalForm I' I f p v u :=
  congrArg (fun w : E ↦ (orthogonalNormalSpace I' I f p).starProjection (w : TangentSpace I (f p)))
    (coordHessian_comm (contMDiffAt_two hf p) u v)

theorem secondFundamentalForm_add_right (hf : ContMDiff I' I ∞ f) (p : N)
    (u v w : TangentSpace I' p) : secondFundamentalForm I' I f p u (v + w) =
      secondFundamentalForm I' I f p u v + secondFundamentalForm I' I f p u w :=
  (congrArg (fun w : E ↦ (orthogonalNormalSpace I' I f p).starProjection
    (w : TangentSpace I (f p))) (coordHessian_add_right (contMDiffAt_two hf p) u v w)).trans
      (map_add _ _ _)

omit [IsManifold I' ∞ N] [I'.Boundaryless] in
theorem secondFundamentalForm_smul_right (p : N) (a : ℝ) (u v : TangentSpace I' p) :
    secondFundamentalForm I' I f p u (a • v) = a • secondFundamentalForm I' I f p u v :=
  (congrArg (fun w : E ↦ (orthogonalNormalSpace I' I f p).starProjection
    (w : TangentSpace I (f p))) (coordHessian_smul_right (F := E') a u v)).trans (map_smul _ _ _)

omit [IsManifold I' ∞ N] [I'.Boundaryless] in
/-- The values of the second fundamental form are normal vectors. -/
theorem secondFundamentalForm_mem (p : N) (u v : TangentSpace I' p) :
    secondFundamentalForm I' I f p u v ∈ orthogonalNormalSpace I' I f p :=
  Submodule.starProjection_apply_mem _ _

/-- The second fundamental form vanishes at `p` if it vanishes for equal arguments. -/
theorem secondFundamentalForm_eq_zero_of_forall_self (hf : ContMDiff I' I ∞ f) (p : N)
    (h : ∀ u, secondFundamentalForm I' I f p u u = 0) (u v : TangentSpace I' p) :
    secondFundamentalForm I' I f p u v = 0 := by
  have h1 := h (u + v)
  rw [secondFundamentalForm_add_right hf, secondFundamentalForm_comm hf p (u + v) u,
    secondFundamentalForm_comm hf p (u + v) v, secondFundamentalForm_add_right hf,
    secondFundamentalForm_add_right hf, h, h, zero_add, add_zero,
    secondFundamentalForm_comm hf p v u, ← two_smul ℝ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-! ### Accelerations and geodesics -/

/-- The normal component of the acceleration of `f ∘ c`. -/
theorem starProjection_acceleration_comp (hf : ContMDiff I' I ∞ f) {c : ℝ → N} {t : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) I' 2 c t) :
    (orthogonalNormalSpace I' I f (c t)).starProjection
        (acceleration (leviCivitaConnection I M) (f ∘ c) t) =
      secondFundamentalForm I' I f (c t) (curveVelocity I' c t) (curveVelocity I' c t) := by
  rw [← starProjection_alongCurve hf hc hc.differentiableAt_sectionCoord_curveVelocity,
    acceleration_def]
  refine congrArg _ (alongCurve_congr _ _ _ ?_)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hc] with r hr
  have h := curveVelocityWithin_map (s := univ) ((hf (c r)).mdifferentiableAt (by simp))
    uniqueDiffWithinAt_univ (hr.mdifferentiableAt two_ne_zero).mdifferentiableWithinAt
  rwa [curveVelocityWithin_univ, curveVelocityWithin_univ] at h

variable [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)]

/-- **The tangential component of the acceleration of `f ∘ c`** is the acceleration of `c` in the
induced metric. -/
theorem inner_acceleration_comp (hf : ContMDiff I' I ∞ f)
    (hg : ∀ x (u v : TangentSpace I' x),
      inner ℝ (mfderiv I' I f x u) (mfderiv I' I f x v) = (inner ℝ u v : ℝ))
    {c : ℝ → N} {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) I' 2 c t) (w : TangentSpace I' (c t)) :
    inner ℝ (acceleration (leviCivitaConnection I M) (f ∘ c) t) (mfderiv I' I f (c t) w) =
      (inner ℝ (acceleration (leviCivitaConnection I' N) c t) w : ℝ) := by
  revert w
  set q := c t with hq
  intro w
  set φ := (extChartAt I' q).symm
  set x : ℝ → E' := extChartAt I' q ∘ c with hx
  have hsrc : ∀ᶠ r in 𝓝 t, c r ∈ (extChartAt I' q).source :=
    hc.continuousAt.eventually (extChartAt_source_mem_nhds (I := I') q)
  have hxt : x t = extChartAt I' q q := rfl
  have hx2 : ContDiffAt ℝ 2 x t := by
    refine ContMDiffAt.contDiffAt ?_
    exact ContMDiffAt.comp (g := extChartAt I' q) t contMDiffAt_extChartAt hc
  have hmem := mem_extChartAt_target (I := I') q
  have hvec {z : E'} (hz : z ∈ (extChartAt I' q).target) (u : E') :
      coordVector I (f ∘ φ) z u = mfderiv I' I f (φ z) (coordVector I' φ z u) := by
    rw [coordVector_apply, mfderiv_comp z ((hf _).mdifferentiableAt (by simp))
      ((contMDiffAt_symm q hz).mdifferentiableAt (by simp))]
    rfl
  have hmet {z : E'} (hz : z ∈ (extChartAt I' q).target) (u v : E') :
      coordMetric I (f ∘ φ) z u v = coordMetric I' φ z u v := by
    rw [coordMetric, coordMetric, hvec hz, hvec hz]
    exact hg _ _ _
  have h1 := hasDerivAt_coordMetric_deriv (φ := φ) (c := x) (t := t)
    ((contMDiffAt_symm q hmem).of_le (by norm_cast)) hx2 w
  have h2 := hasDerivAt_coordMetric_deriv (φ := f ∘ φ) (c := x) (t := t)
    (contMDiffAt_two hf q) hx2 w
  have h3 : (fun r ↦ coordMetric I (f ∘ φ) (x r) (deriv x r) w) =ᶠ[𝓝 t]
      fun r ↦ coordMetric I' φ (x r) (deriv x r) w := by
    filter_upwards [hsrc] with r hr
    exact hmet ((extChartAt I' q).map_source hr) _ _
  have h4 : (fun z ↦ coordMetric I (f ∘ φ) z (deriv x t) (deriv x t)) =ᶠ[𝓝 (x t)]
      fun z ↦ coordMetric I' φ z (deriv x t) (deriv x t) := by
    filter_upwards [extChartAt_target_mem_nhds (I := I') q] with z hz
    exact hmet hz _ _
  have h5 := h2.unique (h1.congr_of_eventuallyEq h3)
  rw [h4.fderiv_eq, add_left_inj] at h5
  have e1 : φ ∘ x =ᶠ[𝓝 t] c := by
    filter_upwards [hsrc] with r hr
    exact (extChartAt I' q).left_inv hr
  have e2 : (f ∘ φ) ∘ x =ᶠ[𝓝 t] f ∘ c := e1.fun_comp f
  have h6 : (coordVector I' φ (x t) w : E') = w := by
    exact congrArg (fun L : E' →L[ℝ] E' ↦ L w)
      (hasMFDerivAt_extChartAt_symm_self (I := I') q).mfderiv
  have h7 : (coordVector I (f ∘ φ) (x t) w : E) = mfderiv I' I f q w := by
    refine (hvec hmem w).trans ?_
    have key {a b : N} (hab : a = b) (A : TangentSpace I' a) (B : TangentSpace I' b)
        (h : (A : E') = B) : (mfderiv I' I f a A : E) = mfderiv I' I f b B := by
      subst hab; exact congrArg _ h
    exact key (extChartAt_to_inv q) _ _ h6
  have h8 := inner_congr_point e2.self_of_nhds (e2.acceleration_eq (leviCivitaConnection I M)) h7
  have h9 := inner_congr_point e1.self_of_nhds (e1.acceleration_eq (leviCivitaConnection I' N)) h6
  exact h8.symm.trans (h5.trans h9)

/-- If `c` is a geodesic of the induced metric at the time `t`, then the acceleration of `f ∘ c` is
normal, and it is the second fundamental form of the velocity. -/
theorem acceleration_comp_of_acceleration_eq_zero (hf : ContMDiff I' I ∞ f)
    (hg : ∀ x (u v : TangentSpace I' x),
      inner ℝ (mfderiv I' I f x u) (mfderiv I' I f x v) = (inner ℝ u v : ℝ))
    {c : ℝ → N} {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) I' 2 c t)
    (h : acceleration (leviCivitaConnection I' N) c t = 0) :
    acceleration (leviCivitaConnection I M) (f ∘ c) t =
      secondFundamentalForm I' I f (c t) (curveVelocity I' c t) (curveVelocity I' c t) := by
  rw [← starProjection_acceleration_comp hf hc, eq_comm, Submodule.starProjection_eq_self_iff]
  refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
  have := inner_acceleration_comp hf hg hc u
  rw [h, inner_zero_left, real_inner_comm] at this
  exact this

/-- **The second fundamental form of an isometric immersion vanishes if and only if geodesics of the
induced metric are geodesics of the ambient space** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Remark 3.6.8). -/
theorem forall_secondFundamentalForm_eq_zero_iff [T2Space N] (hf : ContMDiff I' I ∞ f)
    (hg : ∀ x (u v : TangentSpace I' x),
      inner ℝ (mfderiv I' I f x u) (mfderiv I' I f x v) = (inner ℝ u v : ℝ)) :
    (∀ p u v, secondFundamentalForm I' I f p u v = 0) ↔
      ∀ (c : ℝ → N) (s : Set ℝ), IsOpen s → IsGeodesicCurveOn I' c s →
        IsGeodesicCurveOn I (f ∘ c) s := by
  constructor
  · intro h c s hs hc
    obtain ⟨h1, h2⟩ := (isGeodesicCurveOn_iff_of_isOpen hs).1 hc
    refine (isGeodesicCurveOn_iff_of_isOpen hs).2 ⟨(hf.of_le (by norm_cast)).comp_contMDiffOn h1,
      fun t ht ↦ ?_⟩
    rw [acceleration_comp_of_acceleration_eq_zero hf hg (h1.contMDiffAt (hs.mem_nhds ht))
      (h2 t ht), h]
  · intro h p
    refine secondFundamentalForm_eq_zero_of_forall_self hf p fun u ↦ ?_
    have hs := isOpen_geodesicInterval (I := I') (M := N) (p := p) (v := u)
    have hγ := isGeodesicCurveOnFrom_maximalGeodesic (I := I') p u
    have h0 := hγ.zero_mem
    obtain ⟨h1, h2⟩ := (isGeodesicCurveOn_iff_of_isOpen hs).1 hγ.isGeodesicCurveOn
    have h3 := ((isGeodesicCurveOn_iff_of_isOpen hs).1 (h _ _ hs hγ.isGeodesicCurveOn)).2 0 h0
    rw [acceleration_comp_of_acceleration_eq_zero hf hg (h1.contMDiffAt (hs.mem_nhds h0))
      (h2 0 h0)] at h3
    have h4 := hγ.initial_eq
    rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds h0)] at h4
    have key {a b : N} {A : TangentSpace I' a} {B : TangentSpace I' b}
        (hAB : TotalSpace.mk' E' a A = TotalSpace.mk' E' b B)
        (hA : secondFundamentalForm I' I f a A A = 0) : secondFundamentalForm I' I f b B B = 0 := by
      cases hAB; exact hA
    exact key h4 h3

/-! ### Principal curvatures -/

variable (I' I) in
/-- The number `κ` is a **principal curvature** of `f` at `p` with respect to the vector `ν`: the
symmetric bilinear form `⟪II(u, v), ν⟫` has the eigenvalue `κ`. -/
def IsPrincipalCurvature (f : N → M) (p : N) (ν : TangentSpace I (f p)) (κ : ℝ) : Prop :=
  ∃ u : TangentSpace I' p, u ≠ 0 ∧
    ∀ v, inner ℝ (secondFundamentalForm I' I f p u v) ν = κ * inner ℝ u v

omit [IsContMDiffRiemannianBundle I' ∞ E' (fun x : N ↦ TangentSpace I' x)] in
/-- **The second fundamental form vanishes at `p` if and only if all principal curvatures with
respect to the normal vectors at `p` are zero.** -/
theorem secondFundamentalForm_eq_zero_iff_principalCurvature (hf : ContMDiff I' I ∞ f) (p : N) :
    (∀ u v, secondFundamentalForm I' I f p u v = 0) ↔
      ∀ ν ∈ orthogonalNormalSpace I' I f p, ∀ κ, IsPrincipalCurvature I' I f p ν κ → κ = 0 := by
  constructor
  · rintro h ν - κ ⟨u, hu, h1⟩
    have h2 := h1 u
    rw [h, inner_zero_left, eq_comm, mul_eq_zero] at h2
    exact h2.resolve_right (inner_self_ne_zero.2 hu)
  · intro h
    have : FiniteDimensional ℝ (TangentSpace I' p) := inferInstanceAs (FiniteDimensional ℝ E')
    have : CompleteSpace (TangentSpace I' p) := FiniteDimensional.completeSpace ℝ _
    have key (ν) (hν : ν ∈ orthogonalNormalSpace I' I f p) (u v : TangentSpace I' p) :
        inner ℝ (secondFundamentalForm I' I f p u v) ν = 0 := by
      let B (u : TangentSpace I' p) : TangentSpace I' p →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ inner ℝ (secondFundamentalForm I' I f p u v) ν
          map_add' := fun v w ↦ by rw [secondFundamentalForm_add_right hf, inner_add_left]
          map_smul' := fun a v ↦ by
            rw [secondFundamentalForm_smul_right, real_inner_smul_left]; rfl }
      let A₀ (u : TangentSpace I' p) : TangentSpace I' p :=
        (InnerProductSpace.toDual ℝ _).symm (B u).toContinuousLinearMap
      have hA₀ (u v) : inner ℝ (A₀ u) v = inner ℝ (secondFundamentalForm I' I f p u v) ν :=
        InnerProductSpace.toDual_symm_apply
      let A : TangentSpace I' p →ₗ[ℝ] TangentSpace I' p :=
        { toFun := A₀
          map_add' := fun u w ↦ ext_inner_right ℝ fun v ↦ by
            rw [inner_add_left, hA₀, hA₀, hA₀, secondFundamentalForm_comm hf,
              secondFundamentalForm_add_right hf, inner_add_left,
              secondFundamentalForm_comm hf p v u, secondFundamentalForm_comm hf p v w]
          map_smul' := fun a u ↦ ext_inner_right ℝ fun v ↦ by
            rw [RingHom.id_apply, real_inner_smul_left, hA₀, hA₀, secondFundamentalForm_comm hf,
              secondFundamentalForm_smul_right, real_inner_smul_left,
              secondFundamentalForm_comm hf p v u] }
      have hA : A.IsSymmetric := fun u v ↦ by
        rw [real_inner_comm (A v)]
        change inner ℝ (A₀ u) v = inner ℝ (A₀ v) u
        rw [hA₀, hA₀, secondFundamentalForm_comm hf]
      have hA0 : A = 0 := by
        refine (hA.eigenvectorBasis rfl).toBasis.ext fun i ↦ ?_
        rw [OrthonormalBasis.coe_toBasis, hA.apply_eigenvectorBasis, LinearMap.zero_apply]
        have h1 : IsPrincipalCurvature I' I f p ν (hA.eigenvalues rfl i) := by
          refine ⟨hA.eigenvectorBasis rfl i, (hA.eigenvectorBasis rfl).orthonormal.ne_zero i,
            fun v ↦ ?_⟩
          rw [← hA₀, ← real_inner_smul_left]
          exact congrArg (inner ℝ · v) (hA.apply_eigenvectorBasis rfl i)
        rw [h ν hν _ h1]
        exact zero_smul _ _
      rw [← hA₀]
      change inner ℝ (A u) v = 0
      rw [hA0, LinearMap.zero_apply, inner_zero_left]
    intro u v
    exact inner_self_eq_zero.1 (key _ (secondFundamentalForm_mem p u v) u v)

end TopComb.TotallyGeodesicMaps
