module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
import TopComb.CurvatureComparison.JacobiFrame
import TopComb.CurvatureComparison.OperatorJacobi
import TopComb.LengthSpaces.ModelFunctions

/-!
# The comparison theorem of Rauch

Let `γ₀` and `γ₁` be geodesics on `[a, b]` of two Riemannian manifolds, of the same speed, and let
`J₀` and `J₁` be Jacobi fields along them that vanish at `a` and are orthogonal to the geodesics.
Suppose that at each parameter the sectional curvatures of the planes containing `γ₀'` are at most
the sectional curvatures of the planes containing `γ₁'`, and that no parameter in `(a, b)` is
conjugate to `a` along `γ₁`. Then

`‖DJ₀(a)‖ ‖J₁(t)‖ ≤ ‖DJ₁(a)‖ ‖J₀(t)‖`,

and the quotient `‖J₀‖ / ‖J₁‖` is increasing. The dimensions of the manifolds are arbitrary and may
differ, and no completeness is assumed. Derivatives are taken within the interval `[a, b]`.

If one of the manifolds is a model space, this is the comparison with the function
`sn = curvatureSine`. The case of an upper bound for the curvature is
`TauCeti.Manifold.IsJacobiFieldOn.rauch_norm_ge_of_sectional_le`; the case of a lower bound is
`norm_le_curvatureSine_mul_of_le_sectionalCurvature`: a Jacobi field in curvature at least `κ` is at
most `sn` up to the first conjugate parameter.

For surfaces the normal Jacobi fields that vanish at `a` are multiples of one field `J₁`, so the
hypothesis on conjugate parameters means that `J₁` has no zero in `(a, b)`. This is the form of the
theorem in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 6.5.1.

## Main results

* `rauch`, `rauch_monotoneOn`: the theorem for two manifolds.
* `norm_mul_le_of_le_sectionalCurvature`: curvature at least `k(t)` along the geodesic, compared
  with a solution of `g'' = -k g`.
* `norm_le_curvatureSine_mul_of_le_sectionalCurvature`: curvature at least `κ`.
* `exists_isConjugateOn_of_rauch`: conjugate parameters occur earlier for larger curvature.
* `rauch_surface`: surfaces with Gaussian curvatures `K₀ ≤ K₁`.
-/

public section

open Bundle Filter Set CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TopComb.CurvatureComparison

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {J : ∀ t, TangentSpace I (γ t)} {a b t : ℝ}

/-- For orthogonal vectors the curvature form is the sectional curvature times the squares of the
norms. -/
private theorem inner_curvatureTensor_eq {x : M} {u v : TangentSpace I x} (huv : ⟪u, v⟫_ℝ = 0) :
    ⟪(leviCivitaConnection I M).curvatureTensor x u v v, u⟫_ℝ =
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hu)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))
  rw [sectionalCurvature_apply, Matrix.real_det_gram_fin_two, huv, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  rw [zero_pow two_ne_zero, sub_zero, div_mul_cancel₀ _ h1]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem linearIndependent_of_inner_eq_zero {x : M} {u v : TangentSpace I x} (hu : u ≠ 0)
    (hv : v ≠ 0) (huv : ⟪u, v⟫_ℝ = 0) : LinearIndependent ℝ ![u, v] := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i ↦ ?_) fun i j hij ↦ ?_
  · fin_cases i <;> simp [hu, hv]
  · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- A Jacobi field that vanishes at `a` with derivative orthogonal to the velocity is orthogonal to
the velocity. -/
private theorem inner_velocity_eq_zero (hJ : IsJacobiFieldOn I γ J (Icc a b)) (h0 : J a = 0)
    (hn : ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a,
      curveVelocityWithin I γ (Icc a b) a⟫_ℝ = 0) (ht : t ∈ Icc a b) :
    ⟪J t, curveVelocityWithin I γ (Icc a b) t⟫_ℝ = 0 :=
  (hJ.forall_inner_curveVelocityWithin_eq_zero_iff isPreconnected_Icc
    (left_mem_Icc.2 (ht.1.trans ht.2))).2 ⟨by rw [h0, inner_zero_left], hn⟩ t ht

end One

section Two

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [T2Space M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x : M₀ ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x : M₀ ↦ TangentSpace I₀ x)]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {γ₀ : ℝ → M₀} {γ₁ : ℝ → M₁} {J₀ : ∀ t, TangentSpace I₀ (γ₀ t)}
  {J₁ : ∀ t, TangentSpace I₁ (γ₁ t)} {a b : ℝ}

/-- The data of the theorem of Rauch for operators, for two geodesics. -/
private theorem rauchData (F₀ : JacobiFrame I₀ γ₀ a b) (F₁ : JacobiFrame I₁ γ₁ a b)
    (hJ₀ : IsJacobiFieldOn I₀ γ₀ J₀ (Icc a b)) (h₀ : J₀ a = 0)
    (hn₀ : ⟪alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a,
      curveVelocityWithin I₀ γ₀ (Icc a b) a⟫_ℝ = 0)
    (hspeed : ‖curveVelocityWithin I₀ γ₀ (Icc a b) a‖ = ‖curveVelocityWithin I₁ γ₁ (Icc a b) a‖)
    (hconj : ∀ t ∈ Ioo a b, ¬ IsConjugateOn I₁ γ₁ (Icc a b) a t)
    (hK : ∀ t ∈ Ioo a b, ∀ (u : TangentSpace I₀ (γ₀ t)) (v : TangentSpace I₁ (γ₁ t)),
      LinearIndependent ℝ ![u, curveVelocityWithin I₀ γ₀ (Icc a b) t] →
      LinearIndependent ℝ ![v, curveVelocityWithin I₁ γ₁ (Icc a b) t] →
        (leviCivitaConnection I₀ M₀).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I₀) (γ₀ t) u
            (curveVelocityWithin I₀ γ₀ (Icc a b) t) ≤
          (leviCivitaConnection I₁ M₁).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I₁) (γ₁ t) v
            (curveVelocityWithin I₁ γ₁ (Icc a b) t)) :
    RauchData (ℝ ∙ curveVelocityWithin I₁ γ₁ (Icc a b) a)ᗮ F₁.A F₁.A' F₁.R
      (fun t ↦ (F₀.P t).symm (J₀ t))
      (fun t ↦ (F₀.P t).symm
        (alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) t))
      (fun t ↦ -(F₀.R t ((F₀.P t).symm (J₀ t)))) a b where
  deriv_operator := F₁.hasDerivWithinAt_A
  deriv_deriv_operator := F₁.hasDerivWithinAt_A'
  isSymmetric t _ := F₁.isSymmetric_R t
  isInvertible t ht := F₁.isInvertible (Ioo_subset_Ioc_self ht) (hconj t ht)
  operator_zero := F₁.A_left
  operator_deriv := F₁.A'_left
  deriv_vector t ht := (F₀.hasDerivWithinAt_symm_apply hJ₀ ht).1
  deriv_deriv_vector t ht := (F₀.hasDerivWithinAt_symm_apply hJ₀ ht).2
  vector_zero := by simp only [h₀, map_zero]
  curvature_le t ht z hz := by
    have htI := Ioo_subset_Icc_self ht
    have ha : a ∈ Icc a b := left_mem_Icc.2 (htI.1.trans htI.2)
    have hu : ⟪J₀ t, curveVelocityWithin I₀ γ₀ (Icc a b) t⟫_ℝ = 0 :=
      inner_velocity_eq_zero hJ₀ h₀ hn₀ htI
    have hv : ⟪F₁.P t z, curveVelocityWithin I₁ γ₁ (Icc a b) t⟫_ℝ = 0 := by
      rw [← F₁.P_velocity htI, (F₁.P t).inner_map_map, real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hz
    have hs₀ := F₀.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_Icc ha htI
    have hs₁ := F₁.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_Icc ha htI
    rw [inner_neg_left, neg_neg, F₀.inner_R, F₁.inner_R, (F₀.P t).apply_symm_apply,
      (F₀.P t).symm.norm_map, inner_curvatureTensor_eq hu, inner_curvatureTensor_eq hv,
      (F₁.P t).norm_map, ← hs₀, ← hs₁, hspeed]
    rcases eq_or_ne (J₀ t) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne z 0 with h2 | h2
    · simp [h2]
    rcases eq_or_ne (curveVelocityWithin I₁ γ₁ (Icc a b) a) 0 with h3 | h3
    · simp [h3]
    have h4 := norm_ne_zero_iff.2 h3
    have h5 := hK t ht (J₀ t) (F₁.P t z)
      (linearIndependent_of_inner_eq_zero h1 (norm_ne_zero_iff.1 (by rwa [← hs₀, hspeed])) hu)
      (linearIndependent_of_inner_eq_zero (by simpa using h2)
        (norm_ne_zero_iff.1 (by rwa [← hs₁])) hv)
    calc _ = _ * (‖J₀ t‖ ^ 2 * ‖curveVelocityWithin I₁ γ₁ (Icc a b) a‖ ^ 2 * ‖z‖ ^ 2) := by ring
      _ ≤ _ * (‖J₀ t‖ ^ 2 * ‖curveVelocityWithin I₁ γ₁ (Icc a b) a‖ ^ 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring

variable (hJ₀ : IsJacobiFieldOn I₀ γ₀ J₀ (Icc a b)) (hJ₁ : IsJacobiFieldOn I₁ γ₁ J₁ (Icc a b))
  (h₀ : J₀ a = 0) (h₁ : J₁ a = 0)
  (hn₀ : ⟪alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a,
    curveVelocityWithin I₀ γ₀ (Icc a b) a⟫_ℝ = 0)
  (hn₁ : ⟪alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a,
    curveVelocityWithin I₁ γ₁ (Icc a b) a⟫_ℝ = 0)
  (hspeed : ‖curveVelocityWithin I₀ γ₀ (Icc a b) a‖ = ‖curveVelocityWithin I₁ γ₁ (Icc a b) a‖)
  (hK : ∀ t ∈ Ioo a b, ∀ (u : TangentSpace I₀ (γ₀ t)) (v : TangentSpace I₁ (γ₁ t)),
    LinearIndependent ℝ ![u, curveVelocityWithin I₀ γ₀ (Icc a b) t] →
    LinearIndependent ℝ ![v, curveVelocityWithin I₁ γ₁ (Icc a b) t] →
      (leviCivitaConnection I₀ M₀).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I₀) (γ₀ t) u
          (curveVelocityWithin I₀ γ₀ (Icc a b) t) ≤
        (leviCivitaConnection I₁ M₁).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I₁) (γ₁ t) v
          (curveVelocityWithin I₁ γ₁ (Icc a b) t))

include hJ₀ hJ₁ h₀ h₁ hn₀ hn₁ hspeed hK

/-- **The comparison theorem of Rauch.** Let `γ₀`, `γ₁` be geodesics of the same speed on `[a, b]`
in two Riemannian manifolds, and let `J₀`, `J₁` be Jacobi fields along them that vanish at `a` with
covariant derivatives orthogonal to the geodesics. Suppose that for `t ∈ (a, b)` every plane that
contains `γ₀' t` has at most the sectional curvature of every plane that contains `γ₁' t`, and that
`t` is not conjugate to `a` along `γ₁`. Then `‖DJ₀(a)‖ ‖J₁(t)‖ ≤ ‖DJ₁(a)‖ ‖J₀(t)‖` on `[a, b]`. For
two-dimensional manifolds see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 6.5.1. -/
theorem rauch (hconj : ∀ t ∈ Ioo a b, ¬ IsConjugateOn I₁ γ₁ (Icc a b) a t) :
    ∀ t ∈ Icc a b,
      ‖alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a‖ * ‖J₁ t‖ ≤
        ‖alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a‖ * ‖J₀ t‖ := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
  · obtain rfl : t = a := le_antisymm (ht.2.trans hab.symm.le) ht.1
    simp [h₀, h₁]
  obtain ⟨F₀⟩ := exists_jacobiFrame hab hJ₀.isGeodesicCurveOn
  obtain ⟨F₁⟩ := exists_jacobiFrame hab hJ₁.isGeodesicCurveOn
  have : FiniteDimensional ℝ (TangentSpace I₁ (γ₁ a)) := inferInstanceAs (FiniteDimensional ℝ E₁)
  have : CompleteSpace (TangentSpace I₁ (γ₁ a)) := FiniteDimensional.completeSpace ℝ _
  have h := (rauchData F₀ F₁ hJ₀ h₀ hn₀ hspeed hconj hK).mul_norm_le
    (w := alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a)
    (fun r hr ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [real_inner_comm]
      exact F₁.inner_A_velocity (Ioo_subset_Icc_self hr) hn₁)) t ht
  rwa [(F₀.P a).symm.norm_map, (F₀.P t).symm.norm_map, ← (F₁.P t).norm_map,
    ← F₁.eq_of_isJacobiFieldOn hJ₁ h₁ ht] at h

/-- **The comparison theorem of Rauch**, quotients: under the hypotheses of `rauch` the function
`‖J₀‖ / ‖J₁‖` is increasing in `(a, b)`. -/
theorem rauch_monotoneOn (hconj : ∀ t ∈ Ioo a b, ¬ IsConjugateOn I₁ γ₁ (Icc a b) a t) :
    MonotoneOn (fun t ↦ ‖J₀ t‖ / ‖J₁ t‖) (Ioo a b) := by
  rcases le_or_gt b a with hab | hab
  · rw [Ioo_eq_empty hab.not_gt]
    exact fun x hx ↦ absurd hx (notMem_empty x)
  obtain ⟨F₀⟩ := exists_jacobiFrame hab hJ₀.isGeodesicCurveOn
  obtain ⟨F₁⟩ := exists_jacobiFrame hab hJ₁.isGeodesicCurveOn
  have : FiniteDimensional ℝ (TangentSpace I₁ (γ₁ a)) := inferInstanceAs (FiniteDimensional ℝ E₁)
  have : CompleteSpace (TangentSpace I₁ (γ₁ a)) := FiniteDimensional.completeSpace ℝ _
  have h := (rauchData F₀ F₁ hJ₀ h₀ hn₀ hspeed hconj hK).monotoneOn_norm_div
    (w := alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a)
    (fun r hr ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [real_inner_comm]
      exact F₁.inner_A_velocity (Ioo_subset_Icc_self hr) hn₁))
  refine h.congr fun t ht ↦ ?_
  simp only
  rw [(F₀.P t).symm.norm_map, ← (F₁.P t).norm_map,
    ← F₁.eq_of_isJacobiFieldOn hJ₁ h₁ (Ioo_subset_Icc_self ht)]

omit hJ₁ h₁ hn₁ in
/-- **Conjugate parameters occur earlier for larger curvature.** Under the hypothesis of `rauch` on
the curvatures, let `J₀` be a nonzero normal Jacobi field along `γ₀` with `J₀ a = 0` and `J₀ b = 0`.
If there is a nonzero vector at `γ₁ a` orthogonal to `γ₁`, then `γ₁` has a parameter in `(a, b]`
that is conjugate to `a`. -/
theorem exists_isConjugateOn_of_rauch (hab : a < b) (hγ₁ : IsGeodesicCurveOn I₁ γ₁ (Icc a b))
    (hb : J₀ b = 0) (hne : alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a ≠ 0)
    {w : TangentSpace I₁ (γ₁ a)} (hw : w ≠ 0)
    (hwn : ⟪w, curveVelocityWithin I₁ γ₁ (Icc a b) a⟫_ℝ = 0) :
    ∃ t ∈ Ioc a b, IsConjugateOn I₁ γ₁ (Icc a b) a t := by
  by_contra! hconj
  obtain ⟨F₁⟩ := exists_jacobiFrame hab hγ₁
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hD : alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ (fun r ↦ F₁.P r (F₁.A r w))
      (Icc a b) a = w := by
    rw [F₁.alongCurveWithin_apply ha, F₁.A'_left, ContinuousLinearMap.id_apply, F₁.P_left]
  have h := rauch hJ₀ (F₁.isJacobiFieldOn w) h₀
    (by simp only [F₁.A_left, zero_apply, map_zero]) hn₀ (by rw [hD]; exact hwn) hspeed hK
    (fun t ht ↦ hconj t (Ioo_subset_Ioc_self ht)) b (right_mem_Icc.2 hab.le)
  rw [hb, norm_zero, mul_zero, (F₁.P b).norm_map] at h
  have h1 : F₁.A b w = 0 := by
    by_contra h1
    exact h.not_gt (mul_pos (norm_pos_iff.2 hne) (norm_pos_iff.2 h1))
  have h2 := (F₁.isInvertible (right_mem_Ioc.2 hab)
    (hconj b (right_mem_Ioc.2 hab))).inverse_apply_self w
  rw [h1, map_zero] at h2
  exact hw h2.symm

end Two

/-! ### Lower bounds for the curvature -/

section LowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {J : ∀ t, TangentSpace I (γ t)} {a b κ : ℝ}

/-- **Comparison of Jacobi fields for a lower curvature bound along the geodesic**, in every
dimension. Let `J` be a Jacobi field along `γ` on `[a, b]` that vanishes at `a` with covariant
derivative orthogonal to `γ`. Suppose that for `t ∈ (a, b)` every plane that contains `γ' t` has
sectional curvature at least `k t`, and that `t` is not conjugate to `a`. If
`g'' = -(k ‖γ'‖ ^ 2) g` and `g a = 0`, then `|g' a| ‖J‖ ≤ ‖DJ(a)‖ |g|` on `[a, b]`. -/
theorem norm_mul_le_of_le_sectionalCurvature (hJ : IsJacobiFieldOn I γ J (Icc a b)) (h0 : J a = 0)
    (hn : ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a,
      curveVelocityWithin I γ (Icc a b) a⟫_ℝ = 0)
    (hconj : ∀ t ∈ Ioo a b, ¬ IsConjugateOn I γ (Icc a b) a t) {k g g' : ℝ → ℝ}
    (hK : ∀ t ∈ Ioo a b, ∀ u : TangentSpace I (γ t),
      LinearIndependent ℝ ![u, curveVelocityWithin I γ (Icc a b) t] →
        k t ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) (γ t) u (curveVelocityWithin I γ (Icc a b) t))
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivWithinAt g'
      (-(k t * ‖curveVelocityWithin I γ (Icc a b) a‖ ^ 2 * g t)) (Icc a b) t) (hga : g a = 0) :
    ∀ t ∈ Icc a b, |g' a| * ‖J t‖ ≤
      ‖alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a‖ * |g t| := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
  · obtain rfl : t = a := le_antisymm (ht.2.trans hab.symm.le) ht.1
    simp [h0, hga]
  obtain ⟨F⟩ := exists_jacobiFrame hab hJ.isGeodesicCurveOn
  have : FiniteDimensional ℝ (TangentSpace I (γ a)) := inferInstanceAs (FiniteDimensional ℝ E)
  have : CompleteSpace (TangentSpace I (γ a)) := FiniteDimensional.completeSpace ℝ _
  have hdata : RauchData (ℝ ∙ curveVelocityWithin I γ (Icc a b) a)ᗮ F.A F.A' F.R g g'
      (fun t ↦ -(k t * ‖curveVelocityWithin I γ (Icc a b) a‖ ^ 2 * g t)) a b :=
    { deriv_operator := F.hasDerivWithinAt_A
      deriv_deriv_operator := F.hasDerivWithinAt_A'
      isSymmetric := fun t _ ↦ F.isSymmetric_R t
      isInvertible := fun t ht ↦ F.isInvertible (Ioo_subset_Ioc_self ht) (hconj t ht)
      operator_zero := F.A_left
      operator_deriv := F.A'_left
      deriv_vector := hg
      deriv_deriv_vector := hg'
      vector_zero := hga
      curvature_le := fun t ht z hz ↦ by
        have htI := Ioo_subset_Icc_self ht
        have hv : ⟪F.P t z, curveVelocityWithin I γ (Icc a b) t⟫_ℝ = 0 := by
          rw [← F.P_velocity htI, (F.P t).inner_map_map, real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hz
        have hs := F.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_Icc
          (left_mem_Icc.2 hab.le) htI
        rw [F.inner_R, inner_curvatureTensor_eq hv, (F.P t).norm_map, ← hs,
          real_inner_eq_re_inner, RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
        simp only [conj_trivial, RCLike.re_to_real]
        rcases eq_or_ne z 0 with h2 | h2
        · simp [h2]
        rcases eq_or_ne (curveVelocityWithin I γ (Icc a b) a) 0 with h3 | h3
        · simp [h3]
        have h5 := hK t ht (F.P t z) (linearIndependent_of_inner_eq_zero (by simpa using h2)
          (norm_ne_zero_iff.1 (by rw [← hs]; exact norm_ne_zero_iff.2 h3)) hv)
        have h6 : 0 ≤ ‖z‖ ^ 2 * ‖curveVelocityWithin I γ (Icc a b) a‖ ^ 2 * g t ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_right h5 h6] }
  have h := hdata.mul_norm_le
    (w := alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a)
    (fun r hr ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [real_inner_comm]
      exact F.inner_A_velocity (Ioo_subset_Icc_self hr) hn)) t ht
  rwa [← (F.P t).norm_map, ← F.eq_of_isJacobiFieldOn hJ h0 ht] at h

/-- **The comparison theorem of Rauch for a lower curvature bound**, in every dimension. Let `J` be
a Jacobi field along `γ` on `[a, b]` that vanishes at `a` with covariant derivative orthogonal to
`γ`, let the planes that contain `γ'` have sectional curvature at least `κ`, and let no parameter in
`(a, b)` be conjugate to `a`. Then `‖J t‖ ≤ sn (t - a) ‖DJ(a)‖` on `[a, b]`, where `sn` is the model
sine for the curvature `κ ‖γ'‖ ^ 2`. For a geodesic of unit speed this is the curvature `κ`. -/
theorem norm_le_curvatureSine_mul_of_le_sectionalCurvature (hJ : IsJacobiFieldOn I γ J (Icc a b))
    (h0 : J a = 0)
    (hn : ⟪alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a,
      curveVelocityWithin I γ (Icc a b) a⟫_ℝ = 0)
    (hconj : ∀ t ∈ Ioo a b, ¬ IsConjugateOn I γ (Icc a b) a t)
    (hK : ∀ t ∈ Ioo a b, ∀ u : TangentSpace I (γ t),
      LinearIndependent ℝ ![u, curveVelocityWithin I γ (Icc a b) t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) (γ t) u
          (curveVelocityWithin I γ (Icc a b) t)) :
    ∀ t ∈ Icc a b, ‖J t‖ ≤
      curvatureSine (κ * ‖curveVelocityWithin I γ (Icc a b) a‖ ^ 2) (t - a) *
        ‖alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a‖ := by
  set c := κ * ‖curveVelocityWithin I γ (Icc a b) a‖ ^ 2
  set D := alongCurveWithin (leviCivitaConnection I M) γ J (Icc a b) a
  have key : ∀ t ∈ Icc a b, ‖J t‖ ≤ ‖D‖ * |curvatureSine c (t - a)| := by
    intro t ht
    have h := norm_mul_le_of_le_sectionalCurvature hJ h0 hn hconj (k := fun _ ↦ κ)
      (g := fun t ↦ curvatureSine c (t - a)) (g' := fun t ↦ curvatureCosine c (t - a)) hK
      (fun t _ ↦ ((hasDerivAt_curvatureSine c (t - a)).comp_sub_const t a).hasDerivWithinAt)
      (fun t _ ↦ (((hasDerivAt_curvatureCosine c (t - a)).comp_sub_const t a).congr_deriv
        (by simp only [c]; ring)).hasDerivWithinAt) (by simp) t ht
    simpa using h
  intro t ht
  rcases eq_or_ne D 0 with hD | hD
  · have := key t ht
    rw [hD, norm_zero, zero_mul] at this
    rw [hD, norm_zero, mul_zero]
    exact this
  -- The model sine has no zero in `(a, b)`, since `J` has none.
  have hab : a ≤ b := ht.1.trans ht.2
  have hpi : √c * (t - a) ≤ Real.pi := by
    by_contra! hlt
    have hc : 0 < √c := by
      by_contra! h1
      have h2 : √c = 0 := le_antisymm h1 (Real.sqrt_nonneg _)
      rw [h2, zero_mul] at hlt
      exact hlt.not_gt Real.pi_pos
    set r := a + Real.pi / √c
    have hr : r ∈ Ioo a b := by
      refine ⟨lt_add_of_pos_right _ (div_pos Real.pi_pos hc), ?_⟩
      have : Real.pi / √c < t - a := by rwa [div_lt_iff₀' hc]
      simp only [r]
      linarith [ht.2]
    have hJr : J r = 0 := by
      have h1 := key r (Ioo_subset_Icc_self hr)
      have h2 : curvatureSine c (r - a) = 0 := by
        simp only [r, add_sub_cancel_left]
        have h3 : 0 < c := Real.sqrt_pos.1 hc
        rw [curvatureSine_of_pos h3, mul_div_cancel₀ _ hc.ne', Real.sin_pi, zero_div]
      rw [h2, abs_zero, mul_zero] at h1
      exact norm_le_zero_iff.1 h1
    obtain ⟨F⟩ := exists_jacobiFrame (hr.1.trans hr.2) hJ.isGeodesicCurveOn
    have h1 := F.eq_of_isJacobiFieldOn hJ h0 (Ioo_subset_Icc_self hr)
    rw [hJr] at h1
    have h2 : F.A r D = 0 := (F.P r).injective (by rw [map_zero]; exact h1.symm)
    have h3 := (F.isInvertible (Ioo_subset_Ioc_self hr) (hconj r hr)).inverse_apply_self D
    rw [h2, map_zero] at h3
    exact hD h3.symm
  have h1 := key t ht
  rwa [abs_of_nonneg (TopComb.LengthSpaces.sn_nonneg (sub_nonneg.2 ht.1) hpi), mul_comm] at h1

end LowerBound

/-! ### Surfaces -/

section Surface

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [T2Space M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x : M₀ ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x : M₀ ↦ TangentSpace I₀ x)]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {γ₀ : ℝ → M₀} {γ₁ : ℝ → M₁} {J₀ : ∀ t, TangentSpace I₀ (γ₀ t)}
  {J₁ : ∀ t, TangentSpace I₁ (γ₁ t)} {a b : ℝ}

/-- On a surface, a parameter is conjugate to `a` only if every normal Jacobi field that vanishes at
`a` vanishes there. -/
theorem not_isConjugateOn_of_ne_zero (hdim : Module.finrank ℝ E₁ = 2)
    (hJ₁ : IsJacobiFieldOn I₁ γ₁ J₁ (Icc a b)) (h₁ : J₁ a = 0)
    (hn₁ : ⟪alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a,
      curveVelocityWithin I₁ γ₁ (Icc a b) a⟫_ℝ = 0)
    (hv : curveVelocityWithin I₁ γ₁ (Icc a b) a ≠ 0) {t : ℝ} (ht : J₁ t ≠ 0) :
    ¬ IsConjugateOn I₁ γ₁ (Icc a b) a t := by
  intro hc
  obtain ⟨ha, htI, hat, V, hV, hVa, hVt, r, hr, hVr⟩ := isConjugateOn_iff.1 hc
  have hat' : a < t := lt_of_le_of_ne htI.1 hat
  obtain ⟨F⟩ := exists_jacobiFrame (hat'.trans_le htI.2) hJ₁.isGeodesicCurveOn
  have hfin : FiniteDimensional ℝ (TangentSpace I₁ (γ₁ a)) :=
    inferInstanceAs (FiniteDimensional ℝ E₁)
  set T := curveVelocityWithin I₁ γ₁ (Icc a b) a
  set D := alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a
  set w := alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ V (Icc a b) a
  -- The field `V` is normal, since its tangential component is affine with two zeros.
  have hw : ⟪w, T⟫_ℝ = 0 := by
    have h1 := hV.inner_curveVelocityWithin_eq isPreconnected_Icc ha htI
    rw [hVt, hVa, inner_zero_left, inner_zero_left, zero_add] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (sub_pos.2 hat').ne'
  have hD : D ≠ 0 := fun h0 ↦ ht (by
    rw [F.eq_of_isJacobiFieldOn hJ₁ h₁ htI]
    change F.P t (F.A t D) = 0
    rw [h0, map_zero, map_zero])
  -- The normal space is a line, so `w` is a multiple of `D`.
  have : Fact (Module.finrank ℝ (TangentSpace I₁ (γ₁ a)) = 1 + 1) := ⟨hdim⟩
  have h1 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hv
  have hDS : D ∈ (ℝ ∙ T)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
    rw [real_inner_comm]; exact hn₁)
  have hwS : w ∈ (ℝ ∙ T)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
    rw [real_inner_comm]; exact hw)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨D, hDS⟩ : ((ℝ ∙ T)ᗮ : Submodule ℝ _))
    (fun h ↦ hD (congrArg Subtype.val h))).1 h1 ⟨w, hwS⟩
  have hcw : c • D = w := congrArg Subtype.val hc
  have h2 : ∀ s ∈ Icc a b, V s = c • J₁ s := fun s hs ↦ by
    rw [F.eq_of_isJacobiFieldOn hV hVa hs, F.eq_of_isJacobiFieldOn hJ₁ h₁ hs]
    change F.P s (F.A s w) = c • F.P s (F.A s D)
    rw [← hcw, map_smul, map_smul]
  have h3 : c = 0 := by
    have := h2 t htI
    rw [hVt] at this
    exact (smul_eq_zero.1 this.symm).resolve_right ht
  exact hVr (by rw [h2 r hr, h3, zero_smul])

/-- **The comparison theorem of Rauch for surfaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 6.5.1). Let `γ₀`, `γ₁` be geodesics of unit speed on `[a, b]` in two
Riemannian surfaces with Gaussian curvature `K₀ t` at `γ₀ t` and `K₁ t` at `γ₁ t`, where `K₀ ≤ K₁`.
Let `J₀`, `J₁` be Jacobi fields along the geodesics that vanish at `a`, with covariant derivatives
at `a` of the same length and orthogonal to the geodesics. If `J₁` has no zero in `(a, b)`, then
`‖J₁‖ ≤ ‖J₀‖` on `[a, b]`. The proof uses the dimension of the second manifold only. -/
theorem rauch_surface (hdim : Module.finrank ℝ E₁ = 2)
    (hJ₀ : IsJacobiFieldOn I₀ γ₀ J₀ (Icc a b)) (hJ₁ : IsJacobiFieldOn I₁ γ₁ J₁ (Icc a b))
    (hv₀ : ‖curveVelocityWithin I₀ γ₀ (Icc a b) a‖ = 1)
    (hv₁ : ‖curveVelocityWithin I₁ γ₁ (Icc a b) a‖ = 1) (h₀ : J₀ a = 0) (h₁ : J₁ a = 0)
    (hn₀ : ⟪alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a,
      curveVelocityWithin I₀ γ₀ (Icc a b) a⟫_ℝ = 0)
    (hn₁ : ⟪alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a,
      curveVelocityWithin I₁ γ₁ (Icc a b) a⟫_ℝ = 0)
    (hD : ‖alongCurveWithin (leviCivitaConnection I₁ M₁) γ₁ J₁ (Icc a b) a‖ =
      ‖alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a‖)
    (hne : ∀ t ∈ Ioo a b, J₁ t ≠ 0) {K₀ K₁ : ℝ → ℝ}
    (hK₀ : ∀ t ∈ Ioo a b, (leviCivitaConnection I₀ M₀).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I₀) (γ₀ t) (K₀ t))
    (hK₁ : ∀ t ∈ Ioo a b, (leviCivitaConnection I₁ M₁).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I₁) (γ₁ t) (K₁ t))
    (hK : ∀ t ∈ Ioo a b, K₀ t ≤ K₁ t) : ∀ t ∈ Icc a b, ‖J₁ t‖ ≤ ‖J₀ t‖ := by
  intro t ht
  have h := rauch hJ₀ hJ₁ h₀ h₁ hn₀ hn₁ (hv₀.trans hv₁.symm)
    (fun r hr u v hu hv ↦ by
      rw [(hK₀ r hr).sectionalCurvature_eq u _ hu, (hK₁ r hr).sectionalCurvature_eq v _ hv]
      exact hK r hr)
    (fun r hr ↦ not_isConjugateOn_of_ne_zero hdim hJ₁ h₁ hn₁
      (norm_ne_zero_iff.1 (by rw [hv₁]; exact one_ne_zero)) (hne r hr)) t ht
  rcases (norm_nonneg (alongCurveWithin (leviCivitaConnection I₀ M₀) γ₀ J₀ (Icc a b) a)).eq_or_lt
    with h2 | h2
  · -- Both fields vanish.
    rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
    · obtain rfl : t = a := le_antisymm (ht.2.trans hab.symm.le) ht.1
      simp [h₀, h₁]
    obtain ⟨F⟩ := exists_jacobiFrame hab hJ₁.isGeodesicCurveOn
    have h3 := F.eq_of_isJacobiFieldOn hJ₁ h₁ ht
    rw [norm_eq_zero.1 (hD.trans h2.symm), map_zero, map_zero] at h3
    rw [h3, norm_zero]
    exact norm_nonneg _
  · rw [hD] at h
    exact le_of_mul_le_mul_left h h2

end Surface

end TopComb.CurvatureComparison
