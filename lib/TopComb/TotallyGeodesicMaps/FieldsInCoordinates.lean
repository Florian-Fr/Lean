module

public import TopComb.RiemannianMetrics.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface

/-!
# Covariant derivatives of the fields of a parametrized submanifold

Let `ψ : F → M` be a smooth map from a vector space into a Riemannian manifold, for example a
parametrization of a submanifold. For `z`, `u`, `w` in `F` let `coordHessian I ψ z u w` be the
covariant derivative, at the time `0`, of the field `s ↦ dψ(w)` along the curve `s ↦ ψ (z + s u)`.
In a Euclidean space this is the second derivative of `ψ` in the directions `u` and `w`.

* `coordHessian_comm`: it is symmetric, because the Levi-Civita connection has no torsion;
* `coordHessian_add_right`, `coordHessian_smul_right`: it is linear;
* `alongCurve_coordVector`: the covariant derivative of the field `dψ(v)` along the curve `ψ ∘ x` is
  `dψ(v') + coordHessian I ψ x x' v`.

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **covariant Hessian** of a map `ψ : F → M` at `z`: the covariant derivative of the field
`dψ(w)` along the curve `s ↦ ψ (z + s u)`. The value is a tangent vector at `ψ z`. -/
def coordHessian (ψ : F → M) (z u w : F) : TangentSpace I (ψ z) :=
  (alongCurve (leviCivitaConnection I M) (fun s : ℝ ↦ ψ (z + s • u))
    (fun s ↦ coordVector I ψ (z + s • u) w) 0 : E)

variable {ψ : F → M} {x v : ℝ → F} {t : ℝ} {z u w : F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem surface (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ (x t)) (hx : ContDiffAt ℝ 2 x t) (w : F) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ ψ (x z.2 + z.1 • w)) (0, t) :=
  ContMDiffAt.comp (g := ψ) (0, t) (by simpa using hψ)
    ((hx.comp (0, t) contDiffAt_snd).add (contDiffAt_fst.smul contDiffAt_const)).contMDiffAt

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem eventually_mdifferentiableAt (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ z) :
    ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℝ, F) I ψ y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hψ).mono
    fun _ hz ↦ hz.mdifferentiableAt two_ne_zero

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem curveVelocity_line {y : F} (hy : MDifferentiableAt 𝓘(ℝ, F) I ψ y) (w : F) :
    (curveVelocity I (fun q : ℝ ↦ ψ (y + q • w)) 0 : E) = coordVector I ψ y w := by
  have hl : HasDerivAt (fun q : ℝ ↦ y + q • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have := curveVelocity_comp (φ := ψ) (c := fun q : ℝ ↦ y + q • w) (t := 0)
    (by simpa using hy) hl.differentiableAt
  rw [hl.deriv] at this
  refine this.trans ?_
  rw [zero_smul, add_zero]

/-- The covariant derivative of the field `dψ(w)` along the curve `ψ ∘ x`, with the roles of the two
directions exchanged. -/
private theorem alongCurve_const_aux (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ (x t))
    (hx : ContDiffAt ℝ 2 x t) (w : F) :
    (alongCurve (leviCivitaConnection I M) (ψ ∘ x) (fun r ↦ coordVector I ψ (x r) w) t : E) =
      coordHessian I ψ (x t) w (deriv x t) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hx1 : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ x r :=
    (hx.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero
  have hψ1 := eventually_mdifferentiableAt hψ
  have key := alongCurve_curveVelocity_comm (leviCivitaConnection I M)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
    (f := fun q r ↦ ψ (x r + q • w)) (u := 0) (v := t) (by simpa using surface hψ hx w)
  have h1 := alongCurve_congr_heq (leviCivitaConnection I M) (t := t) (γ := ψ ∘ x)
    (δ := fun r ↦ ψ (x r + (0 : ℝ) • w)) (fun r ↦ coordVector I ψ (x r) w)
    (W := fun r ↦ curveVelocity I (fun q : ℝ ↦ ψ (x r + q • w)) 0)
    (.of_forall fun r ↦ by simp) (by
      filter_upwards [hx.continuousAt.eventually hψ1] with r hr
      exact heq_of_eq (curveVelocity_line hr w).symm)
  have h2 := alongCurve_congr_heq (leviCivitaConnection I M) (t := 0)
    (γ := fun q : ℝ ↦ ψ (x t + q • w)) (δ := fun q : ℝ ↦ ψ (x t + q • w))
    (fun q ↦ curveVelocity I (fun r ↦ ψ (x r + q • w)) t)
    (W := fun q ↦ coordVector I ψ (x t + q • w) (deriv x t)) .rfl (by
      have hc : ContinuousAt (fun q : ℝ ↦ x t + q • w) 0 := by fun_prop
      filter_upwards [hc.eventually (by simpa using hψ1)] with q hq
      refine heq_of_eq ?_
      have := curveVelocity_comp (φ := ψ) (c := fun r : ℝ ↦ x r + q • w) (t := t) hq
        (hx1.self_of_nhds.add_const _)
      rwa [deriv_add_const] at this)
  exact (eq_of_heq h1).trans (key.trans (eq_of_heq h2))

/-- **The covariant Hessian is symmetric.** -/
theorem coordHessian_comm (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ z) (u w : F) :
    coordHessian I ψ z u w = coordHessian I ψ z w u := by
  have hl : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have h := alongCurve_const_aux (x := fun s : ℝ ↦ z + s • u) (t := 0) (by simpa using hψ)
    (by fun_prop) w
  rw [hl.deriv] at h
  have h0 {y : F} (hy : y = z) : (coordHessian I ψ y w u : E) = coordHessian I ψ z w u := by
    rw [hy]
  exact h.trans (h0 (by simp))

/-- The covariant derivative of the field `dψ(w)` along the curve `ψ ∘ x`. -/
theorem alongCurve_coordVector_const (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ (x t))
    (hx : ContDiffAt ℝ 2 x t) (w : F) :
    (alongCurve (leviCivitaConnection I M) (ψ ∘ x) (fun r ↦ coordVector I ψ (x r) w) t : E) =
      coordHessian I ψ (x t) (deriv x t) w := by
  rw [alongCurve_const_aux hψ hx, coordHessian_comm hψ]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The field `dψ(w)` along the curve `ψ ∘ x` is differentiable. -/
theorem differentiableAt_sectionCoord_coordVector (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ (x t))
    (hx : ContDiffAt ℝ 2 x t) (w : F) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (ψ ∘ x) (fun r ↦ coordVector I ψ (x r) w)
      ((ψ ∘ x) t)) t := by
  have h := (surface hψ hx w).differentiableAt_sectionCoord_curveVelocity_fst
    (f := fun q r ↦ ψ (x r + q • w)) (x := ψ (x t)) (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hx.continuousAt.eventually (eventually_mdifferentiableAt hψ)] with r hr
  rw [sectionCoord_apply, sectionCoord_apply]
  have h1 := curveVelocity_line hr w
  have key {a b : M} (hab : a = b) (V : TangentSpace I a) (W : TangentSpace I b)
      (h : (V : E) = W) :
      (trivializationAt E (TangentSpace I) (ψ (x t))).continuousLinearMapAt ℝ a V =
        (trivializationAt E (TangentSpace I) (ψ (x t))).continuousLinearMapAt ℝ b W := by
    subst hab; exact congrArg _ h
  exact key (by simp) _ _ h1.symm

theorem coordHessian_add_right (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ z) (u w w' : F) :
    coordHessian I ψ z u (w + w') = coordHessian I ψ z u w + coordHessian I ψ z u w' := by
  have hx : ContDiffAt ℝ 2 (fun s : ℝ ↦ z + s • u) 0 := by fun_prop
  have hψ' : ContMDiffAt 𝓘(ℝ, F) I 2 ψ (z + (0 : ℝ) • u) := by simpa using hψ
  have h := alongCurve_add (leviCivitaConnection I M) (ψ ∘ fun s : ℝ ↦ z + s • u)
    (fun s ↦ coordVector I ψ (z + s • u) w) (fun s ↦ coordVector I ψ (z + s • u) w')
    (differentiableAt_sectionCoord_coordVector hψ' hx w)
    (differentiableAt_sectionCoord_coordVector hψ' hx w')
  refine Eq.trans ?_ h
  exact congrArg (fun W ↦ alongCurve (leviCivitaConnection I M) (ψ ∘ fun s : ℝ ↦ z + s • u) W 0)
    (funext fun s ↦ map_add _ _ _)

theorem coordHessian_smul_right (a : ℝ) (u w : F) :
    coordHessian I ψ z u (a • w) = a • coordHessian I ψ z u w := by
  refine Eq.trans ?_ (alongCurve_const_smul (leviCivitaConnection I M)
    (fun s : ℝ ↦ ψ (z + s • u)) (fun s ↦ coordVector I ψ (z + s • u) w) a 0)
  exact congrArg (fun W ↦ alongCurve (leviCivitaConnection I M) (fun s : ℝ ↦ ψ (z + s • u)) W 0)
    (funext fun s ↦ map_smul _ _ _)

/-- **The covariant derivative of a field of the form `dψ(v)`** along the curve `ψ ∘ x` is
`dψ(v') + coordHessian I ψ x x' v`. -/
theorem alongCurve_coordVector [FiniteDimensional ℝ F] (hψ : ContMDiffAt 𝓘(ℝ, F) I 2 ψ (x t))
    (hx : ContDiffAt ℝ 2 x t) (hv : DifferentiableAt ℝ v t) :
    (alongCurve (leviCivitaConnection I M) (ψ ∘ x) (fun r ↦ coordVector I ψ (x r) (v r)) t :
        TangentSpace I (ψ (x t))) =
      coordVector I ψ (x t) (deriv v t) + coordHessian I ψ (x t) (deriv x t) (v t) := by
  let b := Module.finBasis ℝ F
  let c : Fin (Module.finrank ℝ F) → ℝ → ℝ := fun i r ↦ b.repr (v r) i
  have hc (i) : HasDerivAt (c i) (b.repr (deriv v t) i) t :=
    (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt
  have hdiff (i) := differentiableAt_sectionCoord_coordVector hψ hx (b i)
  have hD (i) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) (ψ ∘ x)
      (fun r ↦ c i r • coordVector I ψ (x r) (b i)) ((ψ ∘ x) t)) t := by
    rw [sectionCoord_fun_smul]
    exact (hc i).differentiableAt.smul (hdiff i)
  have e1 : (fun r ↦ coordVector I ψ (x r) (v r)) =
      fun r ↦ ∑ i, c i r • coordVector I ψ (x r) (b i) := by
    funext r
    conv_lhs => rw [← b.sum_repr (v r)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have h1 := alongCurve_sum (leviCivitaConnection I M) (ψ ∘ x) Finset.univ
    (fun i r ↦ c i r • coordVector I ψ (x r) (b i)) (t := t) fun i _ ↦ hD i
  have h2 (i) : (alongCurve (leviCivitaConnection I M) (ψ ∘ x)
      (fun r ↦ c i r • coordVector I ψ (x r) (b i)) t : TangentSpace I (ψ (x t))) =
      b.repr (deriv v t) i • coordVector I ψ (x t) (b i) +
        b.repr (v t) i • coordHessian I ψ (x t) (deriv x t) (b i) := by
    have := alongCurve_smul (leviCivitaConnection I M) (ψ ∘ x)
      (fun r ↦ coordVector I ψ (x r) (b i)) (c i) (hc i).differentiableAt (hdiff i)
    rw [(hc i).deriv] at this
    refine this.trans (congrArg₂ (· + ·) rfl ?_)
    exact congrArg (b.repr (v t) i • ·) (alongCurve_coordVector_const hψ hx (b i))
  have hess : coordHessian I ψ (x t) (deriv x t) (v t) =
      ∑ i, b.repr (v t) i • coordHessian I ψ (x t) (deriv x t) (b i) := by
    let L : F →ₗ[ℝ] TangentSpace I (ψ (x t)) :=
      { toFun := coordHessian I ψ (x t) (deriv x t)
        map_add' := coordHessian_add_right hψ _
        map_smul' := fun a w ↦ coordHessian_smul_right a _ w }
    change L (v t) = _
    conv_lhs => rw [← b.sum_repr (v t)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hvec : coordVector I ψ (x t) (deriv v t) =
      ∑ i, b.repr (deriv v t) i • coordVector I ψ (x t) (b i) := by
    conv_lhs => rw [← b.sum_repr (deriv v t)]
    refine (map_sum _ _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [hess, hvec, ← Finset.sum_add_distrib, e1]
  exact h1.trans (Finset.sum_congr rfl fun i _ ↦ h2 i)

end TopComb.TotallyGeodesicMaps
