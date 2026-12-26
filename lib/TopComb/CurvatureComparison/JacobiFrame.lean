module

public import TopComb.CurvatureComparison.ParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Jacobi fields in a parallel frame

Let `γ` be a geodesic of a Riemannian manifold on `[a, b]`. Parallel transport `P t` identifies the
tangent space at `γ t` with the tangent space `T` at `γ a`, and covariant differentiation along `γ`
becomes the ordinary derivative of functions with values in `T`. The Jacobi equation becomes
`w'' = -R w`, where `R t` is the operator `v ↦ P⁻¹ R(P v, γ')γ'`, and the Jacobi fields that vanish
at `a` are the fields `P t (A t w)`, where `A'' = -R A`, `A a = 0` and `A' a = 1`.

The structure `JacobiFrame` collects these objects and equations, and `exists_jacobiFrame` proves
that they exist for every geodesic on a compact interval. The manifold need not be complete.

## Main results

* `exists_operator_solution`: the operator solution of `A'' = -R A` for continuous `R`.
* `JacobiFrame`, `exists_jacobiFrame`: the frame of a geodesic.
* `JacobiFrame.eq_of_isJacobiFieldOn`: `V t = P t (A t (DV a))` for a Jacobi field with `V a = 0`.
* `JacobiFrame.isInvertible`: `A t` is invertible if `γ t` is not conjugate to `γ a`.
-/

public section

open Bundle Filter Set CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TopComb.CurvatureComparison

/-! ### The operator equation -/

section Operator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ}

/-- For a continuous family of operators `R` on `[a, b]` there is an operator solution of
`A'' = -R A` with `A a = 0` and `A' a = 1`. -/
theorem exists_operator_solution {R : ℝ → X →L[ℝ] X} (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b)) : ∃ A A' : ℝ → X →L[ℝ] X,
      (∀ t ∈ Icc a b, HasDerivWithinAt A (A' t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt A' (-((R t).comp (A t))) (Icc a b) t) ∧
      A a = 0 ∧ A' a = ContinuousLinearMap.id ℝ X := by
  -- The equation is a linear equation of first order in `X × X`.
  let B : ℝ → X × X →L[ℝ] X × X := fun t ↦
    (ContinuousLinearMap.snd ℝ X X).prod (-((R t).comp (ContinuousLinearMap.fst ℝ X X)))
  let p : ℝ → X × X →L[ℝ] X × X := fun r ↦ B (projIcc a b hab (a + r))
  have hR' : Continuous fun r ↦ R (projIcc a b hab (a + r)) :=
    (continuousOn_iff_continuous_domRestrict.1 hR).comp
      (continuous_projIcc.comp (continuous_const.add continuous_id))
  have hp : Continuous p :=
    (ContinuousLinearMap.prodₗᵢ (E := X × X) (F := X) (G := X) (𝕜 := ℝ) ℝ).continuous.comp
      (continuous_const.prodMk (hR'.clm_comp continuous_const).neg)
  let Φ : ℝ → X × X →L[ℝ] X × X := fun t ↦ dysonSeriesLeft p (t - a)
  have hΦ : ∀ t ∈ Icc a b, HasDerivAt Φ ((B t).comp (Φ t)) t := by
    intro t ht
    have h1 := (hasDerivAt_dysonSeriesLeft hp (t - a)).comp_sub_const t a
    have h2 : p (t - a) = B t := by simp only [p, add_sub_cancel, projIcc_of_mem hab ht]
    rw [h2] at h1
    exact h1
  refine ⟨fun t ↦ ((ContinuousLinearMap.fst ℝ X X).comp (Φ t)).comp (ContinuousLinearMap.inr ℝ X X),
    fun t ↦ ((ContinuousLinearMap.snd ℝ X X).comp (Φ t)).comp (ContinuousLinearMap.inr ℝ X X),
    fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · refine ((((hasDerivAt_const t (ContinuousLinearMap.fst ℝ X X)).clm_comp (hΦ t ht)).clm_comp
      (hasDerivAt_const t (ContinuousLinearMap.inr ℝ X X))).congr_deriv ?_).hasDerivWithinAt
    ext x
    simp [B]
  · refine ((((hasDerivAt_const t (ContinuousLinearMap.snd ℝ X X)).clm_comp (hΦ t ht)).clm_comp
      (hasDerivAt_const t (ContinuousLinearMap.inr ℝ X X))).congr_deriv ?_).hasDerivWithinAt
    ext x
    simp [B]
  · ext x
    simp [Φ]
  · ext x
    simp [Φ]

end Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b t : ℝ}

omit [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem finiteDimensional_fiber (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

attribute [local instance] finiteDimensional_fiber

/-! ### Fields in a parallel frame -/

section Frame

variable {s : Set ℝ} {P : ∀ t, TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t)}

omit [T2Space M] in
/-- In a parallel frame the covariant derivative is the ordinary derivative. -/
private theorem hasDerivWithinAt_symm
    (hP : ∀ v, IsParallelOn (leviCivitaConnection I M) γ (fun t ↦ P t v) s) (ht : t ∈ s)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t) :
    HasDerivWithinAt (fun r ↦ (P r).symm (V r))
      ((P t).symm (alongCurveWithin (leviCivitaConnection I M) γ V s t)) s t := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I (γ a))
  have hsum : ∀ (r : ℝ) (u : TangentSpace I (γ r)),
      (P r).symm u = ∑ i, ⟪P r (e i), u⟫_ℝ • e i := fun r u ↦ by
    rw [← e.sum_repr ((P r).symm u)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e.repr_apply_apply, ← (P r).inner_map_map (e i), (P r).apply_symm_apply]
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [hsum t, funext fun r ↦ hsum r (V r)]
  refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.smul_const ?_ (e i)
  have h1 := hm.hasDerivWithinAt_inner_alongCurveWithin hγ
    ((hP (e i)).differentiableWithinAt_sectionCoord ht) hV
  rwa [(hP (e i)).alongCurveWithin_eq_zero t ht, inner_zero_left, zero_add] at h1

omit [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The expansion of a field `P t (c t)` in a parallel frame. -/
private theorem frame_eq_sum (P : ∀ t, TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t))
    (c : ℝ → TangentSpace I (γ a)) (r : ℝ) : P r (c r) =
      ∑ i, ⟪stdOrthonormalBasis ℝ (TangentSpace I (γ a)) i, c r⟫_ℝ •
        P r (stdOrthonormalBasis ℝ (TangentSpace I (γ a)) i) := by
  conv_lhs => rw [← (stdOrthonormalBasis ℝ (TangentSpace I (γ a))).sum_repr (c r)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, OrthonormalBasis.repr_apply_apply]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A field `P t (c t)` is as smooth as `c`, up to class `C²`. -/
private theorem contMDiffOn_frame {n : ℕ∞ω} (hn : n ≤ 2) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hP : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (P r v)) s)
    {c : ℝ → TangentSpace I (γ a)} (hc : ContDiffOn ℝ n c s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun r ↦ TotalSpace.mk' E (γ r) (P r (c r))) s := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := 2) hn
  simp only [frame_eq_sum P c]
  refine ContMDiffOn.sum_sectionAlong _ _ (hγ.of_le hn) fun i _ ↦ ?_
  exact ContMDiffOn.smul_totalSpace
    ((contDiffOn_const.inner ℝ hc).contMDiffOn) ((hP _).of_le hn)

omit [T2Space M] in
/-- The covariant derivative of the field `P t (c t)` is `P t (c' t)`. -/
private theorem alongCurveWithin_frame
    (hP : ∀ v, IsParallelOn (leviCivitaConnection I M) γ (fun t ↦ P t v) s) (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    {c : ℝ → TangentSpace I (γ a)} {c' : TangentSpace I (γ a)} (hc : HasDerivWithinAt c c' s t) :
    alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ P r (c r)) s t = P t c' := by
  have h1 : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ P r (c r)) (γ t)) s t := by
    simp only [frame_eq_sum P c]
    rw [sectionCoord_fun_sum]
    refine DifferentiableWithinAt.fun_sum fun i _ ↦ ?_
    have h2 := sectionCoord_fun_smul (𝕜 := ℝ) (F := E) γ
      (fun r ↦ P r (stdOrthonormalBasis ℝ (TangentSpace I (γ a)) i))
      (fun r ↦ ⟪stdOrthonormalBasis ℝ (TangentSpace I (γ a)) i, c r⟫_ℝ) (γ t)
    rw [h2]
    exact ((differentiableWithinAt_const _).inner ℝ hc.differentiableWithinAt).smul
      ((hP _).differentiableWithinAt_sectionCoord ht)
  have h2 := hasDerivWithinAt_symm hP ht hγ h1
  simp only [LinearIsometryEquiv.symm_apply_apply] at h2
  rw [← hs.eq_deriv _ h2 hc, LinearIsometryEquiv.apply_symm_apply]

end Frame

/-! ### The frame of a geodesic -/

variable (I γ a b) in
/-- A **parallel frame** along a geodesic `γ` on `[a, b]`, with the operators of the Jacobi
equation. The isometries `P t` are the parallel transport from `γ a` to `γ t`; `R t` is the
curvature operator `v ↦ R(v, γ')γ'` in this frame; and `A` is the solution of `A'' = -R A` with
`A a = 0` and `A' a = 1`, so that the Jacobi fields that vanish at `a` are `P t (A t w)`. -/
structure JacobiFrame where
  /-- Parallel transport from `γ a` to `γ t`. -/
  P : ∀ t, TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ t)
  /-- The curvature operator in the frame. -/
  R : ℝ → TangentSpace I (γ a) →L[ℝ] TangentSpace I (γ a)
  /-- The operator of the Jacobi fields that vanish at `a`. -/
  A : ℝ → TangentSpace I (γ a) →L[ℝ] TangentSpace I (γ a)
  /-- The derivative of `A`. -/
  A' : ℝ → TangentSpace I (γ a) →L[ℝ] TangentSpace I (γ a)
  lt : a < b
  isGeodesicCurveOn : IsGeodesicCurveOn I γ (Icc a b)
  isParallelOn : ∀ v, IsParallelOn (leviCivitaConnection I M) γ (fun t ↦ P t v) (Icc a b)
  P_left : ∀ v, P a v = v
  P_R : ∀ t v, P t (R t v) = (leviCivitaConnection I M).curvatureTensor (γ t) (P t v)
    (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t)
  hasDerivWithinAt_A : ∀ t ∈ Icc a b, HasDerivWithinAt A (A' t) (Icc a b) t
  hasDerivWithinAt_A' : ∀ t ∈ Icc a b, HasDerivWithinAt A' (-((R t).comp (A t))) (Icc a b) t
  A_left : A a = 0
  A'_left : A' a = ContinuousLinearMap.id ℝ (TangentSpace I (γ a))
  isJacobiFieldOn : ∀ w, IsJacobiFieldOn I γ (fun t ↦ P t (A t w)) (Icc a b)

/-- Every geodesic on a compact interval has a parallel frame with a solution of the operator Jacobi
equation. In particular there are Jacobi fields along `γ` on `[a, b]` that vanish at `a` with
arbitrary covariant derivative at `a`. -/
theorem exists_jacobiFrame (hab : a < b) (hγ : IsGeodesicCurveOn I γ (Icc a b)) :
    Nonempty (JacobiFrame I γ a b) := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E 0 (leviCivitaConnection I M).toFun
      (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)
  have hcov' : ∀ x : M, ContMDiffCovariantDerivativeOn E 1 (leviCivitaConnection I M).toFun
      (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet
      (by norm_num) (by norm_num)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hu := hγ.uniqueDiffOn
  have hγd := hγ.mdifferentiableOn
  obtain ⟨P, hP, hPa⟩ := exists_parallelTransport hm hcov hab (hγ.contMDiffOn.of_le (by norm_num))
  have hP2 : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (P r v)) (Icc a b) := fun v ↦
    (hP v).contMDiffOn_two hcov hcov' hu hγ.contMDiffOn
  -- The curvature operator.
  let R₀ : ∀ t, TangentSpace I (γ a) →ₗ[ℝ] TangentSpace I (γ a) := fun t ↦
    { toFun := fun v ↦ (P t).symm ((leviCivitaConnection I M).curvatureTensor (γ t) (P t v)
        (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
      map_add' := fun v w ↦ by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun r v ↦ by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let R : ℝ → TangentSpace I (γ a) →L[ℝ] TangentSpace I (γ a) := fun t ↦
    LinearMap.toContinuousLinearMap (R₀ t)
  have hRP : ∀ t v, P t (R t v) = (leviCivitaConnection I M).curvatureTensor (γ t) (P t v)
      (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t) := fun t v ↦
    (P t).apply_symm_apply _
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ (Icc a b) r)) (Icc a b) :=
    (hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
      hu.uniqueMDiffOn).congr fun r _ ↦ by rw [curveVelocityLiftWithin_apply]
  have hR : ContinuousOn R (Icc a b) := by
    refine continuousOn_clm_apply.2 fun v t ht ↦ ?_
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r)
        ((leviCivitaConnection I M).curvatureTensor (γ r) (P r v)
          (curveVelocityWithin I γ (Icc a b) r) (curveVelocityWithin I γ (Icc a b) r)))
        (Icc a b) :=
      (leviCivitaConnection I M).contMDiffOn_curvatureTensor (by exact_mod_cast le_top)
        ((hP2 v).of_le (by norm_num)) hvel hvel
    have h2 := hasDerivWithinAt_symm hP ht (hγd t ht)
      (differentiableWithinAt_sectionCoord γ _
        ((h1 t ht).mdifferentiableWithinAt (by norm_num))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
    exact h2.continuousWithinAt
  have : CompleteSpace (TangentSpace I (γ a)) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨A, A', hA, hA', hA0, hA'0⟩ := exists_operator_solution hab.le hR
  refine ⟨⟨P, R, A, A', hab, hγ, hP, hPa, hRP, hA, hA', hA0, hA'0, fun w ↦ ⟨hγ, ?_, ?_⟩⟩⟩
  · -- Regularity: `A w` has a continuous second derivative.
    have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ A r w) (A' t w) (Icc a b) t := fun t ht ↦ by
      simpa using (hA t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w)
    have h2 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ A' r w) (-(R t (A t w))) (Icc a b) t :=
      fun t ht ↦ by simpa using (hA' t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w)
    refine contMDiffOn_frame le_rfl hγ.contMDiffOn hP2 ?_
    have hc : ContinuousOn (fun r ↦ -(R r (A r w))) (Icc a b) :=
      (hR.clm_apply fun t ht ↦ (h1 t ht).continuousWithinAt).neg
    have h3 : ContDiffOn ℝ 1 (fun r ↦ A' r w) (Icc a b) := by
      rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_derivWithin hu]
      refine ⟨fun t ht ↦ (h2 t ht).differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
      exact hc.congr fun t ht ↦ (h2 t ht).derivWithin (hu t ht)
    rw [← one_add_one_eq_two, contDiffOn_succ_iff_derivWithin hu]
    exact ⟨fun t ht ↦ (h1 t ht).differentiableWithinAt, by simp,
      h3.congr fun t ht ↦ (h1 t ht).derivWithin (hu t ht)⟩
  · intro t ht
    have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r ↦ A r w) (A' t w) (Icc a b) t := fun t ht ↦ by
      simpa using (hA t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w)
    have h2 : HasDerivWithinAt (fun r ↦ A' r w) (-(R t (A t w))) (Icc a b) t := by
      simpa using (hA' t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w)
    have h3 : ∀ r ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ
        (fun r ↦ P r (A r w)) (Icc a b) r = P r (A' r w) := fun r hr ↦
      alongCurveWithin_frame hP hr (hu r hr) (hγd r hr) (h1 r hr)
    rw [alongCurveWithin_congr _ γ _ (mem_of_superset self_mem_nhdsWithin (h3 ·)) (h3 t ht),
      alongCurveWithin_frame hP ht (hu t ht) (hγd t ht) h2, map_neg, hRP, neg_add_cancel]

namespace JacobiFrame

variable (F : JacobiFrame I γ a b)

include F in
private theorem left_mem : a ∈ Icc a b := left_mem_Icc.2 F.lt.le

/-- The covariant derivative of the Jacobi field `P t (A t w)` is `P t (A' t w)`. -/
theorem alongCurveWithin_apply (ht : t ∈ Icc a b) (w : TangentSpace I (γ a)) :
    alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ F.P r (F.A r w)) (Icc a b) t =
      F.P t (F.A' t w) :=
  alongCurveWithin_frame F.isParallelOn ht (F.isGeodesicCurveOn.uniqueDiffOn t ht)
    (F.isGeodesicCurveOn.mdifferentiableOn t ht)
    (by simpa using (F.hasDerivWithinAt_A t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) w))

/-- A Jacobi field that vanishes at `a` is `P t (A t w)`, where `w` is its covariant derivative at
`a`. -/
theorem eq_of_isJacobiFieldOn (hV : IsJacobiFieldOn I γ V (Icc a b)) (hVa : V a = 0)
    (ht : t ∈ Icc a b) :
    V t = F.P t (F.A t (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) a)) := by
  refine hV.eq_of_eq_of_alongCurveWithin_eq (F.isJacobiFieldOn _) isPreconnected_Icc F.left_mem
    ?_ ?_ ht
  · simp only [hVa, F.A_left, zero_apply, map_zero]
  · rw [F.alongCurveWithin_apply F.left_mem, F.A'_left, ContinuousLinearMap.id_apply, F.P_left]

/-- The velocity of the geodesic is constant in the frame. -/
theorem P_velocity (ht : t ∈ Icc a b) :
    F.P t (curveVelocityWithin I γ (Icc a b) a) = curveVelocityWithin I γ (Icc a b) t := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ := F.isGeodesicCurveOn
  refine hm.eq_of_alongCurveWithin_eq_zero isPreconnected_Icc hγ.mdifferentiableOn
    (V := fun r ↦ F.P r (curveVelocityWithin I γ (Icc a b) a))
    (W := fun r ↦ curveVelocityWithin I γ (Icc a b) r)
    (fun r hr ↦ (F.isParallelOn _).differentiableWithinAt_sectionCoord hr)
    (fun r hr ↦ differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn
      hγ.contMDiffOn hr (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)))
    (F.isParallelOn _).alongCurveWithin_eq_zero
    (fun r hr ↦ by rw [← accelerationWithin_def, hγ.accelerationWithin_eq_zero r hr])
    F.left_mem ht (F.P_left _)

/-- The quadratic form of the curvature operator. -/
theorem inner_R (t : ℝ) (v w : TangentSpace I (γ a)) : ⟪F.R t v, w⟫_ℝ =
    ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (F.P t v)
      (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t),
      F.P t w⟫_ℝ := by
  rw [← F.P_R, (F.P t).inner_map_map]

/-- The curvature operator is symmetric. -/
theorem isSymmetric_R (t : ℝ) : LinearMap.IsSymmetric (F.R t).toLinearMap := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  intro v w
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm (F.R t w) v, F.inner_R, F.inner_R,
    hm.inner_curvatureTensor_swap_pairs (torsion_leviCivitaConnection_eq_zero I),
    hm.inner_curvatureTensor_eq_neg, curvatureTensor_antisymm]
  simp [real_inner_comm]

/-- The Jacobi fields with initial derivative orthogonal to the velocity are orthogonal to it. -/
theorem inner_A_velocity (ht : t ∈ Icc a b) {w : TangentSpace I (γ a)}
    (hw : ⟪w, curveVelocityWithin I γ (Icc a b) a⟫_ℝ = 0) :
    ⟪F.A t w, curveVelocityWithin I γ (Icc a b) a⟫_ℝ = 0 := by
  have h1 := ((F.isJacobiFieldOn w).forall_inner_curveVelocityWithin_eq_zero_iff
    isPreconnected_Icc F.left_mem).2 ⟨by
      simp only [F.A_left, zero_apply, map_zero, inner_zero_left],
      by rw [F.alongCurveWithin_apply F.left_mem, F.A'_left, ContinuousLinearMap.id_apply,
        F.P_left, hw]⟩ t ht
  rwa [← F.P_velocity ht, (F.P t).inner_map_map] at h1

/-- If `γ t` is not conjugate to `γ a` along `γ`, then `A t` is invertible. -/
theorem isInvertible (ht : t ∈ Ioc a b) (hconj : ¬ IsConjugateOn I γ (Icc a b) a t) :
    (F.A t).IsInvertible := by
  have hinj : Function.Injective (F.A t).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    by_contra hw0
    refine hconj (isConjugateOn_iff.2 ⟨F.left_mem, Ioc_subset_Icc_self ht, ht.1.ne, _,
      F.isJacobiFieldOn w, ?_, ?_, ?_⟩)
    · simp only [F.A_left, zero_apply, map_zero]
    · rw [ContinuousLinearMap.coe_coe] at hw
      rw [hw, map_zero]
    · by_contra! h0
      have h1 : HasDerivWithinAt (fun r ↦ F.A r w) 0 (Icc a b) a :=
        (hasDerivWithinAt_const a (Icc a b) (0 : TangentSpace I (γ a))).congr
          (fun r hr ↦ by simpa using h0 r hr) (by simp only [F.A_left, zero_apply])
      have h2 : HasDerivWithinAt (fun r ↦ F.A r w) (F.A' a w) (Icc a b) a := by
        simpa using (F.hasDerivWithinAt_A a F.left_mem).clm_apply
          (hasDerivWithinAt_const a (Icc a b) w)
      rw [F.A'_left, ContinuousLinearMap.id_apply] at h2
      exact hw0 ((F.isGeodesicCurveOn.uniqueDiffOn a F.left_mem).eq_deriv _ h2 h1)
  exact ⟨(LinearEquiv.ofInjectiveEndo (F.A t).toLinearMap hinj).toContinuousLinearEquiv, by
    ext w; rfl⟩

/-- The reading of a Jacobi field in the frame solves `y'' = -R y`. -/
theorem hasDerivWithinAt_symm_apply (hV : IsJacobiFieldOn I γ V (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ (F.P r).symm (V r))
        ((F.P t).symm (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) t)) (Icc a b) t ∧
      HasDerivWithinAt (fun r ↦ (F.P r).symm
          (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r))
        (-(F.R t ((F.P t).symm (V t)))) (Icc a b) t := by
  have hγ := F.isGeodesicCurveOn.mdifferentiableOn t ht
  refine ⟨hasDerivWithinAt_symm F.isParallelOn ht hγ (hV.differentiableWithinAt_sectionCoord ht),
    ?_⟩
  refine (hasDerivWithinAt_symm F.isParallelOn ht hγ
    (hV.differentiableWithinAt_sectionCoord_alongCurveWithin ht)).congr_deriv ?_
  apply (F.P t).injective
  rw [(F.P t).apply_symm_apply, hV.alongCurveWithin_alongCurveWithin_eq ht, map_neg, F.P_R,
    (F.P t).apply_symm_apply]

end JacobiFrame

end TopComb.CurvatureComparison
