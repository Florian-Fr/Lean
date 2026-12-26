module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
import TopComb.CurvatureComparison.Rauch

/-!
# The differential of the exponential map for curvature bounded below

Let `M` be a Riemannian manifold with sectional curvature at least `κ`, and let `v` be a tangent
vector at `p` such that the differential of `exp_p` is injective at `t v` for `0 < t < 1`. Then the
differential of `exp_p` at `v` is at most that of the model space of curvature `κ`:

`‖d(exp_p)_v w‖² ≤ ⟪w, v⟫² / ‖v‖² + (sn ‖v‖ / ‖v‖)² ‖w⊥‖²`,

where `w⊥` is the part of `w` orthogonal to `v`. The factor `sn ‖v‖ / ‖v‖` is written as
`curvatureSine (κ * ‖v‖ ^ 2) 1`. The reverse inequality for curvature at most `κ` is
`TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp`. On a normal domain the hypothesis on the
differentials holds.

This is the theorem of Rauch for a lower curvature bound in the form of a comparison of metrics in
geodesic polar coordinates; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Section 6.5.

## Main results

* `SectionalCurvatureGE`: the sectional curvatures of a manifold are at least `κ`.
* `norm_mfderiv_riemannianExp_le_curvatureSine_mul`: the bound for vectors orthogonal to `v`.
* `norm_sq_mfderiv_riemannianExp_le_model`: the bound for all vectors.
* `norm_sq_mfderiv_riemannianExp_le_model_of_isNormalDomain`: the bound on a normal domain.
-/

@[expose] public section

open Bundle CovariantDerivative Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TopComb.CurvatureComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- All sectional curvatures of `M` (for the Levi-Civita connection) are at least `κ`: for every
point `x` and every pair of linearly independent tangent vectors `u, v` at `x`, `κ ≤ K(u, v)`. -/
def SectionalCurvatureGE (κ : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    κ ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v

variable {I M}

theorem SectionalCurvatureGE.mono {κ κ' : ℝ} (h : SectionalCurvatureGE I M κ) (hκ : κ' ≤ κ) :
    SectionalCurvatureGE I M κ' :=
  fun x u v huv ↦ hκ.trans (h x u v huv)

variable [I.Boundaryless] {p : M} {v : TangentSpace I p} {κ : ℝ}

/-- **The theorem of Rauch for the exponential map and curvature at least `κ`.** If the differential
of `exp_p` is injective at `t v` for `0 < t < 1`, then at `v` it stretches a vector orthogonal to
`v` by at most the factor `sn ‖v‖ / ‖v‖` of the model space of curvature `κ`. -/
theorem norm_mfderiv_riemannianExp_le_curvatureSine_mul (hK : SectionalCurvatureGE I M κ)
    (hv : v ∈ expDomain I M p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)))
    (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤
      curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖ := by
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.1 hv)
  have hradial := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hD := hradial.alongCurveWithin_subset (hu 0 h0) hsub h0
  rw [alongCurveWithin_mfderiv_riemannianExp_zero] at hD
  have hvel : curveVelocityWithin I
      (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc (0 : ℝ) 1) 0 = v := by
    rw [curveVelocityWithin_subset hsub (hu 0 h0)
        (hradial.isGeodesicCurveOn.mdifferentiableOn 0 zero_mem_geodesicInterval),
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
        zero_mem_geodesicInterval), curveVelocity_riemannianExp_smul_zero]
  have hJ := hradial.mono hu hsub
  have hR := norm_le_curvatureSine_mul_of_le_sectionalCurvature hJ
    (by
      rw [zero_smul ℝ w]
      exact (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 • v)).map_zero)
    (by rw [hD, hvel, zero_smul, riemannianExp_zero]; exact hw)
    (fun t ht h ↦ (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hJ.isGeodesicCurveOn
      isPreconnected_Icc hsub h0 (Ioo_subset_Icc_self ht) ht.1.ne').1 h (hinj t ht))
    (fun t _ u hu ↦ hK _ u _ hu) 1 (right_mem_Icc.2 zero_le_one)
  rw [hD, hvel, sub_zero, one_smul, zero_smul, riemannianExp_zero, one_smul] at hR
  exact hR

/-- **The pulled-back metric is at most the model metric** for curvature at least `κ`: if `v ≠ 0`
and the differential of `exp_p` is injective at `t v` for `0 < t < 1`, then
`‖d(exp_p)_v w‖² ≤ ⟪w, v⟫² / ‖v‖² + s² ‖w⊥‖²` with `s = curvatureSine (κ * ‖v‖ ^ 2) 1` and
`w⊥ = w - (⟪w, v⟫ / ‖v‖²) v`. -/
theorem norm_sq_mfderiv_riemannianExp_le_model (hK : SectionalCurvatureGE I M κ)
    (hv : v ∈ expDomain I M p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)))
    (hv0 : v ≠ 0) (w : TangentSpace I p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 ≤
      ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 +
        curvatureSine (κ * ‖v‖ ^ 2) 1 ^ 2 * ‖w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  change ‖L w‖ ^ 2 ≤ _
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set α := ⟪w, v⟫_ℝ / ‖v‖ ^ 2
  set w' := w - α • v
  have hw' : ⟪w', v⟫_ℝ = 0 := by
    simp only [w', inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, α,
      RCLike.conj_to_real]
    field_simp; ring
  have hdecomp : L w = α • L v + L w' := by
    simp only [w', map_sub, map_smul]; abel
  have hgauss : ⟪L v, L w'⟫_ℝ = 0 := by
    rw [show ⟪L v, L w'⟫_ℝ = ⟪v, w'⟫_ℝ from inner_mfderiv_riemannianExp_radial hv,
      real_inner_comm, hw']
  have hLv : ‖L v‖ = ‖v‖ := norm_mfderiv_riemannianExp_radial hv
  have hsq : ‖L w'‖ ^ 2 ≤ (curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_mfderiv_riemannianExp_le_curvatureSine_mul hK hv hinj w' hw') 2
  have hnorm : ‖L w‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 + ‖L w'‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, inner_smul_left, hgauss, norm_smul, hLv,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp
  have h1 : ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 := by
    simp only [α]; field_simp
  rw [hnorm, h1, ← mul_pow]
  linarith

/-- **The pulled-back metric is at most the model metric on a normal domain**, for curvature at
least `κ`. -/
theorem norm_sq_mfderiv_riemannianExp_le_model_of_isNormalDomain {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (hK : SectionalCurvatureGE I M κ) (hv : v ∈ U) (hv0 : v ≠ 0)
    (w : TangentSpace I p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 ≤
      ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 +
        curvatureSine (κ * ‖v‖ ^ 2) 1 ^ 2 * ‖w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 :=
  norm_sq_mfderiv_riemannianExp_le_model hK (hU.subset_expDomain hv)
    (fun _ ht ↦ hU.injective_mfderiv_riemannianExp (hU.smul_mem hv ht.1.le ht.2.le)) hv0 w

end TopComb.CurvatureComparison
