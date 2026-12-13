module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic

/-!
# Rauch comparison for the differential of the exponential map

Let `M` be a Riemannian manifold whose sectional curvatures are at most `κ`
(`TopComb.SectionalCurvatureLE`). For a tangent vector `v ∈ T_p M` with `‖v‖ < π / √κ` when
`κ > 0`, the differential of `exp_p` at `v` satisfies, for every `w ∈ T_p M`,

`⟪w, v⟫² / ‖v‖² + s_κ(‖v‖)² / ‖v‖² · ‖w⊥‖² ≤ ‖d(exp_p)_v w‖²`,

where `w⊥ = w - (⟪w, v⟫ / ‖v‖²) v` and `s_κ` is the model sine (`curvatureSine`). The right-hand
side is the pullback of the metric of `M`, the left-hand side the metric of the model space of
constant curvature `κ` in geodesic polar coordinates. The radial part is the Gauss lemma
(`TauCeti.Manifold.inner_mfderiv_riemannianExp_radial`), the angular part is Rauch's comparison
theorem (in the namespace `TauCeti.Manifold`,
`IsJacobiFieldOn.curvatureSine_mul_norm_alongCurveWithin_le_norm_of_sectionalCurvature_le`)
applied to the Jacobi field `t ↦ d(exp_p)_{t v}(t w⊥)`. The proof follows TauCeti's constant
curvature computation
`TauCeti.Manifold.norm_mfderiv_riemannianExp_of_inner_eq_zero_of_hasSectionalCurvatureAt`.

This is the input for the hinge comparison in the proof of Dekster's extension of Jung's theorem
(Theorem 7.1 of arXiv:2309.16648).

## Main results

* `TopComb.Jung.curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp`: the angular Rauch bound.
* `TopComb.Jung.model_le_norm_sq_mfderiv_riemannianExp`: the full lower bound above.
* `TopComb.Jung.injective_mfderiv_riemannianExp`: in particular `d(exp_p)_v` is injective.
-/

@[expose] public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold InnerProductSpace Real

noncomputable section

namespace TopComb

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- All sectional curvatures of `M` (for the Levi-Civita connection) are at most `κ`: for every
point `x` and every pair of linearly independent tangent vectors `u, v` at `x`,
`K(u, v) ≤ κ`. -/
def SectionalCurvatureLE (κ : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v ≤ κ

variable {I M}

theorem SectionalCurvatureLE.mono {κ κ' : ℝ} (h : SectionalCurvatureLE I M κ) (hκ : κ ≤ κ') :
    SectionalCurvatureLE I M κ' :=
  fun x u v huv ↦ (h x u v huv).trans hκ

namespace Jung

open TauCeti TauCeti.Manifold

variable [I.Boundaryless] {p : M} {v : TangentSpace I p} {κ : ℝ}

/-- **Rauch comparison for the exponential map.** Under `K ≤ κ`, the differential of `exp_p` at
`v` stretches every vector `w ⟂ v` by at least the model factor `s_{κ ‖v‖²}(1) = s_κ(‖v‖)/‖v‖`,
provided `‖v‖ < π / √κ` when `κ > 0`. -/
theorem curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp (hK : SectionalCurvatureLE I M κ)
    (hv : v ∈ expDomain I M p) (hbound : 0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2))
    (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
    curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.1 hv)
  have hradial := isJacobiFieldOn_mfderiv_riemannianExp p v w
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hD := hradial.alongCurveWithin_subset
    (uniqueDiffOn_Icc zero_lt_one 0 h0) hsub h0
  rw [alongCurveWithin_mfderiv_riemannianExp_zero] at hD
  have hvel : curveVelocityWithin I
      (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc (0 : ℝ) 1) 0 = v := by
    rw [curveVelocityWithin_subset hsub (uniqueDiffOn_Icc zero_lt_one 0 h0)
        (hradial.isGeodesicCurveOn.mdifferentiableOn 0 zero_mem_geodesicInterval),
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
        zero_mem_geodesicInterval), curveVelocity_riemannianExp_smul_zero]
  have hJ := hradial.mono (uniqueDiffOn_Icc zero_lt_one) hsub
  have hD' := hJ.alongCurveWithin_subset (uniqueDiffOn_Icc zero_lt_one 0 h0) subset_rfl h0
  have hR := hJ.curvatureSine_mul_norm_alongCurveWithin_le_norm_of_sectionalCurvature_le
    zero_le_one subset_rfl
    (by
      rw [zero_smul ℝ w]
      exact (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 • v)).map_zero)
    (by rw [hD, hvel, zero_smul, riemannianExp_zero]; exact hw)
    (fun t _ u hu ↦ hK _ u _ hu)
    (by rw [hvel]; rw [zero_smul, riemannianExp_zero, sub_zero]; exact hbound)
  rw [hD, hvel, sub_zero, one_smul, zero_smul, riemannianExp_zero, one_smul] at hR
  exact hR

/-- **The pulled-back metric dominates the model metric.** Under `K ≤ κ`, for `v ≠ 0` with
`‖v‖ < π / √κ` when `κ > 0` and every `w`,
`⟪w, v⟫² / ‖v‖² + s_{κ ‖v‖²}(1)² ‖w⊥‖² ≤ ‖d(exp_p)_v w‖²`, where `w⊥ = w - (⟪w, v⟫ / ‖v‖²) v`. -/
theorem model_le_norm_sq_mfderiv_riemannianExp (hK : SectionalCurvatureLE I M κ)
    (hv : v ∈ expDomain I M p) (hbound : 0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2))
    (hv0 : v ≠ 0) (w : TangentSpace I p) :
    ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 +
        curvatureSine (κ * ‖v‖ ^ 2) 1 ^ 2 * ‖w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ^ 2 := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  change _ ≤ ‖L w‖ ^ 2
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
  have hrauch := curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp hK hv hbound w' hw'
  have hS : 0 ≤ curvatureSine (κ * ‖v‖ ^ 2) 1 := (curvatureSine_pos one_pos hbound).le
  have hsq : (curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w'‖) ^ 2 ≤ ‖L w'‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hS (norm_nonneg _)) hrauch 2
  have hnorm : ‖L w‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 + ‖L w'‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, inner_smul_left, hgauss, norm_smul, hLv,
      Real.norm_eq_abs, mul_pow, sq_abs]
    simp
  rw [hnorm]
  have : ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 := by
    simp only [α]; field_simp
  rw [this, mul_pow] at *
  linarith

/-- **No conjugate points before `π / √κ`.** Under `K ≤ κ`, the differential of `exp_p` at `v` is
injective when `‖v‖ < π / √κ` (any `v` if `κ ≤ 0`). -/
theorem injective_mfderiv_riemannianExp (hK : SectionalCurvatureLE I M κ)
    (hv : v ∈ expDomain I M p) (hbound : 0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · intro w z hwz
    have h1 := mfderiv_riemannianExp_apply_zero (I := I) (M := M) p w
    have h2 := mfderiv_riemannianExp_apply_zero (I := I) (M := M) p z
    exact h1.symm.trans (hwz.trans h2)
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  change Function.Injective L
  refine (injective_iff_map_eq_zero L).2 fun w hw ↦ ?_
  have h := model_le_norm_sq_mfderiv_riemannianExp hK hv hbound hv0 w
  have hw0 : ‖L w‖ = 0 := by
    rw [norm_eq_zero]; exact hw
  change _ ≤ ‖L w‖ ^ 2 at h
  rw [hw0] at h
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hS : 0 < curvatureSine (κ * ‖v‖ ^ 2) 1 := curvatureSine_pos one_pos hbound
  have h1 : 0 ≤ ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by positivity
  have h2 : 0 ≤ curvatureSine (κ * ‖v‖ ^ 2) 1 ^ 2 * ‖w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 := by
    positivity
  have hin : ⟪w, v⟫_ℝ = 0 := by
    have : ⟪w, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
    · exact absurd h (by positivity)
  have hperp : ‖w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v‖ = 0 := by
    have : curvatureSine (κ * ‖v‖ ^ 2) 1 ^ 2 * ‖w - (⟪w, v⟫_ℝ / ‖v‖ ^ 2) • v‖ ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
  rw [hin, zero_div, zero_smul, sub_zero, norm_eq_zero] at hperp
  exact hperp

end Jung

end TopComb
