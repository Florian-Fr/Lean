module

public import TopComb.RiemannianCurvature.PointwiseRauch
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion

/-!
# The sectional curvatures at a point from the metric in exponential coordinates

In exponential coordinates at a point `p` of a Riemannian manifold a vector `t Y` at `t T`, where
`T` and `Y` are orthonormal, has the squared length `t² - K(T, Y) t⁴ / 3 + O(t⁵)`. In the model
space of curvature `κ` the squared length is `sn_κ(t)² = t² - κ t⁴ / 3 + o(t⁴)`. So if the metric in
exponential coordinates at `p` is near `0` at least the metric of the model space, then the
sectional curvatures at `p` are at most `κ`, and similarly for the opposite inequality.

## Main results

* `isLittleO_curvatureSine_sq`: the expansion of the square of the model sine.
* `sectionalCurvatureLEAt_iff_orthonormal`, `sectionalCurvatureGEAt_iff_orthonormal`: orthonormal
  pairs of vectors are sufficient for a bound of the sectional curvature.
* `sectionalCurvatureLEAt_of_eventually`, `sectionalCurvatureGEAt_of_eventually`: the comparison of
  the metrics near `0` implies the bound for the sectional curvatures at the point.
-/

public section

open Asymptotics Bundle CovariantDerivative Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace TopComb.RiemannianCurvature

/-! ### The expansion of the model sine -/

/-- If `f 0 = 0` and `f' = o(tⁿ)`, then `f = o(tⁿ⁺¹)`. -/
private theorem isLittleO_pow_succ_of_hasDerivAt {f f' : ℝ → ℝ} {n : ℕ}
    (h : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) (h' : f' =o[𝓝 0] fun t ↦ t ^ n) :
    f =o[𝓝 0] fun t ↦ t ^ (n + 1) := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h'.bound hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  have h1 : ∀ s ∈ uIcc 0 t, ‖f' s‖ ≤ ε * |t| ^ n := fun s hs ↦ by
    have h2 : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    have h3 := hb s (mem_ball_zero_iff.2 (lt_of_le_of_lt h2 (mem_ball_zero_iff.1 ht)))
    rw [norm_pow, Real.norm_eq_abs s] at h3
    exact h3.trans (by gcongr)
  have h2 := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (h s).hasDerivWithinAt) h1 left_mem_uIcc right_mem_uIcc
  rwa [h0, sub_zero, sub_zero, mul_assoc, Real.norm_eq_abs t, ← pow_succ, ← abs_pow] at h2

/-- **The expansion of the square of the model sine**: `sn_κ(t)² = t² - κ t⁴ / 3 + o(t⁴)`. -/
theorem isLittleO_curvatureSine_sq (κ : ℝ) :
    (fun t ↦ curvatureSine κ t ^ 2 - t ^ 2 + κ / 3 * t ^ 4) =o[𝓝 0] fun t ↦ t ^ 4 := by
  have hcont : Continuous (curvatureCosine κ) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_curvatureCosine κ t).continuousAt
  have h1 : (fun t ↦ curvatureSine κ t - t) =o[𝓝 0] fun t ↦ t ^ 1 := by
    refine isLittleO_pow_succ_of_hasDerivAt (n := 0) (f' := fun t ↦ curvatureCosine κ t - 1)
      (fun t ↦ (hasDerivAt_curvatureSine κ t).sub (hasDerivAt_id t)) (by simp) ?_
    simp only [pow_zero]
    refine (isLittleO_one_iff ℝ).2 ?_
    have : Tendsto (fun t ↦ curvatureCosine κ t - 1) (𝓝 0) (𝓝 (curvatureCosine κ 0 - 1)) :=
      (hcont.sub continuous_const).tendsto 0
    simpa using this
  have h2 : (fun t ↦ curvatureCosine κ t - 1 + κ * t ^ 2 / 2) =o[𝓝 0] fun t ↦ t ^ 2 := by
    refine isLittleO_pow_succ_of_hasDerivAt (n := 1) (f' := fun t ↦ -κ * (curvatureSine κ t - t))
      (fun t ↦ ?_) (by simp) (h1.const_mul_left _)
    refine (((hasDerivAt_curvatureCosine κ t).sub_const 1).add
      (((hasDerivAt_pow 2 t).const_mul κ).div_const 2)).congr_deriv ?_
    simp; ring
  have h3 : (fun t ↦ curvatureSine κ t - t + κ * t ^ 3 / 6) =o[𝓝 0] fun t ↦ t ^ 3 := by
    refine isLittleO_pow_succ_of_hasDerivAt (n := 2) (fun t ↦ ?_) (by simp) h2
    refine (((hasDerivAt_curvatureSine κ t).sub (hasDerivAt_id t)).add
      (((hasDerivAt_pow 3 t).const_mul κ).div_const 6)).congr_deriv ?_
    simp; ring
  -- the second factor of the difference of squares
  have h4 : (fun t ↦ curvatureSine κ t + (t - κ * t ^ 3 / 6)) =O[𝓝 0] fun t ↦ t := by
    have e1 : (fun t : ℝ ↦ κ * t ^ 3 / 6) =O[𝓝 0] fun t ↦ t := by
      have : (fun t : ℝ ↦ t ^ 3) =O[𝓝 0] fun t : ℝ ↦ t ^ 1 :=
        (isLittleO_pow_pow (by norm_num)).isBigO
      exact (this.const_mul_left (κ / 6)).congr (fun t ↦ by ring) fun t ↦ pow_one t
    have e2 := (h1.isBigO.congr_right fun t ↦ pow_one t).add
      ((isBigO_refl (fun t : ℝ ↦ t) (𝓝 0)).const_mul_left 2)
    exact (e2.sub e1).congr_left fun t ↦ by ring
  have h5 : (fun t : ℝ ↦ κ ^ 2 / 36 * t ^ 6) =o[𝓝 0] fun t ↦ t ^ 4 :=
    (isLittleO_pow_pow (by norm_num)).const_mul_left _
  have h6 := (h3.mul_isBigO h4).congr_right (g₂ := fun t : ℝ ↦ t ^ 4) fun t ↦ by ring
  exact (h6.add h5).congr_left fun t ↦ by ring

private theorem tendsto_smul_nhdsGT {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : V) :
    Tendsto (fun t : ℝ ↦ t • T) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun t : ℝ ↦ t • T := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem orthonormal_pair_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T Y : V} : Orthonormal ℝ ![T, Y] ↔ ‖T‖ = 1 ∧ ‖Y‖ = 1 ∧ ⟪T, Y⟫_ℝ = 0 := by
  refine ⟨fun h ↦ ⟨h.1 0, h.1 1, h.2 (by decide : (0 : Fin 2) ≠ 1)⟩, fun ⟨h1, h2, h3⟩ ↦
    ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · fin_cases i
    · exact h1
    · exact h2
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h3
    · exact (real_inner_comm _ _).trans h3
    · exact absurd rfl hij

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {κ : ℝ}

/-! ### Orthonormal pairs -/

/-- Every plane has an orthonormal pair with the same sectional curvature. -/
private theorem exists_orthonormal_sectionalCurvature_eq {u v : TangentSpace I p}
    (h : LinearIndependent ℝ ![u, v]) : ∃ T Y : TangentSpace I p, Orthonormal ℝ ![T, Y] ∧
      (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v =
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p T Y := by
  have hu : u ≠ 0 := h.ne_zero 0
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  set a : ℝ := -(⟪u, v⟫_ℝ / ‖u‖ ^ 2)
  set w := v + a • u
  have hw : w ≠ 0 := fun h0 ↦ by
    have := LinearIndependent.pair_iff.1 h a 1 (by rw [one_smul, add_comm]; exact h0)
    exact one_ne_zero this.2
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have huw : ⟪u, w⟫_ℝ = 0 := by
    simp only [w, a, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  refine ⟨‖u‖⁻¹ • u, ‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [orthonormal_pair_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu']
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw']
    · rw [inner_smul_left, inner_smul_right, huw, mul_zero, mul_zero]
  · rw [sectionalCurvature_smul_smul _ _ _ _ _ _ _ (inv_ne_zero hu') (inv_ne_zero hw'),
      sectionalCurvature_add_smul_right]

/-- Orthonormal pairs are sufficient for an upper bound of the sectional curvatures. -/
theorem sectionalCurvatureLEAt_iff_orthonormal : SectionalCurvatureLEAt I M κ p ↔
    ∀ T Y : TangentSpace I p, Orthonormal ℝ ![T, Y] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p T Y ≤ κ := by
  refine ⟨fun h T Y hTY ↦ h T Y hTY.linearIndependent, fun h u v huv ↦ ?_⟩
  obtain ⟨T, Y, hTY, he⟩ := exists_orthonormal_sectionalCurvature_eq huv
  exact he.trans_le (h T Y hTY)

/-- Orthonormal pairs are sufficient for a lower bound of the sectional curvatures. -/
theorem sectionalCurvatureGEAt_iff_orthonormal : SectionalCurvatureGEAt I M κ p ↔
    ∀ T Y : TangentSpace I p, Orthonormal ℝ ![T, Y] →
      κ ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p T Y := by
  refine ⟨fun h T Y hTY ↦ h T Y hTY.linearIndependent, fun h u v huv ↦ ?_⟩
  obtain ⟨T, Y, hTY, he⟩ := exists_orthonormal_sectionalCurvature_eq huv
  exact (h T Y hTY).trans_eq he.symm

/-! ### The curvature from the metric in exponential coordinates -/

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] in
private theorem modelSq_orthonormal {T Y : TangentSpace I p} (hTY : Orthonormal ℝ ![T, Y])
    {t : ℝ} (ht : 0 < t) : modelSq κ (t • T) (t • Y) = curvatureSine κ t ^ 2 := by
  obtain ⟨hT, hY, h⟩ := orthonormal_pair_iff.1 hTY
  have h1 : ‖t • T‖ = t := by rw [norm_smul, hT, mul_one, Real.norm_of_nonneg ht.le]
  have h2 : ‖t • Y‖ = t := by rw [norm_smul, hY, mul_one, Real.norm_of_nonneg ht.le]
  have h3 := norm_mul_radialFactor κ (t • T)
  rw [h1] at h3
  rw [modelSq, h1, h2, inner_smul_left, inner_smul_right, h, ← h3]
  simp; ring

/-- The difference of the squared lengths of `t Y` at `t T` in the manifold and in the model space
is `(κ - K(T, Y)) t⁴ / 3 + o(t⁴)`. -/
private theorem isLittleO_sub_modelSq {T Y : TangentSpace I p} (hTY : Orthonormal ℝ ![T, Y]) :
    (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • T) (t • Y)‖ ^ 2 -
      modelSq κ (t • T) (t • Y) - (κ - (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p T Y) / 3 * t ^ 4) =o[𝓝[>] 0]
      fun t ↦ t ^ 4 := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_abs_norm_sq_mfderiv_riemannianExp_sub_le (I := I) p
  set K := (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p T Y
  have h1 : (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • T)
      (t • Y)‖ ^ 2 - t ^ 2 + (1 / 3 : ℝ) * K * t ^ 4) =O[𝓝 0] fun t ↦ t ^ 5 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h T Y hTY t (by simpa using ht)).2
  have h2 := (h1.trans_isLittleO (isLittleO_pow_pow (by norm_num : 4 < 5))).sub
    (isLittleO_curvatureSine_sq κ)
  refine (h2.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [modelSq_orthonormal hTY ht]
  ring

private theorem nonneg_of_isLittleO {c : ℝ} {f : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t)
    (h : (fun t ↦ f t - c * t ^ 4) =o[𝓝[>] 0] fun t ↦ t ^ 4) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨t, h1, h2, ht⟩ := (hf.and ((h.bound (c := -c / 2) (by linarith)).and
    self_mem_nhdsWithin)).exists
  have ht4 : 0 < t ^ 4 := pow_pos ht 4
  rw [Real.norm_eq_abs, Real.norm_of_nonneg ht4.le] at h2
  have := (abs_le.1 h2).2
  nlinarith

/-- **Curvature at most `κ` from the metric in exponential coordinates.** If near `0` the pullback
of the Riemannian metric under `exp_p` is at least the metric of the model space of curvature `κ`,
then the sectional curvatures at `p` are at most `κ`. -/
theorem sectionalCurvatureLEAt_of_eventually
    (h : ∀ᶠ x : TangentSpace I p in 𝓝 0, ∀ z, modelSq κ x z ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x z‖ ^ 2) :
    SectionalCurvatureLEAt I M κ p := by
  refine sectionalCurvatureLEAt_iff_orthonormal.2 fun T Y hTY ↦ ?_
  have := nonneg_of_isLittleO (((tendsto_smul_nhdsGT T).eventually h).mono fun t ht ↦
    sub_nonneg.2 (ht (t • Y))) (isLittleO_sub_modelSq hTY)
  linarith

/-- **Curvature at least `κ` from the metric in exponential coordinates.** If near `0` the pullback
of the Riemannian metric under `exp_p` is at most the metric of the model space of curvature `κ`,
then the sectional curvatures at `p` are at least `κ`. -/
theorem sectionalCurvatureGEAt_of_eventually
    (h : ∀ᶠ x : TangentSpace I p in 𝓝 0, ∀ z,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x z‖ ^ 2 ≤ modelSq κ x z) :
    SectionalCurvatureGEAt I M κ p := by
  refine sectionalCurvatureGEAt_iff_orthonormal.2 fun T Y hTY ↦ ?_
  have key : ∀ a b K c : ℝ, -(a - b - (κ - K) / 3 * c) = b - a - (K - κ) / 3 * c := by
    intros; ring
  have := nonneg_of_isLittleO (((tendsto_smul_nhdsGT T).eventually h).mono fun t ht ↦
    sub_nonneg.2 (ht (t • Y))) ((isLittleO_sub_modelSq (κ := κ) hTY).neg_left.congr_left
      fun t ↦ key _ _ _ _)
  linarith

end TopComb.RiemannianCurvature
