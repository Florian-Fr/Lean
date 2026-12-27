module

public import TopComb.PolynomialPlanks.BallMultiplier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-!
# Limits of stretched Chebyshev polynomials

* `tendstoLocallyUniformly_chebyshev_cos`: `(-1)^m T_{2m}(t / 2m) → cos t`, locally uniformly.
* `tendstoLocallyUniformly_chebyshev_sin`: `(-1)^m T_{2m+1}(t / (2m + 1)) → sin t`, locally
  uniformly.
* `tendstoLocallyUniformly_prod_ballMultiplier`: let `N = n + 2m`. The product
  `∏_{i < m} (1 - (t / (N sin ((n + 1 + 2i)π / (2N))))²)`, which is `± T_N(t / N)` with the `n`
  zeros of smallest absolute value divided out and normalized at `0`, converges locally uniformly
  to `G_n(2t / (n π))`, where `G_n` is `ballMultiplier n`.

On the real line locally uniform convergence is the same as uniform convergence on compact sets.
These are the two claims of Section 4 of A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by
planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700,
arXiv:2112.05382.
-/

noncomputable section

open Real Filter Topology Polynomial

namespace TopComb.PolynomialPlanks

private lemma tendsto_uniformity_of_tendsto {β : Type*} {l : Filter β} {f g : β → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 a)) :
    Tendsto (fun b => (f b, g b)) l (uniformity ℝ) :=
  (hf.prodMk_nhds hg).mono_right (nhds_le_uniformity a)

/-- If `N → ∞` and `s → t`, then `N arcsin (s / N) → t`. -/
private lemma tendsto_mul_arcsin {β : Type*} {l : Filter β} {N s : β → ℝ} {t : ℝ}
    (hN : Tendsto N l atTop) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun b => N b * arcsin (s b / N b)) l (𝓝 t) := by
  have h0 : Tendsto (fun b => s b / N b) l (𝓝 0) := hs.div_atTop hN
  have h1 : Tendsto (fun b => arcsin (s b / N b)) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_arcsin.tendsto 0).comp h0
  have h2 : Tendsto (fun b => s b / sinc (arcsin (s b / N b))) l (𝓝 t) := by
    simpa [Function.comp_def, Pi.div_def] using
      hs.div ((continuous_sinc.tendsto 0).comp h1) (by simp)
  refine h2.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, h0.eventually (Icc_mem_nhds neg_one_lt_zero one_pos)]
    with b hb hsb
  have h3 : arcsin (s b / N b) * sinc (arcsin (s b / N b)) = s b / N b := by
    rcases eq_or_ne (arcsin (s b / N b)) 0 with h | h
    · rw [h, zero_mul, ← sin_arcsin hsb.1 hsb.2, h, sin_zero]
    · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h, sin_arcsin hsb.1 hsb.2]
  have h4 : 0 < sinc (arcsin (s b / N b)) := sinc_pos (abs_lt.2
    ⟨by linarith [neg_pi_div_two_le_arcsin (s b / N b), pi_pos],
      by linarith [arcsin_le_pi_div_two (s b / N b), pi_pos]⟩)
  rw [div_eq_iff h4.ne', mul_assoc, h3, mul_div_cancel₀ _ hb.ne']

private lemma eval_T_eq (N : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (Chebyshev.T ℝ N).eval x = cos (N * (π / 2) - N * arcsin x) := by
  have h := abs_le.1 hx
  rw [← mul_sub]
  conv_lhs => rw [← sin_arcsin h.1 h.2, ← cos_pi_div_two_sub, Chebyshev.T_real_cos]
  norm_cast

private lemma eventually_abs_div_le {β : Type*} {l : Filter β} {N s : β → ℝ} {t : ℝ}
    (hN : Tendsto N l atTop) (hs : Tendsto s l (𝓝 t)) : ∀ᶠ b in l, |s b / N b| ≤ 1 := by
  have h : Tendsto (fun b => |s b / N b|) l (𝓝 0) := by simpa using (hs.div_atTop hN).abs
  exact h.eventually_le_const one_pos

/-- **Stretched Chebyshev polynomials of even degree converge to the cosine**, locally uniformly. -/
theorem tendstoLocallyUniformly_chebyshev_cos :
    TendstoLocallyUniformly (fun (m : ℕ) (t : ℝ) =>
      (-1) ^ m * (Chebyshev.T ℝ (2 * m : ℕ)).eval (t / (2 * m : ℕ))) cos atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun x => ?_
  have hN : Tendsto (fun y : ℕ × ℝ => ((2 * y.1 : ℕ) : ℝ)) (atTop ×ˢ 𝓝 x) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun y => by omega) tendsto_fst)
  have hs : Tendsto (fun y : ℕ × ℝ => y.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  refine tendsto_uniformity_of_tendsto ((continuous_cos.tendsto x).comp hs) ?_
  refine ((continuous_cos.tendsto x).comp (tendsto_mul_arcsin hN hs)).congr' ?_
  filter_upwards [eventually_abs_div_le hN hs] with y hy
  rw [eval_T_eq _ hy, Function.comp_apply]
  have h1 : ((2 * y.1 : ℕ) : ℝ) * (π / 2) = y.1 * π := by push_cast; ring
  rw [h1, cos_nat_mul_pi_sub, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Stretched Chebyshev polynomials of odd degree converge to the sine**, locally uniformly. -/
theorem tendstoLocallyUniformly_chebyshev_sin :
    TendstoLocallyUniformly (fun (m : ℕ) (t : ℝ) =>
      (-1) ^ m * (Chebyshev.T ℝ (2 * m + 1 : ℕ)).eval (t / (2 * m + 1 : ℕ))) sin atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun x => ?_
  have hN : Tendsto (fun y : ℕ × ℝ => ((2 * y.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ 𝓝 x) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun y => by omega) tendsto_fst)
  have hs : Tendsto (fun y : ℕ × ℝ => y.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  refine tendsto_uniformity_of_tendsto ((continuous_sin.tendsto x).comp hs) ?_
  refine ((continuous_sin.tendsto x).comp (tendsto_mul_arcsin hN hs)).congr' ?_
  filter_upwards [eventually_abs_div_le hN hs] with y hy
  rw [eval_T_eq _ hy, Function.comp_apply]
  have h1 (u : ℝ) : ((2 * y.1 + 1 : ℕ) : ℝ) * (π / 2) - u = y.1 * π - (u - π / 2) := by
    push_cast
    ring
  rw [h1, cos_nat_mul_pi_sub, cos_sub_pi_div_two, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Convergence of the Chebyshev products to the multiplier**: with `N = n + 2m`, the products
`∏_{i < m} (1 - (t / (N sin ((n + 1 + 2i)π / (2N))))²)` converge to `G_n(2t / (n π))` locally
uniformly in `t` as `m → ∞`. -/
theorem tendstoLocallyUniformly_prod_ballMultiplier {n : ℕ} (hn : 1 ≤ n) :
    TendstoLocallyUniformly (fun (m : ℕ) (t : ℝ) => ∏ i ∈ Finset.range m,
      (1 - (t / ((n + 2 * m : ℕ) *
        sin (((n : ℝ) + 1 + 2 * i) * π / (2 * (n + 2 * m : ℕ))))) ^ 2))
      (fun t => ballMultiplier n (2 * t / (n * π))) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun x => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : Tendsto (fun y : ℕ × ℝ => ((n + 2 * y.1 : ℕ) : ℝ)) (atTop ×ˢ 𝓝 x) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun y => by omega) tendsto_fst)
  have hs : Tendsto (fun y : ℕ × ℝ => 2 * y.2 / (n * π)) (atTop ×ˢ 𝓝 x)
      (𝓝 (2 * x / (n * π))) := (tendsto_snd.const_mul 2).div_const _
  refine tendsto_uniformity_of_tendsto (((continuous_ballMultiplier n).tendsto _).comp hs) ?_
  refine (tendsto_prod_ballMultiplier hn (m := fun y : ℕ × ℝ => y.1)
    (ρ := fun y i => 2 / (n * π) * ((n + 2 * y.1 : ℕ) *
        sin (((n : ℝ) + 1 + 2 * i) * π / (2 * (n + 2 * y.1 : ℕ)))))
    (by positivity : 0 < 2 / (n * π)) tendsto_fst hs (fun i => ?_) ?_).congr fun y => ?_
  · have h1 : Tendsto (fun y : ℕ × ℝ => ((n : ℝ) + 1 + 2 * i) * π / (2 * (n + 2 * y.1 : ℕ)))
        (atTop ×ˢ 𝓝 x) (𝓝 0) := tendsto_const_nhds.div_atTop (hN.const_mul_atTop two_pos)
    have h2 := (((continuous_sinc.tendsto 0).comp h1).const_mul (((n : ℝ) + 1 + 2 * i) / n))
    rw [sinc_zero, mul_one] at h2
    refine h2.congr fun y => ?_
    have h3 : (0 : ℝ) < (n + 2 * y.1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 2 * y.1)
    have h4 : ((n : ℝ) + 1 + 2 * i) * π / (2 * (n + 2 * y.1 : ℕ)) ≠ 0 := by positivity
    rw [Function.comp_apply, sinc_of_ne_zero h4]
    field_simp
  · refine Eventually.of_forall fun y i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : (0 : ℝ) < (n + 2 * y.1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 2 * y.1)
    have h4 : ((n : ℝ) + 1 + 2 * i) ≤ (n + 2 * y.1 : ℕ) := by
      exact_mod_cast (by omega : n + 1 + 2 * i ≤ n + 2 * y.1)
    have h5 := mul_le_sin (x := ((n : ℝ) + 1 + 2 * i) * π / (2 * (n + 2 * y.1 : ℕ)))
      (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [pi_pos])
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 h3.le)
    field_simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [show 2 * y.2 / (n * π) = 2 / (n * π) * y.2 by ring,
      mul_div_mul_left _ _ (by positivity : 2 / (n * π) ≠ 0)]

end TopComb.PolynomialPlanks
