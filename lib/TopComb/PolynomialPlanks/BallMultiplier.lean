module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# The multiplier for polynomials of degree `n` on the ball

`ballMultiplier n` is the even function `G_n(t) = ∏_{i ≥ 0} (1 - (n t / (n + 1 + 2i))²)` of a real
variable. Its zeros are the numbers `± (n + 1 + 2i) / n`. Up to a constant factor and the scaling
of the variable by `n π / 2` it is the cosine (`n` even) or the sine (`n` odd) with the `n` zeros
of smallest absolute value divided out.

* `ballMultiplier_neg`, `analyticAt_ballMultiplier`: `G_n` is even and real analytic.
* `tendsto_prod_ballMultiplier`: finite products `∏_{i < m} (1 - (s / ρ_i)²)` converge to `G_n(t)`
  if `m → ∞`, `s → t`, `ρ_i → (n + 1 + 2i) / n` and `ρ_i ≥ c (n + 1 + 2i)`.

The function is the multiplier `G_n` of Section 4 of A. Glazyrin, R. Karasev and A. Polyanskii,
*Covering by planks and avoiding zeros of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13,
11684–11700, arXiv:2112.05382, with one formula for both parities of `n`.
-/

noncomputable section

open Filter Topology

namespace TopComb.PolynomialPlanks

/-- The multiplier `G_n(t) = ∏_{i ≥ 0} (1 - (n t / (n + 1 + 2i))²)`. -/
def ballMultiplier (n : ℕ) (t : ℝ) : ℝ := ∏' i : ℕ, (1 - (n * t / (n + 1 + 2 * i)) ^ 2)

/-- The multiplier is an even function. -/
theorem ballMultiplier_neg (n : ℕ) (t : ℝ) : ballMultiplier n (-t) = ballMultiplier n t := by
  simp only [ballMultiplier, mul_neg, neg_div, neg_sq]

@[simp]
theorem ballMultiplier_zero (n : ℕ) : ballMultiplier n 0 = 1 := by
  simp [ballMultiplier]

private lemma summable_inv_sq (n : ℕ) (C : ℝ) :
    Summable fun i : ℕ => C / ((n : ℝ) + 1 + 2 * i) ^ 2 := by
  have h : Summable fun i : ℕ => |C| * (1 / ((i : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine Summable.of_norm_bounded h fun i => ?_
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_eq_mul_one_div]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  gcongr ?_ * (1 / ?_ ^ 2)
  linarith

/-- The multiplier as a function of a complex variable. -/
private def complexMultiplier (n : ℕ) (z : ℂ) : ℂ :=
  ∏' i : ℕ, (1 + -(n * z / (n + 1 + 2 * i)) ^ 2)

private lemma differentiable_complexMultiplier (n : ℕ) :
    Differentiable ℂ (complexMultiplier n) := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hu := summable_inv_sq n ((n * R) ^ 2)
  have hopen : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hprod := hu.hasProdLocallyUniformlyOn_one_add (K := Metric.ball (0 : ℂ) R)
    (f := fun (i : ℕ) (z : ℂ) => -((n : ℂ) * z / (n + 1 + 2 * i)) ^ 2) hopen
    (Eventually.of_forall fun i w hw => by
      have h1 : ‖(n : ℂ) + 1 + 2 * i‖ = (n : ℝ) + 1 + 2 * i := by
        have : (n : ℂ) + 1 + 2 * i = ((n + 1 + 2 * i : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]
        push_cast
        ring
      have h2 : ‖w‖ ≤ R := by simpa using (Metric.mem_ball.1 hw).le
      rw [norm_neg, norm_pow, norm_div, h1, norm_mul, Complex.norm_natCast, div_pow]
      gcongr)
    (fun i => by fun_prop)
  have hd : DifferentiableOn ℂ (complexMultiplier n) (Metric.ball 0 R) :=
    TendstoLocallyUniformlyOn.differentiableOn hprod
      (Eventually.of_forall fun s => by
        simp only
        fun_prop) hopen
  exact hd.differentiableAt (hopen.mem_nhds (by simp [R]))

private lemma ofReal_ballMultiplier (n : ℕ) (t : ℝ) :
    ((ballMultiplier n t : ℝ) : ℂ) = complexMultiplier n t := by
  have h : Multipliable fun i : ℕ => (1 - (n * t / (n + 1 + 2 * i)) ^ 2 : ℝ) := by
    simp only [sub_eq_add_neg]
    refine multipliable_one_add_of_summable ?_
    have := summable_inv_sq n ((n * t) ^ 2)
    simpa [div_pow, abs_of_nonneg, sq_abs] using this.norm
  rw [ballMultiplier, complexMultiplier, ← Complex.ofRealHom_eq_coe,
    h.map_tprod Complex.ofRealHom Complex.continuous_ofReal]
  simp [sub_eq_add_neg]

/-- The multiplier is real analytic. -/
theorem analyticAt_ballMultiplier (n : ℕ) (t : ℝ) : AnalyticAt ℝ (ballMultiplier n) t := by
  have h1 : AnalyticAt ℝ (complexMultiplier n) (t : ℂ) :=
    ((differentiable_complexMultiplier n).analyticAt (t : ℂ)).restrictScalars
  have h2 : AnalyticAt ℝ (fun s : ℝ => (complexMultiplier n s).re) t :=
    (Complex.reCLM.analyticAt _).comp (h1.comp (Complex.ofRealCLM.analyticAt t))
  refine h2.congr (Eventually.of_forall fun s => ?_)
  simp only [← ofReal_ballMultiplier, Complex.ofReal_re]

theorem continuous_ballMultiplier (n : ℕ) : Continuous (ballMultiplier n) :=
  continuous_iff_continuousAt.2 fun t => (analyticAt_ballMultiplier n t).continuousAt

/-- **Convergence of finite products to the multiplier**: if `m → ∞`, `s → t`,
`ρ_i → (n + 1 + 2i) / n` for every `i`, and `ρ_i ≥ c (n + 1 + 2i)` for `i < m` with a constant
`c > 0`, then `∏_{i < m} (1 - (s / ρ_i)²) → G_n(t)`. -/
theorem tendsto_prod_ballMultiplier {β : Type*} {l : Filter β} {n : ℕ} (hn : 1 ≤ n) {m : β → ℕ}
    {ρ : β → ℕ → ℝ} {s : β → ℝ} {t c : ℝ} (hc : 0 < c) (hm : Tendsto m l atTop)
    (hs : Tendsto s l (𝓝 t))
    (hρ : ∀ i : ℕ, Tendsto (fun b => ρ b i) l (𝓝 (((n : ℝ) + 1 + 2 * i) / n)))
    (hle : ∀ᶠ b in l, ∀ i < m b, c * ((n : ℝ) + 1 + 2 * i) ≤ ρ b i) :
    Tendsto (fun b => ∏ i ∈ Finset.range (m b), (1 - (s b / ρ b i) ^ 2)) l
      (𝓝 (ballMultiplier n t)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos (i : ℕ) : (0 : ℝ) < (n : ℝ) + 1 + 2 * i := by positivity
  have key := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := l) (R := ℝ)
    (f := fun b (i : ℕ) => if i < m b then -(s b / ρ b i) ^ 2 else 0)
    (g := fun i : ℕ => -(n * t / (n + 1 + 2 * i)) ^ 2)
    (summable_inv_sq n (((|t| + 1) / c) ^ 2)) (fun i => ?_) ?_
  · simp only [ballMultiplier, sub_eq_add_neg]
    refine key.congr fun b => ?_
    rw [tprod_eq_prod (s := Finset.range (m b)) (fun i hi => by simp_all)]
    exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi)]
  · have h1 : Tendsto (fun b => -(s b / ρ b i) ^ 2) l
        (𝓝 (-(t / (((n : ℝ) + 1 + 2 * i) / n)) ^ 2)) :=
      ((hs.div (hρ i) (div_pos (hpos i) hn0).ne').pow 2).neg
    have h2 : t / (((n : ℝ) + 1 + 2 * i) / n) = n * t / (n + 1 + 2 * i) := by
      have := (hpos i).ne'
      field_simp
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hm.eventually_gt_atTop i] with b hb
    rw [ite_eq_left hb]
  · have hs' : ∀ᶠ b in l, |s b| < |t| + 1 := hs.abs.eventually_lt_const (by linarith)
    filter_upwards [hle, hs'] with b hb hsb i
    split_ifs with hi
    · have h3 := hb i hi
      have h4 : 0 < c * ((n : ℝ) + 1 + 2 * i) := mul_pos hc (hpos i)
      rw [norm_neg, norm_pow, Real.norm_eq_abs, abs_div, abs_of_pos (h4.trans_le h3), ← div_pow,
        div_div]
      have h5 : |s b| / ρ b i ≤ (|t| + 1) / (c * ((n : ℝ) + 1 + 2 * i)) :=
        div_le_div₀ (by positivity) hsb.le h4 h3
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (h4.trans_le h3).le) h5 2
    · rw [norm_zero]
      positivity

end TopComb.PolynomialPlanks
