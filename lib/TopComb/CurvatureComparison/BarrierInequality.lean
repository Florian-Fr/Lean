module

public import TopComb.LengthSpaces.ModelFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The differential inequality `f'' + κ f ≤ c` in the barrier sense

Let `f` be a real function. The inequality `f'' ≤ c` holds at a point `t` **in the barrier sense**,
`BarrierLE f t c`, if for every `ε > 0` there is a quadratic polynomial with second derivative
`c + ε` that agrees with `f` at `t` and is at least `f` near `t`. No derivative of `f` is needed.
A `C²` function `g ≥ f` near `t` with `g t = f t` and `g'' t ≤ c` is such a barrier
(`BarrierLE.of_hasDerivAt`). `BarrierGE f t c` is the inequality `c ≤ f''`, with barriers from
below.

The file compares functions with `f'' + κ f ≤ c` with the solutions of `h'' + κ h = c`, for every
real `κ` and without a distinction of cases. Write `sn = curvatureSine κ`, `cs = curvatureCosine κ`
and `hav r = sn (r / 2) ^ 2`. For `κ > 0` the length `b - a` of the interval is less than `π / √κ`;
this is the condition `√κ * (b - a) < π`, which holds always for `κ ≤ 0`.

Distances in spaces with a curvature bound are the main example: along a shortest path `γ`, the
function `f t = 2 * hav κ (dist z (γ t))` satisfies `f'' + κ f ≤ 1` for curvature at least `κ` and
`f'' + κ f ≥ 1` for curvature at most `κ`; see `TopComb.CurvatureComparison.TriangleInequality`.

## Main results

* `le_of_barrierLE_of_barrierGE`: a function with `f'' + κ f ≤ c` is at least a function with
  `h'' + κ h ≥ c`, if this holds at the ends of the interval.
* `threePoint_le_of_barrierLE`, `le_threePoint_of_barrierGE`: the comparison with the explicit
  solution, an inequality for the values at three points.
* `forall_barrierLE_iff_threePoint`, `forall_barrierGE_iff_threePoint`: for a continuous function
  the differential inequality is equivalent to the inequality for all triples of points.
* `le_model_of_barrierLE`, `model_le_of_barrierGE`: the comparison for given initial values.

The comparison only uses second differences, and it holds for the weaker hypothesis
`SymmetricLE f t c`: there are arbitrarily small `h > 0` with
`f (t + h) + f (t - h) - 2 * f t ≤ (c + ε) * h ^ 2`.
-/

@[expose] public section

open Filter Set Real TauCeti TopComb.LengthSpaces
open scoped Topology

noncomputable section

namespace TopComb.CurvatureComparison

variable {f g h : ℝ → ℝ} {t a b c d κ : ℝ}

/-! ### Second derivatives in the barrier sense -/

/-- The inequality `f'' ≤ c` at the point `t` **in the barrier sense**: for every `ε > 0` there is a
quadratic polynomial with second derivative `c + ε` that agrees with `f` at `t` and is at least `f`
near `t`. -/
def BarrierLE (f : ℝ → ℝ) (t c : ℝ) : Prop :=
  ∀ ε > 0, ∃ p : ℝ, ∀ᶠ s in 𝓝 t, f s ≤ f t + p * (s - t) + (c + ε) / 2 * (s - t) ^ 2

/-- The inequality `c ≤ f''` at the point `t` **in the barrier sense**: for every `ε > 0` there is a
quadratic polynomial with second derivative `c - ε` that agrees with `f` at `t` and is at most `f`
near `t`. -/
def BarrierGE (f : ℝ → ℝ) (t c : ℝ) : Prop :=
  ∀ ε > 0, ∃ p : ℝ, ∀ᶠ s in 𝓝 t, f t + p * (s - t) + (c - ε) / 2 * (s - t) ^ 2 ≤ f s

/-- The inequality `f'' ≤ c` at the point `t` for second differences: for every `ε > 0` there are
arbitrarily small `h > 0` with `f (t + h) + f (t - h) - 2 * f t ≤ (c + ε) * h ^ 2`. This is weaker
than `BarrierLE f t c`. -/
def SymmetricLE (f : ℝ → ℝ) (t c : ℝ) : Prop :=
  ∀ ε > 0, ∃ᶠ h in 𝓝[>] (0 : ℝ), f (t + h) + f (t - h) - 2 * f t ≤ (c + ε) * h ^ 2

theorem barrierGE_iff_neg : BarrierGE f t c ↔ BarrierLE (fun s => -f s) t (-c) := by
  constructor
  · intro H ε hε
    obtain ⟨p, hp⟩ := H ε hε
    exact ⟨-p, hp.mono fun s hs => by linear_combination hs⟩
  · intro H ε hε
    obtain ⟨p, hp⟩ := H ε hε
    exact ⟨-p, hp.mono fun s hs => by linear_combination hs⟩

theorem barrierLE_iff_neg : BarrierLE f t c ↔ BarrierGE (fun s => -f s) t (-c) := by
  rw [barrierGE_iff_neg]
  simp only [neg_neg]

theorem BarrierLE.mono (H : BarrierLE f t c) (hcd : c ≤ d) : BarrierLE f t d := fun ε hε => by
  obtain ⟨p, hp⟩ := H ε hε
  exact ⟨p, hp.mono fun s hs => hs.trans (by nlinarith [sq_nonneg (s - t)])⟩

theorem BarrierGE.mono (H : BarrierGE f t c) (hcd : d ≤ c) : BarrierGE f t d :=
  barrierGE_iff_neg.2 ((barrierGE_iff_neg.1 H).mono (neg_le_neg hcd))

/-- It suffices to have the inequality for all larger bounds. -/
theorem BarrierLE.of_forall_gt (H : ∀ d > c, BarrierLE f t d) : BarrierLE f t c := fun ε hε => by
  obtain ⟨p, hp⟩ := H (c + ε / 2) (by linarith) (ε / 2) (by linarith)
  exact ⟨p, hp.mono fun s hs => hs.trans (le_of_eq (by ring))⟩

theorem BarrierGE.of_forall_lt (H : ∀ d < c, BarrierGE f t d) : BarrierGE f t c :=
  barrierGE_iff_neg.2 (.of_forall_gt fun d hd => by
    simpa using barrierGE_iff_neg.1 (H (-d) (by linarith)))

/-- A function that is touched from above at `t` by a function with `g'' ≤ c` in the barrier sense
has the same property. -/
theorem BarrierLE.of_le (H : BarrierLE g t c) (hle : ∀ᶠ s in 𝓝 t, f s ≤ g s) (heq : f t = g t) :
    BarrierLE f t c := fun ε hε => by
  obtain ⟨p, hp⟩ := H ε hε
  exact ⟨p, (hp.and hle).mono fun s hs => heq ▸ hs.2.trans hs.1⟩

theorem BarrierGE.of_le (H : BarrierGE g t c) (hle : ∀ᶠ s in 𝓝 t, g s ≤ f s) (heq : f t = g t) :
    BarrierGE f t c := fun ε hε => by
  obtain ⟨p, hp⟩ := H ε hε
  exact ⟨p, (hp.and hle).mono fun s hs => heq ▸ hs.1.trans hs.2⟩

theorem BarrierLE.add (hf : BarrierLE f t c) (hg : BarrierLE g t d) :
    BarrierLE (fun s => f s + g s) t (c + d) := fun ε hε => by
  obtain ⟨p, hp⟩ := hf (ε / 2) (by linarith)
  obtain ⟨q, hq⟩ := hg (ε / 2) (by linarith)
  exact ⟨p + q, (hp.and hq).mono fun s hs => (add_le_add hs.1 hs.2).trans (le_of_eq (by ring))⟩

theorem BarrierGE.add (hf : BarrierGE f t c) (hg : BarrierGE g t d) :
    BarrierGE (fun s => f s + g s) t (c + d) := fun ε hε => by
  obtain ⟨p, hp⟩ := hf (ε / 2) (by linarith)
  obtain ⟨q, hq⟩ := hg (ε / 2) (by linarith)
  exact ⟨p + q, (hp.and hq).mono fun s hs => (add_le_add hs.1 hs.2).trans' (le_of_eq (by ring))⟩

theorem BarrierLE.const_mul (hf : BarrierLE f t c) (hd : 0 ≤ d) :
    BarrierLE (fun s => d * f s) t (d * c) := fun ε hε => by
  obtain ⟨p, hp⟩ := hf (ε / (d + 1)) (by positivity)
  refine ⟨d * p, hp.mono fun s hs => (mul_le_mul_of_nonneg_left hs hd).trans ?_⟩
  have h1 : d * (ε / (d + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (s - t))]

theorem BarrierGE.const_mul (hf : BarrierGE f t c) (hd : 0 ≤ d) :
    BarrierGE (fun s => d * f s) t (d * c) := by
  rw [barrierGE_iff_neg] at hf ⊢
  simpa only [mul_neg] using hf.const_mul hd

/-- Taylor's formula with the remainder of Peano, for the second derivative at one point. -/
private theorem eventually_abs_taylor_le {g' : ℝ → ℝ} (hg : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' c t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, |g s - g t - g' t * (s - t) - c / 2 * (s - t) ^ 2| ≤ ε * (s - t) ^ 2 := by
  have h1 : ∀ᶠ s in 𝓝 t, |g' s - g' t - c * (s - t)| ≤ ε * |s - t| := by
    have := (hasDerivAt_iff_isLittleO.1 hg').def hε
    filter_upwards [this] with s hs
    simpa [mul_comm] using hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and h1)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  -- The derivative of the remainder is at most `ε |s - t|` on the segment from `t` to `s`.
  have hseg : ∀ r ∈ uIcc t s, r ∈ Metric.ball t δ ∧ |r - t| ≤ |s - t| := by
    intro r hr
    have h2 : |r - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc hr
    exact ⟨by rw [Metric.mem_ball, Real.dist_eq] at hs ⊢; exact h2.trans_lt hs, h2⟩
  have hd : ∀ r ∈ uIcc t s, HasDerivWithinAt
      (fun r => g r - g t - g' t * (r - t) - c / 2 * (r - t) ^ 2)
      (g' r - g' t - c * (r - t)) (uIcc t s) r := by
    intro r hr
    have h2 := (hball r (hseg r hr).1).1
    refine HasDerivAt.hasDerivWithinAt (HasDerivAt.congr_deriv (((h2.sub_const (g t)).sub
      (((hasDerivAt_id r).sub_const t).const_mul (g' t))).sub
      ((((hasDerivAt_id r).sub_const t).pow 2).const_mul (c / 2))) ?_)
    simp
    ring
  have hb := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := ε * |s - t|) (fun r hr => ((hball r (hseg r hr).1).2).trans
      (mul_le_mul_of_nonneg_left (hseg r hr).2 hε.le)) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hb
  rwa [mul_assoc, ← sq, sq_abs] at hb

/-- A function that is twice differentiable at `t` satisfies `f'' ≤ c` in the barrier sense if its
second derivative is at most `c`. -/
theorem barrierLE_of_hasDerivAt {g' : ℝ → ℝ} (hg : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' d t) (hdc : d ≤ c) : BarrierLE g t c := by
  refine BarrierLE.mono (fun ε hε => ⟨g' t, ?_⟩) hdc
  filter_upwards [eventually_abs_taylor_le hg hg' (half_pos hε)] with s hs
  linear_combination (abs_le.1 hs).2

theorem barrierGE_of_hasDerivAt {g' : ℝ → ℝ} (hg : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' d t) (hcd : c ≤ d) : BarrierGE g t c :=
  barrierGE_iff_neg.2 (barrierLE_of_hasDerivAt (hg.mono fun _ hs => hs.neg) hg'.neg
    (neg_le_neg hcd))

/-- **Barriers.** Let `g ≥ f` near `t`, with equality at `t`, be a function with `g'' t = d ≤ c`.
Then `f'' ≤ c` at `t` in the barrier sense. -/
theorem BarrierLE.of_hasDerivAt {g' : ℝ → ℝ} (hle : ∀ᶠ s in 𝓝 t, f s ≤ g s) (heq : f t = g t)
    (hg : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' d t) (hdc : d ≤ c) :
    BarrierLE f t c :=
  (barrierLE_of_hasDerivAt hg hg' hdc).of_le hle heq

/-- **Barriers.** Let `g ≤ f` near `t`, with equality at `t`, be a function with `g'' t = d ≥ c`.
Then `c ≤ f''` at `t` in the barrier sense. -/
theorem BarrierGE.of_hasDerivAt {g' : ℝ → ℝ} (hle : ∀ᶠ s in 𝓝 t, g s ≤ f s) (heq : f t = g t)
    (hg : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' d t) (hcd : c ≤ d) :
    BarrierGE f t c :=
  (barrierGE_of_hasDerivAt hg hg' hcd).of_le hle heq

theorem BarrierLE.eventually_symmetric (H : BarrierLE f t c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), f (t + h) + f (t - h) - 2 * f t ≤ (c + ε) * h ^ 2 := by
  obtain ⟨p, hp⟩ := H ε hε
  have h1 : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) :=
    ((continuous_const_add t).tendsto' 0 t (add_zero t)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ => t - h) (𝓝[>] 0) (𝓝 t) :=
    ((continuous_const.sub continuous_id).tendsto' 0 t (sub_zero t)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually hp, h2.eventually hp] with h hh1 hh2
  linear_combination hh1 + hh2

theorem BarrierLE.symmetricLE (H : BarrierLE f t c) : SymmetricLE f t c :=
  fun _ hε => (H.eventually_symmetric hε).frequently

theorem SymmetricLE.add_barrierLE (hf : SymmetricLE f t c) (hg : BarrierLE g t d) :
    SymmetricLE (fun s => f s + g s) t (c + d) := fun ε hε => by
  refine ((hf (ε / 2) (by linarith)).and_eventually
    (hg.eventually_symmetric (half_pos hε))).mono fun h hh => ?_
  linear_combination hh.1 + hh.2

/-! ### The comparison -/

/-- **Maximum principle.** Let `u` be continuous on `[a, b]` with `u'' + K u ≤ 0` in `(a, b)`, in
the sense of second differences, and let there be a positive function `w` with `w'' + K w < 0`. If
`u` is nonnegative at `a` and `b`, then it is nonnegative on `[a, b]`. The coefficient `K` is an
arbitrary function. -/
theorem nonneg_of_symmetricLE {u w e K : ℝ → ℝ} (hu : ContinuousOn u (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, 0 < w t)
    (hwe : ∀ t ∈ Ioo a b, BarrierLE w t (e t)) (he : ∀ t ∈ Ioo a b, e t + K t * w t < 0)
    (huK : ∀ t ∈ Ioo a b, SymmetricLE u t (-(K t * u t))) (ha : 0 ≤ u a) (hb : 0 ≤ u b) :
    ∀ t ∈ Icc a b, 0 ≤ u t := by
  by_contra! hneg
  obtain ⟨t₁, ht₁, hut₁⟩ := hneg
  -- The quotient `u / w` has a negative minimum at an interior point `t₀`.
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, ht₁⟩
    (hu.div hw fun t ht => (hw0 t ht).ne')
  have hq : u t₀ / w t₀ < 0 := (hmin ht₁).trans_lt (div_neg_of_neg_of_pos hut₁ (hw0 t₁ ht₁))
  have hut₀ : u t₀ < 0 := by
    by_contra! h0
    exact hq.not_ge (div_nonneg h0 (hw0 t₀ ht₀).le)
  have ht₀' : t₀ ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne ht₀.1 fun h => ?_, lt_of_le_of_ne ht₀.2 fun h => ?_⟩
    · exact (h ▸ hut₀).not_ge ha
    · exact (h ▸ hut₀).not_ge hb
  set m := -(u t₀ / w t₀)
  have hm : 0 < m := neg_pos.2 hq
  have hum : u t₀ = -(m * w t₀) := by
    simp only [m, neg_mul, neg_neg]
    rw [div_mul_cancel₀ _ (hw0 t₀ ht₀).ne']
  have hv : ∀ t ∈ Icc a b, 0 ≤ u t + m * w t := by
    intro t ht
    have h1 : u t₀ / w t₀ ≤ u t / w t := hmin ht
    rw [le_div_iff₀ (hw0 t ht)] at h1
    simp only [m]
    linarith
  -- The second differences of `u + m w` at `t₀` are nonnegative, but `(u + m w)'' < 0`.
  have hS := (huK t₀ ht₀').add_barrierLE ((hwe t₀ ht₀').const_mul hm.le)
  set η := -(m * (e t₀ + K t₀ * w t₀))
  have hη : 0 < η := neg_pos.2 (mul_neg_of_pos_of_neg hm (he t₀ ht₀'))
  have hnear : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ t₀ + h ∈ Icc a b ∧ t₀ - h ∈ Icc a b := by
    have h1 : Ioo (0 : ℝ) (min (b - t₀) (t₀ - a)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min (sub_pos.2 ht₀'.2) (sub_pos.2 ht₀'.1))
    filter_upwards [h1] with h hh
    have h2 := lt_min_iff.1 hh.2
    exact ⟨hh.1, ⟨by linarith [ht₀.1, hh.1], by linarith⟩, ⟨by linarith, by linarith [ht₀.2, hh.1]⟩⟩
  obtain ⟨h, hh1, h0, hh2, hh3⟩ := ((hS (η / 2) (half_pos hη)).and_eventually hnear).exists
  have h1 := hv _ hh2
  have h2 := hv _ hh3
  have h3 : -(K t₀ * u t₀) + m * e t₀ + η / 2 = -(η / 2) := by
    simp only [η]
    rw [hum]
    ring
  rw [h3] at hh1
  have h4 : 0 < η / 2 * h ^ 2 := by positivity
  nlinarith

/-- The first positive zero `π / √κ` of the model sine depends continuously on `κ`. -/
private theorem exists_gt_sqrt_mul_lt (h : √κ * d < π) : ∃ κ' > κ, √κ' * d < π := by
  have h1 : ∀ᶠ x in 𝓝 κ, √x * d < π :=
    ((continuous_sqrt.mul continuous_const).tendsto κ).eventually_lt_const h
  obtain ⟨κ', h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi κ))).exists
  exact ⟨κ', h3, h2⟩

/-- The maximum principle for a constant coefficient: a function with `u'' + κ u ≤ 0` that is
nonnegative at the ends of an interval of length less than `π / √κ` is nonnegative. -/
theorem nonneg_of_symmetricLE_const {u : ℝ → ℝ} (hab : √κ * (b - a) < π)
    (hu : ContinuousOn u (Icc a b)) (huκ : ∀ t ∈ Ioo a b, SymmetricLE u t (-(κ * u t)))
    (ha : 0 ≤ u a) (hb : 0 ≤ u b) : ∀ t ∈ Icc a b, 0 ≤ u t := by
  obtain ⟨κ', hκ', hab'⟩ := exists_gt_sqrt_mul_lt hab
  have hpos : ∀ t ∈ Icc a b, 0 < curvatureCosine κ' (t - (a + b) / 2) := by
    intro t ht
    have h1 : curvatureCosine κ' |t - (a + b) / 2| = curvatureCosine κ' (t - (a + b) / 2) := by
      rcases abs_choice (t - (a + b) / 2) with h | h
      · rw [h]
      · rw [h, curvatureCosine_neg]
    rw [← h1]
    refine cs_pos (abs_nonneg _) ?_
    have h2 : |t - (a + b) / 2| ≤ (b - a) / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc √κ' * |t - (a + b) / 2| ≤ √κ' * ((b - a) / 2) :=
          mul_le_mul_of_nonneg_left h2 (sqrt_nonneg _)
      _ < π / 2 := by linarith
  refine nonneg_of_symmetricLE (w := fun t => curvatureCosine κ' (t - (a + b) / 2))
    (e := fun t => -κ' * curvatureCosine κ' (t - (a + b) / 2)) (K := fun _ => κ) hu
    (((contDiff_curvatureCosine κ').continuous.comp (continuous_sub_right _)).continuousOn) hpos
    (fun t _ => ?_) (fun t ht => ?_) huκ ha hb
  · exact barrierLE_of_hasDerivAt (g' := fun s => -κ' * curvatureSine κ' (s - (a + b) / 2))
      (Eventually.of_forall fun s => (hasDerivAt_curvatureCosine κ' _).comp_sub_const s _)
      (((hasDerivAt_curvatureSine κ' _).comp_sub_const t _).const_mul (-κ')) le_rfl
  · nlinarith [hpos t (Ioo_subset_Icc_self ht)]

/-- **Comparison for `f'' + κ f ≤ c`.** On an interval of length less than `π / √κ` let
`f'' + κ f ≤ c` in the sense of second differences and `h'' + κ h ≥ c` in the barrier sense. If
`h ≤ f` at the ends of the interval, then `h ≤ f` on the interval. -/
theorem le_of_symmetricLE_of_barrierGE (hab : √κ * (b - a) < π) (hf : ContinuousOn f (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hfκ : ∀ t ∈ Ioo a b, SymmetricLE f t (c - κ * f t))
    (hhκ : ∀ t ∈ Ioo a b, BarrierGE h t (c - κ * h t)) (ha : h a ≤ f a) (hb : h b ≤ f b) :
    ∀ t ∈ Icc a b, h t ≤ f t := by
  have key := nonneg_of_symmetricLE_const (u := fun t => f t + -h t) hab (hf.add hh.neg)
    (fun t ht => ?_) (by linarith) (by linarith)
  · intro t ht
    linarith [key t ht]
  · convert! (hfκ t ht).add_barrierLE (barrierGE_iff_neg.1 (hhκ t ht)) using 1
    ring

/-- **Comparison for `f'' + κ f ≤ c` in the barrier sense.** On an interval of length less than
`π / √κ` let `f'' + κ f ≤ c` and `h'' + κ h ≥ c`. If `h ≤ f` at the ends of the interval, then
`h ≤ f` on the interval. -/
theorem le_of_barrierLE_of_barrierGE (hab : √κ * (b - a) < π) (hf : ContinuousOn f (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hfκ : ∀ t ∈ Ioo a b, BarrierLE f t (c - κ * f t))
    (hhκ : ∀ t ∈ Ioo a b, BarrierGE h t (c - κ * h t)) (ha : h a ≤ f a) (hb : h b ≤ f b) :
    ∀ t ∈ Icc a b, h t ≤ f t :=
  le_of_symmetricLE_of_barrierGE hab hf hh (fun t ht => (hfκ t ht).symmetricLE) hhκ ha hb

/-! ### The explicit solution -/

/-- `hav κ' = sn / 2`. -/
theorem hasDerivAt_hav (κ r : ℝ) : HasDerivAt (hav κ) (curvatureSine κ r / 2) r := by
  have h1 := ((hasDerivAt_curvatureSine κ (r / 2)).comp r ((hasDerivAt_id r).div_const 2)).pow 2
  have h2 := sn_add κ (r / 2) (r / 2)
  rw [add_halves] at h2
  refine h1.congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  rw [h2]
  push_cast
  ring

/-- The solution of `h'' + κ h = c` with the values `A` at `a` and `B` at `b`, multiplied by
`sn (b - a)`. -/
def threePoint (κ c a b A B t : ℝ) : ℝ :=
  curvatureSine κ (b - t) * A + curvatureSine κ (t - a) * B -
    4 * c * (curvatureSine κ ((b - a) / 2) * curvatureSine κ ((t - a) / 2) *
      curvatureSine κ ((b - t) / 2))

@[simp] theorem threePoint_left (κ c a b A B : ℝ) :
    threePoint κ c a b A B a = curvatureSine κ (b - a) * A := by
  simp [threePoint]

@[simp] theorem threePoint_right (κ c a b A B : ℝ) :
    threePoint κ c a b A B b = curvatureSine κ (b - a) * B := by
  simp [threePoint]

/-- The first derivative of `threePoint`. -/
private def threePointDeriv (κ c a b A B t : ℝ) : ℝ :=
  -(curvatureCosine κ (b - t) * A) + curvatureCosine κ (t - a) * B +
    2 * c * (curvatureSine κ ((b - a) / 2) * curvatureSine κ (t - (a + b) / 2))

private theorem threePoint_eq (κ c a b A B t : ℝ) : threePoint κ c a b A B t =
    curvatureSine κ (b - t) * A + curvatureSine κ (t - a) * B -
      4 * c * (curvatureSine κ ((b - a) / 2) *
        (hav κ ((b - a) / 2) - hav κ (t - (a + b) / 2))) := by
  have h1 := hav_add_sub_hav_sub κ ((t - a) / 2) ((b - t) / 2)
  rw [show (t - a) / 2 + (b - t) / 2 = (b - a) / 2 by ring,
    show (t - a) / 2 - (b - t) / 2 = t - (a + b) / 2 by ring] at h1
  rw [threePoint, h1]
  ring

private theorem hasDerivAt_threePoint (κ c a b A B t : ℝ) :
    HasDerivAt (threePoint κ c a b A B) (threePointDeriv κ c a b A B t) t := by
  have h1 := ((hasDerivAt_curvatureSine κ (b - t)).comp t
    ((hasDerivAt_id t).const_sub b)).mul_const A
  have h2 := ((hasDerivAt_curvatureSine κ (t - a)).comp_sub_const t a).mul_const B
  have h3 := (((hasDerivAt_hav κ (t - (a + b) / 2)).comp_sub_const t _).const_sub
    (hav κ ((b - a) / 2))).const_mul (curvatureSine κ ((b - a) / 2))
  refine (((h1.add h2).sub (h3.const_mul (4 * c))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [threePoint_eq, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  · rw [threePointDeriv]
    ring

private theorem hasDerivAt_threePointDeriv (κ c a b A B t : ℝ) :
    HasDerivAt (threePointDeriv κ c a b A B)
      (c * curvatureSine κ (b - a) - κ * threePoint κ c a b A B t) t := by
  have h1 := (((hasDerivAt_curvatureCosine κ (b - t)).comp t
    ((hasDerivAt_id t).const_sub b)).mul_const A).neg
  have h2 := ((hasDerivAt_curvatureCosine κ (t - a)).comp_sub_const t a).mul_const B
  have h3 := (((hasDerivAt_curvatureSine κ (t - (a + b) / 2)).comp_sub_const t _).const_mul
    (curvatureSine κ ((b - a) / 2))).const_mul (2 * c)
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [threePoint_eq]
  have h4 := mul_hav κ ((b - a) / 2)
  have h5 := mul_hav κ (t - (a + b) / 2)
  have h6 := sn_add κ ((b - a) / 2) ((b - a) / 2)
  rw [add_halves] at h6
  rw [h6]
  linear_combination -(4 * c * curvatureSine κ ((b - a) / 2)) * h4 +
    (4 * c * curvatureSine κ ((b - a) / 2)) * h5

theorem continuous_threePoint (κ c a b A B : ℝ) : Continuous (threePoint κ c a b A B) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_threePoint κ c a b A B t).continuousAt

/-- The function `threePoint / sn (b - a)` is a solution of `h'' + κ h = c`. -/
theorem barrierGE_threePoint_div (hs : curvatureSine κ (b - a) ≠ 0) (A B t : ℝ) :
    BarrierGE (fun s => threePoint κ c a b A B s / curvatureSine κ (b - a)) t
      (c - κ * (threePoint κ c a b A B t / curvatureSine κ (b - a))) :=
  barrierGE_of_hasDerivAt
    (Eventually.of_forall fun s => (hasDerivAt_threePoint κ c a b A B s).div_const _)
    ((hasDerivAt_threePointDeriv κ c a b A B t).div_const _) (le_of_eq (by field_simp))

/-- **Comparison with the solution of `h'' + κ h = c`.** Let `f` be continuous on `[a, b]`, where
`0 < b - a < π / √κ`, with `f'' + κ f ≤ c` in `(a, b)` in the sense of second differences. Then `f`
is at least the solution with the same values at `a` and `b`. -/
theorem threePoint_le_of_symmetricLE (h0 : a < b) (hab : √κ * (b - a) < π)
    (hf : ContinuousOn f (Icc a b)) (hfκ : ∀ t ∈ Ioo a b, SymmetricLE f t (c - κ * f t)) :
    ∀ t ∈ Icc a b, threePoint κ c a b (f a) (f b) t ≤ curvatureSine κ (b - a) * f t := by
  have hs := sn_pos (sub_pos.2 h0) hab
  intro t ht
  have := le_of_symmetricLE_of_barrierGE hab hf
    ((continuous_threePoint κ c a b (f a) (f b)).div_const _).continuousOn hfκ
    (fun s _ => barrierGE_threePoint_div hs.ne' (f a) (f b) s)
    (by simp [hs.ne']) (by simp [hs.ne']) t ht
  rwa [div_le_iff₀' hs] at this

/-- **Comparison with the solution of `h'' + κ h = c`.** Let `f` be continuous on `[a, b]`, where
`0 < b - a < π / √κ`, with `f'' + κ f ≤ c` in `(a, b)` in the barrier sense. Then
`sn (b - t) f(a) + sn (t - a) f(b) - 4 c sn ((b - a)/2) sn ((t - a)/2) sn ((b - t)/2)` is at most
`sn (b - a) f(t)` for `t ∈ [a, b]`. -/
theorem threePoint_le_of_barrierLE (h0 : a < b) (hab : √κ * (b - a) < π)
    (hf : ContinuousOn f (Icc a b)) (hfκ : ∀ t ∈ Ioo a b, BarrierLE f t (c - κ * f t)) :
    ∀ t ∈ Icc a b, threePoint κ c a b (f a) (f b) t ≤ curvatureSine κ (b - a) * f t :=
  threePoint_le_of_symmetricLE h0 hab hf fun t ht => (hfκ t ht).symmetricLE

theorem threePoint_neg (κ c a b A B t : ℝ) :
    threePoint κ (-c) a b (-A) (-B) t = -threePoint κ c a b A B t := by
  simp only [threePoint]
  ring

private theorem barrierLE_neg (H : BarrierGE f t (c - κ * f t)) :
    BarrierLE (fun s => -f s) t (-c - κ * -f t) := by
  convert! barrierGE_iff_neg.1 H using 1
  ring

/-- **Comparison with the solution of `h'' + κ h = c`.** Let `f` be continuous on `[a, b]`, where
`0 < b - a < π / √κ`, with `f'' + κ f ≥ c` in `(a, b)` in the barrier sense. Then `f` is at most the
solution with the same values at `a` and `b`. -/
theorem le_threePoint_of_barrierGE (h0 : a < b) (hab : √κ * (b - a) < π)
    (hf : ContinuousOn f (Icc a b)) (hfκ : ∀ t ∈ Ioo a b, BarrierGE f t (c - κ * f t)) :
    ∀ t ∈ Icc a b, curvatureSine κ (b - a) * f t ≤ threePoint κ c a b (f a) (f b) t := by
  intro t ht
  have := threePoint_le_of_barrierLE h0 hab hf.neg (fun s hs => barrierLE_neg (hfκ s hs)) t ht
  simp only [Pi.neg_apply, threePoint_neg] at this
  linarith

/-! ### The converse -/

/-- If the inequality for three points `x < t < y` holds near `t`, then `f'' + κ f ≤ c` at `t` in
the barrier sense. -/
theorem barrierLE_of_threePoint {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ x ∈ Ioo (t - δ) t, ∀ y ∈ Ioo t (t + δ),
      threePoint κ c x y (f x) (f y) t ≤ curvatureSine κ (y - x) * f t) :
    BarrierLE f t (c - κ * f t) := by
  -- Subtract the solution `2 c hav (s - t)` of `h'' + κ h = c`.
  set u : ℝ → ℝ := fun s => f s - 2 * c * hav κ (s - t)
  obtain ⟨δ', hδ', hδ'δ, hκδ⟩ : ∃ δ' > 0, δ' ≤ δ ∧ √κ * δ' < π := by
    refine ⟨min δ (1 / (√κ + 1)), by positivity, min_le_left _ _, ?_⟩
    have h1 : √κ * min δ (1 / (√κ + 1)) ≤ √κ * (1 / (√κ + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg _)
    have h2 : √κ * (1 / (√κ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith [pi_gt_three]
  have hsn {r : ℝ} (h0 : 0 < r) (hr : r < δ') : 0 < curvatureSine κ r :=
    sn_pos h0 ((mul_le_mul_of_nonneg_left hr.le (sqrt_nonneg _)).trans_lt hκδ)
  -- The slopes on the right are at most the slopes on the left.
  have key : ∀ x ∈ Ioo (t - δ') t, ∀ y ∈ Ioo t (t + δ'),
      (u y - f t * curvatureCosine κ (y - t)) / curvatureSine κ (y - t) ≤
        (f t * curvatureCosine κ (t - x) - u x) / curvatureSine κ (t - x) := by
    intro x hx y hy
    have h1 := H x ⟨by linarith [hx.1], hx.2⟩ y ⟨hy.1, by linarith [hy.2]⟩
    have hx0 := hsn (r := t - x) (by linarith [hx.2]) (by linarith [hx.1])
    have hy0 := hsn (r := y - t) (by linarith [hy.1]) (by linarith [hy.2])
    have h2 := sn_add κ (y - t) (t - x)
    rw [sub_add_sub_cancel] at h2
    have h3 := stewart_aux' κ 0 (t - x) (y - t)
    rw [show t - x + (y - t) = y - x by ring, zero_sub, zero_sub, hav_neg, hav_neg] at h3
    simp only [curvatureSine_zero_right, hav_zero_right, zero_mul, mul_zero, add_zero,
      zero_add] at h3
    have h4 : hav κ (x - t) = hav κ (t - x) := hav_sub_comm κ x t
    rw [div_le_div_iff₀ hy0 hx0]
    simp only [u, h4]
    rw [threePoint, h2] at h1
    linear_combination h1 - 2 * c * h3
  obtain ⟨p, hp1, hp2⟩ : ∃ p, (∀ y ∈ Ioo t (t + δ'),
      (u y - f t * curvatureCosine κ (y - t)) / curvatureSine κ (y - t) ≤ p) ∧
      ∀ x ∈ Ioo (t - δ') t,
        p ≤ (f t * curvatureCosine κ (t - x) - u x) / curvatureSine κ (t - x) := by
    set S := (fun y => (u y - f t * curvatureCosine κ (y - t)) / curvatureSine κ (y - t)) ''
      Ioo t (t + δ')
    have hne : S.Nonempty := (nonempty_Ioo.2 (by linarith)).image _
    have hub : ∀ x ∈ Ioo (t - δ') t,
        (f t * curvatureCosine κ (t - x) - u x) / curvatureSine κ (t - x) ∈ upperBounds S := by
      rintro x hx _ ⟨y, hy, rfl⟩
      exact key x hx y hy
    obtain ⟨x₀, hx₀⟩ : (Ioo (t - δ') t).Nonempty := nonempty_Ioo.2 (by linarith)
    exact ⟨sSup S, fun y hy => le_csSup ⟨_, hub x₀ hx₀⟩ (mem_image_of_mem _ hy),
      fun x hx => csSup_le hne (hub x hx)⟩
  -- The solution with this slope is a barrier.
  refine BarrierLE.of_hasDerivAt
    (g := fun s => f t * curvatureCosine κ (s - t) + p * curvatureSine κ (s - t) +
      2 * c * hav κ (s - t))
    (g' := fun s => f t * (-κ * curvatureSine κ (s - t)) + p * curvatureCosine κ (s - t) +
      2 * c * (curvatureSine κ (s - t) / 2)) ?_ (by simp) ?_
    ((((((hasDerivAt_curvatureSine κ (t - t)).comp_sub_const t t).const_mul (-κ)).const_mul
      (f t)).add (((hasDerivAt_curvatureCosine κ (t - t)).comp_sub_const t t).const_mul p)).add
      ((((hasDerivAt_curvatureSine κ (t - t)).comp_sub_const t t).div_const 2).const_mul (2 * c)))
    ?_
  · filter_upwards [Ioo_mem_nhds (show t - δ' < t by linarith) (show t < t + δ' by linarith)]
      with s hs
    rcases lt_trichotomy s t with h1 | rfl | h1
    · have h2 := hp2 s ⟨hs.1, h1⟩
      rw [le_div_iff₀ (hsn (by linarith) (by linarith [hs.1]))] at h2
      have h3 : curvatureCosine κ (s - t) = curvatureCosine κ (t - s) := by
        rw [← neg_sub, curvatureCosine_neg]
      have h4 : curvatureSine κ (s - t) = -curvatureSine κ (t - s) := by
        rw [← neg_sub, curvatureSine_neg]
      simp only [u] at h2
      rw [h3, h4]
      linarith
    · simp
    · have h2 := hp1 s ⟨h1, hs.2⟩
      rw [div_le_iff₀ (hsn (by linarith) (by linarith [hs.2]))] at h2
      simp only [u] at h2
      linarith
  · exact Eventually.of_forall fun s =>
      ((((hasDerivAt_curvatureCosine κ (s - t)).comp_sub_const s t).const_mul (f t)).add
        (((hasDerivAt_curvatureSine κ (s - t)).comp_sub_const s t).const_mul p)).add
        (((hasDerivAt_hav κ (s - t)).comp_sub_const s t).const_mul (2 * c))
  · simp only [sub_self, curvatureCosine_zero_right, curvatureSine_zero_right]
    linarith

theorem barrierGE_of_threePoint {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ x ∈ Ioo (t - δ) t, ∀ y ∈ Ioo t (t + δ),
      curvatureSine κ (y - x) * f t ≤ threePoint κ c x y (f x) (f y) t) :
    BarrierGE f t (c - κ * f t) := by
  have := barrierLE_of_threePoint (f := fun s => -f s) (c := -c) (κ := κ) hδ fun x hx y hy => by
    rw [threePoint_neg]
    linarith [H x hx y hy]
  rw [barrierGE_iff_neg]
  convert! this using 1
  ring

/-- **The differential inequality and the inequality for three points.** For a continuous function
on an open interval, `f'' + κ f ≤ c` in the barrier sense at every point if and only if
`sn (y - x) f(t) ≥ sn (y - t) f(x) + sn (t - x) f(y) - 4 c sn ((y - x)/2) sn ((t - x)/2)
sn ((y - t)/2)` for all `x < t < y` with `y - x < π / √κ`. For `κ = 0` and `c = 0` this is
concavity. -/
theorem forall_barrierLE_iff_threePoint (hf : ContinuousOn f (Ioo a b)) :
    (∀ t ∈ Ioo a b, BarrierLE f t (c - κ * f t)) ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, √κ * (y - x) < π → ∀ t ∈ Ioo x y,
        threePoint κ c x y (f x) (f y) t ≤ curvatureSine κ (y - x) * f t := by
  constructor
  · intro H x hx y hy hxy t ht
    have hsub : Icc x y ⊆ Ioo a b := (ordConnected_Ioo).out hx hy
    exact threePoint_le_of_barrierLE (ht.1.trans ht.2) hxy (hf.mono hsub)
      (fun s hs => H s (hsub (Ioo_subset_Icc_self hs))) t (Ioo_subset_Icc_self ht)
  · intro H t ht
    set δ := min (min (t - a) (b - t)) (1 / (√κ + 1))
    have hδ : 0 < δ := lt_min (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by positivity)
    have h1 : δ ≤ t - a := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ b - t := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : √κ * δ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg _)).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    refine barrierLE_of_threePoint hδ fun x hx y hy => ?_
    refine H x ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩ y
      ⟨by linarith [hy.1, ht.1], by linarith [hy.2]⟩ ?_ t ⟨hx.2, hy.1⟩
    have h4 : √κ * (y - x) ≤ √κ * (2 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1, hy.2]) (sqrt_nonneg _)
    linarith [pi_gt_three]

theorem forall_barrierGE_iff_threePoint (hf : ContinuousOn f (Ioo a b)) :
    (∀ t ∈ Ioo a b, BarrierGE f t (c - κ * f t)) ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, √κ * (y - x) < π → ∀ t ∈ Ioo x y,
        curvatureSine κ (y - x) * f t ≤ threePoint κ c x y (f x) (f y) t := by
  have h1 := forall_barrierLE_iff_threePoint (f := fun s => -f s) (κ := κ) (c := -c) hf.neg
  have h2 : ∀ t, BarrierGE f t (c - κ * f t) ↔ BarrierLE (fun s => -f s) t (-c - κ * -f t) := by
    intro t
    rw [barrierGE_iff_neg, show -(c - κ * f t) = -c - κ * -f t by ring]
  simp only [h2, h1, threePoint_neg]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => forall_congr' fun _ =>
    forall₂_congr fun t _ => ?_
  constructor <;> intro h <;> linarith

/-- Under `f'' + κ f ≤ c` for a continuous function the weak form for second differences implies the
form with barriers. -/
theorem forall_barrierLE_iff_symmetricLE (hf : ContinuousOn f (Ioo a b)) :
    (∀ t ∈ Ioo a b, BarrierLE f t (c - κ * f t)) ↔
      ∀ t ∈ Ioo a b, SymmetricLE f t (c - κ * f t) := by
  refine ⟨fun H t ht => (H t ht).symmetricLE, fun H => ?_⟩
  refine (forall_barrierLE_iff_threePoint hf).2 fun x hx y hy hxy t ht => ?_
  have hsub : Icc x y ⊆ Ioo a b := (ordConnected_Ioo).out hx hy
  exact threePoint_le_of_symmetricLE (ht.1.trans ht.2) hxy (hf.mono hsub)
    (fun s hs => H s (hsub (Ioo_subset_Icc_self hs))) t (Ioo_subset_Icc_self ht)

/-! ### Initial values -/

/-- **Comparison for given initial values.** Let `f` be continuous on `[a, b]`, where
`b - a ≤ π / √κ`, with right derivative `p` at `a`, and let `f'' + κ f ≤ c` in `(a, b)` in the
barrier sense. Then `f` is at most the solution of `h'' + κ h = c` with `h(a) = f(a)` and
`h'(a) = p`, which is `cs (t - a) f(a) + sn (t - a) p + 2 c hav (t - a)`. -/
theorem le_model_of_barrierLE {p : ℝ} (hab : √κ * (b - a) ≤ π) (hf : ContinuousOn f (Icc a b))
    (hp : HasDerivWithinAt f p (Ici a) a) (hfκ : ∀ t ∈ Ioo a b, BarrierLE f t (c - κ * f t)) :
    ∀ t ∈ Icc a b, f t ≤
      curvatureCosine κ (t - a) * f a + curvatureSine κ (t - a) * p + 2 * c * hav κ (t - a) := by
  -- First let `t - a < π / √κ`.
  have key : ∀ t ∈ Icc a b, √κ * (t - a) < π → f t ≤
      curvatureCosine κ (t - a) * f a + curvatureSine κ (t - a) * p + 2 * c * hav κ (t - a) := by
    intro t ht hta
    rcases ht.1.eq_or_lt with rfl | hat
    · simp
    have h1 := threePoint_le_of_barrierLE hat hta (hf.mono (Icc_subset_Icc_right ht.2))
      fun s hs => hfκ s ⟨hs.1, hs.2.trans_le ht.2⟩
    -- The difference of the two sides vanishes at `a`, so its derivative there is nonnegative.
    have h2 : HasDerivWithinAt (fun s => curvatureSine κ (t - a) * f s -
        threePoint κ c a t (f a) (f t) s) (curvatureSine κ (t - a) * p -
          threePointDeriv κ c a t (f a) (f t) a) (Ici a) a :=
      (hp.const_mul _).sub (hasDerivAt_threePoint κ c a t (f a) (f t) a).hasDerivWithinAt
    have h3 : 0 ≤ curvatureSine κ (t - a) * p - threePointDeriv κ c a t (f a) (f t) a := by
      have h4 :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (h2.mono Ioi_subset_Ici_self)
      refine ge_of_tendsto h4 ?_
      filter_upwards [Ioo_mem_nhdsGT hat] with s hs
      rw [slope_def_field]
      refine div_nonneg ?_ (by linarith [hs.1])
      rw [threePoint_left, sub_self, sub_zero]
      exact sub_nonneg.2 (h1 s ⟨hs.1.le, hs.2.le⟩)
    rw [threePointDeriv, sub_self, curvatureCosine_zero_right,
      show a - (a + t) / 2 = -((t - a) / 2) by ring, curvatureSine_neg] at h3
    rw [hav]
    linarith
  intro t ht
  rcases (((mul_le_mul_of_nonneg_left (by linarith [ht.2]) (sqrt_nonneg κ)).trans hab :
    √κ * (t - a) ≤ π)).lt_or_eq with h | h
  · exact key t ht h
  · -- At the end point the inequality follows by continuity.
    have hat : a < t := by
      rcases ht.1.eq_or_lt with rfl | h1
      · simp at h
        exact absurd h.symm pi_ne_zero
      · exact h1
    have hκ : 0 < √κ := by
      rcases (sqrt_nonneg κ).eq_or_lt with h1 | h1
      · rw [← h1, zero_mul] at h
        exact absurd h.symm pi_ne_zero
      · exact h1
    have hcl : t ∈ closure (Ioo a t) := by
      rw [closure_Ioo hat.ne]
      exact right_mem_Icc.2 hat.le
    have hsub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hc1 : Continuous fun s => curvatureCosine κ (s - a) * f a + curvatureSine κ (s - a) * p +
        2 * c * hav κ (s - a) :=
      ((((contDiff_curvatureCosine κ).continuous.comp (continuous_sub_right a)).mul_const _).add
        (((contDiff_curvatureSine κ).continuous.comp (continuous_sub_right a)).mul_const _)).add
        (((continuous_hav κ).comp (continuous_sub_right a)).const_mul _)
    refine ContinuousWithinAt.closure_le hcl ((hf t ht).mono hsub) hc1.continuousWithinAt
      fun s hs => key s (hsub hs) ?_
    rw [← h]
    exact mul_lt_mul_of_pos_left (by linarith [hs.2]) hκ

/-- **Comparison for given initial values**: under `f'' + κ f ≥ c` the function `f` is at least the
solution of `h'' + κ h = c` with the same initial values. -/
theorem model_le_of_barrierGE {p : ℝ} (hab : √κ * (b - a) ≤ π) (hf : ContinuousOn f (Icc a b))
    (hp : HasDerivWithinAt f p (Ici a) a) (hfκ : ∀ t ∈ Ioo a b, BarrierGE f t (c - κ * f t)) :
    ∀ t ∈ Icc a b, curvatureCosine κ (t - a) * f a + curvatureSine κ (t - a) * p +
      2 * c * hav κ (t - a) ≤ f t := by
  intro t ht
  have := le_model_of_barrierLE hab hf.neg hp.neg (fun s hs => barrierLE_neg (hfκ s hs)) t ht
  simp only [Pi.neg_apply] at this
  linarith

end TopComb.CurvatureComparison
