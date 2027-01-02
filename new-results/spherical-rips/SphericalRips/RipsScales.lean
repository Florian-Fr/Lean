import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The critical scales of the spherical Rips programme

Exact values of the scales of the manuscript (`SphericalRips.tex`) on strict Vietoris–Rips
complexes of round spheres:

* `zeta n = arccos (-1/(n+1))`, the regular-simplex scale `ζ_n` of `S^n`;
* `rStar n = arccos (-1/(n-2+√5))`, the end `r*_n` of the first post-simplex plateau;
* for odd `p`, `aP p = cos(π/p)/(1+cos(π/p))` and `rP p = arccos (-aP p)`, the diameter of the
  regular `p`-gonal pyramid on `S²`.

We prove `ζ_n < r*_n < ζ_{n-1}` (Section `subsec:lifts`), `r_3 = ζ_2`, `r_5 = r*_2`, strict
monotonicity of `r_p` in `p`, and `r_p < 2π/3`.
-/

noncomputable section

open Real

namespace SphericalRips

/-- The regular-simplex scale `ζ_n = arccos(-1/(n+1))` of `S^n` (same formula as
`TopComb.Rips.simplexAngle`). -/
def zeta (n : ℕ) : ℝ := arccos (-1 / ((n : ℝ) + 1))

/-- The pair-bound parameter `α*_n = 1/(n-2+√5) = -cos r*_n`. -/
def alphaStar (n : ℕ) : ℝ := 1 / ((n : ℝ) - 2 + √5)

/-- The end of the first post-simplex plateau, `r*_n = arccos(-1/(n-2+√5))`. -/
def rStar (n : ℕ) : ℝ := arccos (-1 / ((n : ℝ) - 2 + √5))

/-- The pyramid parameter `a_p = cos(π/p)/(1+cos(π/p))`. -/
def aP (p : ℕ) : ℝ := cos (π / p) / (1 + cos (π / p))

/-- The diameter `r_p = arccos(-a_p)` of the regular `p`-gonal pyramid on `S²`. -/
def rP (p : ℕ) : ℝ := arccos (-aP p)

theorem sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem two_lt_sqrt5 : 2 < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_lt_three : √5 < 3 := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem rStar_eq (n : ℕ) : rStar n = arccos (-alphaStar n) := by
  rw [rStar, alphaStar, neg_div]

theorem alphaStar_pos {n : ℕ} (hn : 1 ≤ n) : 0 < alphaStar n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold alphaStar; have := two_lt_sqrt5; apply div_pos one_pos; linarith

theorem alphaStar_le_one {n : ℕ} (hn : 1 ≤ n) : alphaStar n ≤ 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold alphaStar; have := two_lt_sqrt5
  rw [div_le_one (by linarith)]; linarith

theorem cos_rStar {n : ℕ} (hn : 1 ≤ n) : cos (rStar n) = -alphaStar n := by
  rw [rStar_eq]
  have h1 := alphaStar_pos hn; have h2 := alphaStar_le_one hn
  exact cos_arccos (by linarith) (by linarith)

/-- `ζ_n < r*_n` for `n ≥ 1` (Section `subsec:lifts`). -/
theorem zeta_lt_rStar {n : ℕ} (hn : 1 ≤ n) : zeta n < rStar n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_lt_sqrt5; have h3 := sqrt5_lt_three
  unfold zeta rStar
  apply arccos_lt_arccos
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

/-- `r*_n < ζ_{n-1} = arccos(-1/n)` for `n ≥ 1` (Section `subsec:lifts`). -/
theorem rStar_lt_arccos {n : ℕ} (hn : 1 ≤ n) : rStar n < arccos (-1 / (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_lt_sqrt5
  unfold rStar
  apply arccos_lt_arccos
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

theorem rStar_lt_zeta_pred {n : ℕ} (hn : 1 ≤ n) : rStar n < zeta (n - 1) := by
  have h := rStar_lt_arccos hn
  unfold zeta
  rwa [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

/-- The first plateau interval `(ζ_n, r*_n]` is a nonempty subinterval of `(ζ_n, ζ_{n-1})`. -/
theorem zeta_lt_rStar_lt_zeta_pred {n : ℕ} (hn : 2 ≤ n) :
    zeta n < rStar n ∧ rStar n < zeta (n - 1) :=
  ⟨zeta_lt_rStar (by omega), rStar_lt_zeta_pred (by omega)⟩

theorem rStar_lt_pi {n : ℕ} (hn : 1 ≤ n) : rStar n < π := by
  rw [rStar_eq, arccos_lt_pi]; have := alphaStar_le_one hn
  have h1 := alphaStar_pos hn
  unfold alphaStar at *
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_lt_sqrt5
  have : 1 / ((n : ℝ) - 2 + √5) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

theorem rStar_pos (n : ℕ) : 0 < rStar n := by
  unfold rStar; rw [arccos_pos]
  have h2 := two_lt_sqrt5
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; norm_num
    have : 0 < -2 + √5 := by linarith
    have : -1 / (-2 + √5) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast h
    have : 0 < 1 / ((n : ℝ) - 2 + √5) := div_pos one_pos (by linarith)
    rw [neg_div]; linarith

/-! ## The odd pyramid scales on `S²` -/

theorem cos_pi_div_pos {p : ℕ} (hp : 2 < p) : 0 < cos (π / p) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  apply cos_pos_of_mem_Ioo; constructor
  · have : 0 < π / p := div_pos pi_pos (by linarith)
    linarith [pi_pos]
  · rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [pi_pos]

theorem cos_pi_div_lt_one {p : ℕ} (hp : 2 < p) : cos (π / p) < 1 := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have h0 : 0 < π / p := div_pos pi_pos (by linarith)
  have h1 : π / p < π := by rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  calc cos (π / p) < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    _ = 1 := cos_zero

theorem aP_pos {p : ℕ} (hp : 2 < p) : 0 < aP p := by
  have := cos_pi_div_pos hp; unfold aP; positivity

theorem aP_lt_half {p : ℕ} (hp : 2 < p) : aP p < 1 / 2 := by
  have h0 := cos_pi_div_pos hp; have h1 := cos_pi_div_lt_one hp
  unfold aP; rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith

/-- The lift relation `1/a_p = 1 + 1/cos(π/p)`. -/
theorem inv_aP {p : ℕ} (hp : 2 < p) : 1 / aP p = 1 + 1 / cos (π / p) := by
  have h0 := cos_pi_div_pos hp
  unfold aP; field_simp; ring

theorem cos_rP {p : ℕ} (hp : 2 < p) : cos (rP p) = -aP p := by
  have h0 := aP_pos hp; have h1 := aP_lt_half hp
  exact cos_arccos (by linarith) (by linarith)

theorem aP_three : aP 3 = 1 / 3 := by
  unfold aP; norm_num [cos_pi_div_three]

theorem aP_five : aP 5 = 1 / √5 := by
  unfold aP; push_cast; rw [cos_pi_div_five]
  have h := sqrt5_sq; have h2 := two_lt_sqrt5
  rw [div_eq_div_iff (by positivity) (by positivity)]
  nlinarith

/-- `r_3 = ζ_2`: the tetrahedral scale. -/
theorem rP_three : rP 3 = zeta 2 := by
  unfold rP zeta; rw [aP_three]; norm_num

/-- `r_5 = r*_2`: on `S²` the first plateau ends at the pentagonal pyramid diameter. -/
theorem rP_five : rP 5 = rStar 2 := by
  unfold rP rStar; rw [aP_five]; norm_num [neg_div]

/-- Strict monotonicity of `a_p` in `p ≥ 3`. -/
theorem aP_lt_aP {p q : ℕ} (hp : 2 < p) (hpq : p < q) : aP p < aP q := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  have hq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hc : cos (π / p) < cos (π / q) := by
    apply cos_lt_cos_of_nonneg_of_le_pi (div_pos pi_pos (by linarith)).le
    · rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]
    · exact div_lt_div_of_pos_left pi_pos (by linarith) hq'
  have h0 := cos_pi_div_pos hp
  unfold aP; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Strict monotonicity of the pyramid scales: `r_3 < r_5 < r_7 < r_9 < …`. -/
theorem rP_lt_rP {p q : ℕ} (hp : 2 < p) (hpq : p < q) : rP p < rP q := by
  have h1 := aP_lt_aP hp hpq
  have h2 := aP_lt_half (lt_trans hp hpq)
  have h3 := aP_pos hp
  exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)

/-- All pyramid scales lie below `2π/3 = ζ_1`. -/
theorem rP_lt_two_pi_div_three {p : ℕ} (hp : 2 < p) : rP p < 2 * π / 3 := by
  have h2 := aP_lt_half hp; have h3 := aP_pos hp
  have : arccos (-(1 / 2)) = 2 * π / 3 := by
    rw [arccos_neg, one_div, ← one_div, show (1 : ℝ) / 2 = cos (π / 3) by rw [cos_pi_div_three],
      arccos_cos (by positivity) (by linarith [pi_pos])]; ring
  rw [← this]; exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)

theorem r3_lt_r5_lt_r7_lt_r9 : rP 3 < rP 5 ∧ rP 5 < rP 7 ∧ rP 7 < rP 9 :=
  ⟨rP_lt_rP (by norm_num) (by norm_num), rP_lt_rP (by norm_num) (by norm_num),
    rP_lt_rP (by norm_num) (by norm_num)⟩

/-! ## The nonagon cubic (`eq:cubic`; Lemma `lem:stack`, Proposition `prop:seven`) -/

/-- `a_9` is a root of `3a³ + 9a² - 3a - 1` (substitute `a = c/(1+c)`, `c = cos(π/9)`, and use
the triple-angle identity `4c³ - 3c = cos(π/3) = 1/2`). -/
theorem aP_nine_cubic : 3 * aP 9 ^ 3 + 9 * aP 9 ^ 2 - 3 * aP 9 - 1 = 0 := by
  have h3 : 4 * cos (π / 9) ^ 3 - 3 * cos (π / 9) = 1 / 2 := by
    rw [← cos_three_mul, show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three]
  have hc : 0 < cos (π / 9) := by
    have := cos_pi_div_pos (p := 9) (by norm_num); simpa using this
  have hc1 : 1 + cos (π / 9) ≠ 0 := (by linarith : (0 : ℝ) < 1 + cos (π / 9)).ne'
  unfold aP; push_cast
  field_simp
  linear_combination (2 : ℝ) * h3

/-- The cubic `3a³ + 9a² - 3a - 1` has exactly one root in `(1/3, 1/2)`, namely `a_9`: a
seven-site stationary support on `S²` in the band (Proposition `prop:seven`) has diameter
exactly `r_9`, once its tight pairs are known to satisfy `eq:cubic`. -/
theorem eq_aP_nine_of_cubic {a : ℝ} (h1 : 1 / 3 < a) (h2 : a < 1 / 2)
    (h : 3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1 = 0) : a = aP 9 := by
  have hb1 : 1 / 3 < aP 9 := by
    rw [← aP_three]; exact aP_lt_aP (by norm_num) (by norm_num)
  have hb2 := aP_lt_half (by norm_num : 2 < 9)
  have hb := aP_nine_cubic
  set b := aP 9
  have hfac : (a - b) * (3 * (a ^ 2 + a * b + b ^ 2) + 9 * (a + b) - 3) = 0 := by
    linear_combination h - hb
  have hpos : 0 < 3 * (a ^ 2 + a * b + b ^ 2) + 9 * (a + b) - 3 := by nlinarith
  rcases mul_eq_zero.mp hfac with e | e
  · linarith
  · linarith

theorem twelve_div_lt_aP_nine : 12 / 25 < aP 9 ∧ aP 9 < 49 / 100 := by
  have hb1 : 1 / 3 < aP 9 := by
    rw [← aP_three]; exact aP_lt_aP (by norm_num) (by norm_num)
  have hb2 := aP_lt_half (by norm_num : 2 < 9)
  have hb := aP_nine_cubic
  constructor <;> nlinarith [sq_nonneg (aP 9 - 12 / 25), sq_nonneg (aP 9 - 49 / 100)]

end SphericalRips
