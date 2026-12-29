module

public import TopComb.ConvexVolume.GaussianSlabBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TopComb.ConvexVolume.BallAsymptotics

/-!
# Volumes of intersections of slabs

Let `u 1, …, u N` be vectors of a Euclidean space of dimension `n` and `K` the intersection of the
slabs `{x | |⟪u i, x⟫| ≤ 1}`. For `p > 0` let `R = ((1/n) ∑ ‖u i‖ ^ p) ^ (1 / p)`. Then
`vol K ≥ (2 / R) ^ n` for `p ≤ 2` and `vol K ≥ (2 / (√(p/2) R)) ^ n` for `p ≥ 2`. If all vectors
have length at most one, it follows that `vol B / vol K ≤ ((12 / n) log (N / n + 1)) ^ (n / 2)` for
the unit ball `B`.

For `p ≥ 2` the indicator functions of the slabs are compared with `exp (-λ |⟪u i, x⟫| ^ p)`, where
`λ = Γ(1 + 1/p) ^ p`, see `TopComb.le_volume_slabs`. For `p ≤ 2` they are compared with Gaussian
functions `c i exp (-π (c i) ^ 2 ⟪u i, x⟫ ^ 2 / 4)`. Here `c i = min 1 (s / ‖u i‖)`, where `s` is
chosen such that `∑ min ‖u i‖ s ^ 2 = n s ^ 2`, and the bound follows from the inequality between
weighted means. The cube shows that the constant `2` is best possible for `p ≤ 2`.

## Main results

* `TopComb.le_volume_slabs_of_le_two`, `TopComb.le_volume_slabs_of_two_le`: the bounds for the
  two ranges of `p`.
* `TopComb.volume_closedBall_div_volume_slabs_le`: the bound for vectors of length at most one.

## References

* J. D. Vaaler, *A geometric inequality with applications to linear forms*, Pacific J. Math. 83
  (1979), 543–553 (the case `p = 2`).
* K. Ball, A. Pajor, *Convex bodies with few faces*, Proc. Amer. Math. Soc. 110 (1990), 225–231.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, p. 320.
-/

public section

open MeasureTheory Set Module Real
open scoped ENNReal RealInnerProductSpace

namespace TopComb

/-! ### An estimate for the Gamma function -/

private theorem three_div_two_le : (3 : ℝ) / 2 ≤ π * exp 1 / 4 := by
  nlinarith [pi_gt_three, exp_one_gt_d9]

private theorem Gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  ring

private theorem Gamma_add_half_le_aux {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    Gamma (x + 1 / 2) ≤ √π / 2 * (3 / 2) ^ (x - 1) := by
  have h52 : Gamma (5 / 2) = 3 / 2 * (√π / 2) := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_three_halves]
  have hs : 0 < √π / 2 := by positivity
  rcases h1.eq_or_lt with rfl | h1
  · rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Gamma_three_halves]
    simp
  rcases h2.eq_or_lt with rfl | h2
  · rw [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num, h52, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    linarith
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 3 / 2) (t := 5 / 2) (a := 2 - x)
    (b := x - 1) (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
  rw [h52, Gamma_three_halves, mul_rpow (by norm_num) hs.le, mul_left_comm, ← rpow_add hs,
    show 2 - x + (x - 1) = 1 by ring, rpow_one,
    show (2 - x) * (3 / 2) + (x - 1) * (5 / 2) = x + 1 / 2 by ring] at h
  linarith

private theorem Gamma_add_half_le_step {k : ℕ} : ∀ {x : ℝ}, 1 ≤ x → x ≤ k + 2 →
    exp 1 * √π / 2 * (x * Gamma (x + 1 / 2)) ≤ (π * exp 1 / 4 * x) ^ x := by
  have hc := three_div_two_le
  have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
  induction k with
  | zero =>
    intro x h1 h2
    have hx0 : 0 < x := by linarith
    calc exp 1 * √π / 2 * (x * Gamma (x + 1 / 2))
        ≤ exp 1 * √π / 2 * (x * (√π / 2 * (3 / 2) ^ (x - 1))) := by
          gcongr
          exact Gamma_add_half_le_aux h1 (by simpa using h2)
      _ = π * exp 1 / 4 * x * (3 / 2) ^ (x - 1) := by
          linear_combination (exp 1 / 4 * x * (3 / 2) ^ (x - 1)) * hpi
      _ ≤ π * exp 1 / 4 * x * (π * exp 1 / 4 * x) ^ (x - 1) := by
          gcongr
          nlinarith
      _ = (π * exp 1 / 4 * x) ^ x := by
          rw [mul_comm, ← rpow_add_one (by positivity), sub_add_cancel]
  | succ k ih =>
    intro x h1 h2
    push_cast at h2
    by_cases h3 : x ≤ k + 2
    · exact ih h1 h3
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by ring⟩
    have hy : 1 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have h4 := ih hy (by linarith)
    set c := π * exp 1 / 4 with hcdef
    have hc0 : 0 < c := by linarith
    have h5 : 2 ≤ ((y + 1) / y) ^ y := by
      have h6 := one_add_mul_self_le_rpow_one_add (s := 1 / y)
        (by have := one_div_pos.2 hy0; linarith) hy
      rw [mul_one_div_cancel hy0.ne'] at h6
      rw [show (y + 1) / y = 1 + 1 / y by field_simp]
      linarith
    have h7 : (c * (y + 1)) ^ (y + 1) = (c * y) ^ y * ((y + 1) / y) ^ y * (c * (y + 1)) := by
      rw [rpow_add_one (by positivity), ← mul_rpow (by positivity) (by positivity)]
      congr 2
      field_simp
    have h8 : exp 1 * √π / 2 * ((y + 1) * Gamma (y + 1 + 1 / 2)) =
        exp 1 * √π / 2 * (y * Gamma (y + 1 / 2)) * ((y + 1 / 2) / y * (y + 1)) := by
      rw [show y + 1 + 1 / 2 = y + 1 / 2 + 1 by ring, Gamma_add_one (by positivity)]
      field_simp
    have h9 : (y + 1 / 2) / y ≤ 2 * c := by
      rw [div_le_iff₀ hy0]
      nlinarith
    rw [h7, h8]
    calc exp 1 * √π / 2 * (y * Gamma (y + 1 / 2)) * ((y + 1 / 2) / y * (y + 1))
        ≤ (c * y) ^ y * (2 * c * (y + 1)) := by gcongr
      _ = (c * y) ^ y * 2 * (c * (y + 1)) := by ring
      _ ≤ (c * y) ^ y * ((y + 1) / y) ^ y * (c * (y + 1)) := by gcongr

private theorem Gamma_one_div_add_one_rpow_le {p : ℝ} (hp : 2 ≤ p) :
    Gamma (1 / p + 1) ^ p ≤ π / 4 := by
  have hp0 : 0 < p := by linarith
  have h2 : (√π / 2) ^ (2 : ℝ) = π / 4 := by
    rw [rpow_two, div_pow, sq_sqrt pi_pos.le]
    norm_num
  rcases hp.eq_or_lt with rfl | hp2
  · rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, Gamma_three_halves, h2]
  have h1 : 2 / p < 1 := (div_lt_one hp0).2 hp2
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := 3 / 2) (a := 1 - 2 / p)
    (b := 2 / p) one_pos (by norm_num) (by linarith) (by positivity) (by ring)
  rw [Gamma_one, one_rpow, one_mul, Gamma_three_halves,
    show (1 - 2 / p) * 1 + 2 / p * (3 / 2) = 1 / p + 1 by ring] at h
  calc Gamma (1 / p + 1) ^ p ≤ ((√π / 2) ^ (2 / p)) ^ p :=
        rpow_le_rpow (Gamma_pos_of_pos (by positivity)).le h hp0.le
    _ = π / 4 := by rw [← rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', h2]

/-- The estimate for the constants that belong to the exponent `p ≥ 2`. -/
private theorem eight_div_rpow_mul_le {p : ℝ} (hp : 2 ≤ p) :
    (8 / p) ^ (p / 2) * (p * Gamma (1 / p + 1) ^ p * gaussianMoment p) ≤ exp (p / 2 - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, p = 2 * x := ⟨p / 2, by ring⟩
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨k, hk⟩ := exists_nat_ge x
  have h1 := Gamma_add_half_le_step hx (hk.trans (by linarith : (k : ℝ) ≤ k + 2))
  have h2 := Gamma_one_div_add_one_rpow_le hp
  have hm : gaussianMoment (2 * x) = (π ^ x * √π)⁻¹ * Gamma (x + 1 / 2) := by
    rw [gaussianMoment, show (2 * x + 1) / 2 = x + 1 / 2 by ring,
      show -(2 * x + 1) / 2 = -(x + 1 / 2) by ring, rpow_neg pi_pos.le, rpow_add pi_pos,
      sqrt_eq_rpow]
  have hG : 0 < Gamma (x + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hs : 0 < √π := sqrt_pos.2 pi_pos
  have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
  have h3 : (π * exp 1 / 4 * x) ^ x = π ^ x * exp x * ((4 / x) ^ x)⁻¹ := by
    rw [← exp_one_rpow x, ← mul_rpow (by positivity) (by positivity),
      ← inv_rpow (by positivity), ← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have h4 : 0 < (4 / x) ^ x := by positivity
  have h5 : 0 < π ^ x := by positivity
  rw [h3, ← div_eq_mul_inv, le_div_iff₀ h4] at h1
  rw [show 8 / (2 * x) = 4 / x by field_simp; norm_num, show 2 * x / 2 = x by ring, hm, exp_sub,
    le_div_iff₀ (exp_pos 1)]
  calc (4 / x) ^ x * (2 * x * Gamma (1 / (2 * x) + 1) ^ (2 * x) *
        ((π ^ x * √π)⁻¹ * Gamma (x + 1 / 2))) * exp 1
      ≤ (4 / x) ^ x * (2 * x * (π / 4) * ((π ^ x * √π)⁻¹ * Gamma (x + 1 / 2))) * exp 1 := by
        gcongr
    _ = exp 1 * √π / 2 * (x * Gamma (x + 1 / 2)) * (4 / x) ^ x * (π ^ x)⁻¹ := by
        rw [mul_inv]
        nth_rw 1 [← hpi]
        field_simp
        norm_num
    _ ≤ π ^ x * exp x * (π ^ x)⁻¹ := by gcongr
    _ = exp x := by field_simp

/-! ### The volume of an intersection of slabs -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- **Slabs and power means of order `p ≥ 2`.** Let `u i` be vectors of a Euclidean space of
dimension `n` with `∑ ‖u i‖ ^ p ≤ n R ^ p`, where `p ≥ 2` and `R > 0`. Then the intersection of the
slabs `{x | |⟪u i, x⟫| ≤ 1}` has volume at least `(2 / (√(p/2) R)) ^ n`. -/
theorem le_volume_slabs_of_two_le {p : ℝ} (hp : 2 ≤ p) (u : ι → E) {R : ℝ} (hR : 0 < R)
    (h : ∑ i, ‖u i‖ ^ p ≤ finrank ℝ E * R ^ p) :
    ENNReal.ofReal ((2 / (√(p / 2) * R)) ^ finrank ℝ E) ≤
      volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} := by
  have hp0 : 0 < p := by linarith
  have hG : 0 < Gamma (1 / p + 1) := Gamma_pos_of_pos (by positivity)
  set l := Gamma (1 / p + 1) ^ p with hl
  have hl0 : 0 < l := rpow_pos_of_pos hG p
  have hm := gaussianMoment_pos hp0
  set m := gaussianMoment p with hmdef
  set b := p * l * m with hb
  have hb0 : 0 < b := by positivity
  set s := b ^ (-1 / p) / R with hs
  have hs0 : 0 < s := by positivity
  have hsp : s ^ p = 1 / (b * R ^ p) := by
    rw [hs, div_rpow (by positivity) hR.le, ← rpow_mul hb0.le, div_mul_cancel₀ _ hp0.ne',
      rpow_neg_one]
    field_simp
  have hle := le_volume_slabs (E := E) (p := p) (by linarith) (c := fun _ : ι ↦ 1)
    (l := fun _ ↦ l) (fun _ ↦ one_pos) (fun _ ↦ le_rfl) (fun _ ↦ hl0) (fun _ ↦ le_of_eq (by
      rw [one_mul, hl, ← rpow_mul hG.le, mul_div_cancel₀ _ hp0.ne', rpow_neg_one,
        inv_mul_cancel₀ hG.ne'])) u hs0
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle
  rw [Finset.prod_const_one, one_mul, ← Finset.mul_sum, ← hmdef]
  have h1 : s ^ p * m * (l * ∑ i, ‖u i‖ ^ p) ≤ finrank ℝ E * (1 / p) := by
    calc s ^ p * m * (l * ∑ i, ‖u i‖ ^ p) ≤ s ^ p * m * (l * (finrank ℝ E * R ^ p)) := by gcongr
      _ = finrank ℝ E * (1 / p) := by
        rw [hsp, hb]
        field_simp
  have h2 : 2 / (√(p / 2) * R) ≤ s * exp (1 / 2 - 1 / p) := by
    rw [← rpow_le_rpow_iff (z := p) (by positivity) (by positivity) hp0,
      mul_rpow hs0.le (exp_pos _).le, hsp, ← exp_mul,
      show (1 / 2 - 1 / p) * p = p / 2 - 1 by field_simp,
      show 2 / (√(p / 2) * R) = √(8 / p) / R by
        rw [← div_div]
        congr 1
        rw [div_eq_iff (by positivity), ← sqrt_mul (by positivity),
          show 8 / p * (p / 2) = 2 ^ 2 by field_simp; norm_num, sqrt_sq two_pos.le],
      div_rpow (by positivity) hR.le, sqrt_eq_rpow, ← rpow_mul (by positivity),
      show 1 / 2 * p = p / 2 by ring, div_le_iff₀ (by positivity)]
    have h3 := eight_div_rpow_mul_le hp
    rw [← hl, ← hmdef, ← hb, ← le_div_iff₀ hb0] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  calc (2 / (√(p / 2) * R)) ^ finrank ℝ E ≤ (s * exp (1 / 2 - 1 / p)) ^ finrank ℝ E := by gcongr
    _ = s ^ finrank ℝ E * exp (finrank ℝ E / 2 - finrank ℝ E * (1 / p)) := by
      rw [mul_pow, ← exp_nat_mul]
      congr 2
      ring
    _ ≤ _ := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_sum_min_sq_eq {u : ι → E} (h : Submodule.span ℝ (range u) = ⊤)
    (hn : 0 < finrank ℝ E) :
    ∃ s : ℝ, 0 < s ∧ ∑ i, min ‖u i‖ s ^ 2 = finrank ℝ E * s ^ 2 := by
  classical
  set T := Finset.univ.filter fun i ↦ u i ≠ 0 with hT
  have hTc : finrank ℝ E ≤ T.card := by
    have h1 : Submodule.span ℝ ((T.image u : Finset E) : Set E) = ⊤ := by
      rw [eq_top_iff, ← h, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases eq_or_ne (u i) 0 with h0 | h0
      · rw [h0]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simpa using ⟨i, by simp [hT, h0], rfl⟩)
    have h2 := finrank_span_finset_le_card (R := ℝ) (T.image u)
    rw [Set.finrank, h1, finrank_top] at h2
    exact h2.trans Finset.card_image_le
  obtain ⟨j, hj, hjm⟩ := T.exists_min_image (fun i ↦ ‖u i‖) (Finset.card_pos.1 (hn.trans_le hTc))
  set a := ‖u j‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 (by simpa [hT] using hj)
  set f : ℝ → ℝ := fun s ↦ ∑ i, min ‖u i‖ s ^ 2 - finrank ℝ E * s ^ 2 with hf
  have hfc : Continuous f := by fun_prop
  have hfa : 0 ≤ f a := by
    have h1 : ∑ i ∈ T, a ^ 2 ≤ ∑ i, min ‖u i‖ a ^ 2 := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ T) fun i _ _ ↦ sq_nonneg _)
      rw [min_eq_right (hjm i hi)]
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (finrank ℝ E : ℝ) * a ^ 2 ≤ T.card * a ^ 2 := by gcongr
    simp only [hf]
    linarith
  set b := max a (∑ i, ‖u i‖) with hb
  have hfb : f b ≤ 0 := by
    have hb0 : 0 < b := ha0.trans_le (le_max_left _ _)
    have h1 : ∑ i, min ‖u i‖ b ^ 2 ≤ b ^ 2 := by
      calc ∑ i, min ‖u i‖ b ^ 2 ≤ ∑ i, ‖u i‖ * b := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [sq]
            exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
              (le_min (norm_nonneg _) hb0.le) (norm_nonneg _)
        _ = (∑ i, ‖u i‖) * b := (Finset.sum_mul _ _ _).symm
        _ ≤ b ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) hb0.le
    have h2 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    simp only [hf]
    nlinarith [sq_nonneg b]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (le_max_left a (∑ i, ‖u i‖)) hfc.continuousOn
    (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨hfb, hfa⟩)
  exact ⟨s, ha0.trans_le hs.1, sub_eq_zero.1 hs0⟩

/-- **Slabs and power means of order `p ≤ 2`.** Let `u i` be vectors of a Euclidean space of
dimension `n` with `∑ ‖u i‖ ^ p ≤ n R ^ p`, where `0 < p ≤ 2` and `R > 0`. Then the intersection of
the slabs `{x | |⟪u i, x⟫| ≤ 1}` has volume at least `(2 / R) ^ n`. -/
theorem le_volume_slabs_of_le_two {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 2) (u : ι → E) {R : ℝ}
    (hR : 0 < R) (h : ∑ i, ‖u i‖ ^ p ≤ finrank ℝ E * R ^ p) :
    ENNReal.ofReal ((2 / R) ^ finrank ℝ E) ≤ volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} := by
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · have : Subsingleton E := finrank_zero_iff.1 hn
    have h1 := le_volume_slabs_of_two_le le_rfl u one_pos (by simp [Subsingleton.elim (u _) 0, hn])
    rw [hn, pow_zero] at h1 ⊢
    exact h1
  by_cases hsp : Submodule.span ℝ (range u) = ⊤
  swap
  · rw [volume_slabs_eq_top hsp]
    exact le_top
  obtain ⟨s, hs0, hs⟩ := exists_sum_min_sq_eq hsp hn
  have hn' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  set z : ι → ℝ := fun i ↦ max 1 (‖u i‖ / s) with hz
  have hz1 (i : ι) : 1 ≤ z i := le_max_left _ _
  have hz0 (i : ι) : 0 < z i := one_pos.trans_le (hz1 i)
  have hzs (i : ι) (h1 : ‖u i‖ ≤ s) : z i = 1 := max_eq_left ((div_le_one hs0).2 h1)
  have hzl (i : ι) (h1 : s ≤ ‖u i‖) : z i = ‖u i‖ / s := max_eq_right ((one_le_div hs0).2 h1)
  have hzu (i : ι) : (z i)⁻¹ * ‖u i‖ = min ‖u i‖ s := by
    rw [inv_mul_eq_iff_eq_mul₀ (hz0 i).ne']
    rcases le_total ‖u i‖ s with h1 | h1
    · rw [min_eq_left h1, hzs i h1, one_mul]
    · rw [min_eq_right h1, hzl i h1, div_mul_cancel₀ _ hs0.ne']
  have hle := le_volume_slabs (E := E) (p := 2) one_le_two (c := fun i ↦ (z i)⁻¹)
    (l := fun i ↦ π / 4 * (z i)⁻¹ ^ 2) (fun i ↦ inv_pos.2 (hz0 i))
    (fun i ↦ inv_le_one_of_one_le₀ (hz1 i)) (fun i ↦ by have := hz0 i; positivity)
    (fun i ↦ le_of_eq (by
      have h1 : π / 4 * (z i)⁻¹ ^ 2 = (√π / 2 * (z i)⁻¹) ^ (2 : ℝ) := by
        rw [rpow_two, mul_pow, div_pow, sq_sqrt pi_pos.le]
        norm_num
      have h2 : 0 < √π / 2 * (z i)⁻¹ := by have := hz0 i; positivity
      have h3 := hz0 i
      rw [h1, ← rpow_mul h2.le, mul_div_cancel₀ _ two_ne_zero, rpow_neg_one,
        show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, Gamma_three_halves]
      field_simp)) u (s := 2 / s) (by positivity)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle
  have h1 : (finrank ℝ E : ℝ) / 2 - (2 / s) ^ (2 : ℝ) * gaussianMoment 2 *
      ∑ i, π / 4 * (z i)⁻¹ ^ 2 * ‖u i‖ ^ (2 : ℝ) = 0 := by
    have h2 (i : ι) : π / 4 * (z i)⁻¹ ^ 2 * ‖u i‖ ^ (2 : ℝ) = π / 4 * min ‖u i‖ s ^ 2 := by
      rw [← hzu, rpow_two]
      ring
    simp only [h2]
    rw [← Finset.mul_sum, hs, gaussianMoment_two, rpow_two]
    field_simp
    ring
  rw [h1, exp_zero, mul_one, Finset.prod_inv_distrib]
  -- The inequality between the weighted means of the numbers `z i ^ p`.
  have hw1 : ∑ i, min ‖u i‖ s ^ 2 / (finrank ℝ E * s ^ 2) = 1 := by
    rw [← Finset.sum_div, hs, div_self (by positivity)]
  have hm := geom_mean_le_arith_mean_weighted Finset.univ
    (fun i ↦ min ‖u i‖ s ^ 2 / (finrank ℝ E * s ^ 2)) (fun i ↦ z i ^ p)
    (fun i _ ↦ by positivity) hw1 (fun i _ ↦ (rpow_pos_of_pos (hz0 i) p).le)
  have h2 : ∑ i, min ‖u i‖ s ^ 2 / (finrank ℝ E * s ^ 2) * z i ^ p ≤ (R / s) ^ p := by
    have h3 (i : ι) : min ‖u i‖ s ^ 2 / (finrank ℝ E * s ^ 2) * z i ^ p ≤
        (finrank ℝ E * s ^ p)⁻¹ * ‖u i‖ ^ p := by
      rcases le_total ‖u i‖ s with h4 | h4
      · have h5 : ‖u i‖ / s ≤ 1 := (div_le_one hs0).2 h4
        have h6 : (‖u i‖ / s) ^ 2 ≤ (‖u i‖ / s) ^ p := by
          rcases (norm_nonneg (u i)).eq_or_lt with h7 | h7
          · rw [← h7]
            simp [zero_rpow hp0.ne']
          · rw [← rpow_two]
            exact rpow_le_rpow_of_exponent_ge (by positivity) h5 hp
        rw [min_eq_left h4, hzs i h4, one_rpow, mul_one]
        calc ‖u i‖ ^ 2 / (finrank ℝ E * s ^ 2) = (finrank ℝ E : ℝ)⁻¹ * (‖u i‖ / s) ^ 2 := by
              field_simp
          _ ≤ (finrank ℝ E : ℝ)⁻¹ * (‖u i‖ / s) ^ p := by gcongr
          _ = _ := by
              rw [div_rpow (norm_nonneg _) hs0.le, mul_inv]
              ring
      · rw [min_eq_right h4, hzl i h4, div_rpow (norm_nonneg _) hs0.le]
        refine le_of_eq ?_
        field_simp
    refine (Finset.sum_le_sum fun i _ ↦ h3 i).trans ?_
    rw [← Finset.mul_sum, div_rpow hR.le hs0.le]
    calc (finrank ℝ E * s ^ p)⁻¹ * ∑ i, ‖u i‖ ^ p
        ≤ (finrank ℝ E * s ^ p)⁻¹ * (finrank ℝ E * R ^ p) := by gcongr
      _ = R ^ p / s ^ p := by field_simp
  have h3 : ∏ i, z i ≤ (R / s) ^ finrank ℝ E := by
    have h4 (i : ι) : ((z i ^ p) ^ (min ‖u i‖ s ^ 2 / (finrank ℝ E * s ^ 2))) ^ finrank ℝ E =
        z i ^ p := by
      rcases le_total ‖u i‖ s with h5 | h5
      · rw [hzs i h5]
        simp
      · rw [min_eq_right h5, ← rpow_natCast, ← rpow_mul (rpow_pos_of_pos (hz0 i) p).le,
          show s ^ 2 / (finrank ℝ E * s ^ 2) * (finrank ℝ E : ℝ) = 1 by field_simp, rpow_one]
    have h5 := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦
      rpow_nonneg (rpow_pos_of_pos (hz0 i) p).le _) (hm.trans h2) (finrank ℝ E)
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ ↦ h4 i,
      finsetProd_rpow _ _ fun i _ ↦ (hz0 i).le, ← rpow_natCast, ← rpow_mul (by positivity),
      mul_comm p, rpow_mul (by positivity), rpow_natCast] at h5
    exact (rpow_le_rpow_iff (Finset.prod_nonneg fun i _ ↦ (hz0 i).le) (by positivity) hp0).1 h5
  have h4 : 0 < ∏ i, z i := Finset.prod_pos fun i _ ↦ hz0 i
  rw [← div_eq_inv_mul, le_div_iff₀ h4]
  calc (2 / R) ^ finrank ℝ E * ∏ i, z i ≤ (2 / R) ^ finrank ℝ E * (R / s) ^ finrank ℝ E := by
        gcongr
    _ = (2 / s) ^ finrank ℝ E := by
        rw [← mul_pow]
        congr 1
        field_simp

private theorem max_mul_rpow_le {y : ℝ} (hy : 1 ≤ y) :
    max 1 (log y) * y ^ (1 / max 1 (log y)) ≤ exp 1 * log (y + 1) := by
  have hy0 : 0 < y := by linarith
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  rcases le_total 1 (log y) with h | h
  · have h0 : 0 < log y := by linarith
    rw [max_eq_right h, rpow_def_of_pos hy0, mul_one_div_cancel h0.ne', mul_comm]
    gcongr
    linarith
  · rw [max_eq_left h, one_mul, div_one, rpow_one]
    have h1 : y ≤ exp 1 := (log_le_iff_le_exp hy0).1 h
    have h2 := one_sub_inv_le_log_of_pos (x := (y + 1) / exp 1) (by positivity)
    rw [log_div (by positivity) (exp_pos 1).ne', log_exp, inv_div] at h2
    have h3 : 2 - exp 1 / (y + 1) ≤ log (y + 1) := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (exp_pos 1).le)
    rw [← sub_nonneg, show exp 1 * (2 - exp 1 / (y + 1)) - y =
      ((2 * exp 1 - y) * (y + 1) - exp 1 ^ 2) / (y + 1) by field_simp; ring]
    refine div_nonneg ?_ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 h1)]

/-- **Slabs with normal vectors of length at most one.** Let `u i` be `N` vectors of length at most
one in a Euclidean space of dimension `n`, and let `K` be the intersection of the slabs
`{x | |⟪u i, x⟫| ≤ 1}`. Then `vol B / vol K ≤ ((12 / n) log (N / n + 1)) ^ (n / 2)` for the unit
ball `B`. -/
theorem volume_closedBall_div_volume_slabs_le (u : ι → E) (hu : ∀ i, ‖u i‖ ≤ 1) :
    volume (Metric.closedBall (0 : E) 1) / volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} ≤
      ENNReal.ofReal ((12 * log (Fintype.card ι / finrank ℝ E + 1) / finrank ℝ E) ^
        ((finrank ℝ E : ℝ) / 2)) := by
  rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
  · rw [hn, Nat.cast_zero, zero_div, rpow_zero, ENNReal.ofReal_one]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    refine measure_mono fun x hx i ↦ (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hu i) (mem_closedBall_zero_iff.1 hx) (norm_nonneg _) zero_le_one).trans
      (one_mul 1).le
  by_cases hsp : Submodule.span ℝ (range u) = ⊤
  swap
  · rw [volume_slabs_eq_top hsp, ENNReal.div_top]
    exact zero_le
  have hnN : finrank ℝ E ≤ Fintype.card ι := by
    have h := finrank_range_le_card (R := ℝ) u
    rwa [Set.finrank, hsp, finrank_top] at h
  have hn' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  set y : ℝ := Fintype.card ι / finrank ℝ E with hy
  have hy1 : 1 ≤ y := (one_le_div hn').2 (by exact_mod_cast hnN)
  have hy0 : 0 < y := by linarith
  set q := max 1 (log y) with hq
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have h1 := le_volume_slabs_of_two_le (p := 2 * q) (by linarith) u (R := y ^ (1 / (2 * q)))
    (by positivity) (by
      rw [← rpow_mul hy0.le, one_div_mul_cancel (by positivity), rpow_one, hy,
        mul_div_cancel₀ _ hn'.ne']
      calc ∑ i, ‖u i‖ ^ (2 * q) ≤ ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ rpow_le_one (norm_nonneg _) (hu i) (by positivity)
        _ = Fintype.card ι := by simp)
  have h2 := max_mul_rpow_le hy1
  rw [← hq] at h2
  have hL : 0 < log (y + 1) := log_pos (by linarith)
  have h3 : (2 / (√(2 * q / 2) * y ^ (1 / (2 * q)))) ^ finrank ℝ E =
      (4 / (q * y ^ (1 / q))) ^ ((finrank ℝ E : ℝ) / 2) := by
    have h4 : 4 / (q * y ^ (1 / q)) = (2 / (√(2 * q / 2) * y ^ (1 / (2 * q)))) ^ (2 : ℝ) := by
      rw [rpow_two, div_pow, mul_pow, sq_sqrt (by positivity), ← rpow_natCast (y ^ _),
        ← rpow_mul hy0.le, show 2 * q / 2 = q by ring,
        show 1 / (2 * q) * ((2 : ℕ) : ℝ) = 1 / q by push_cast; field_simp]
      norm_num
    rw [h4, ← rpow_mul (by positivity), mul_div_cancel₀ _ two_ne_zero, rpow_natCast]
  rw [h3] at h1
  refine ENNReal.div_le_of_le_mul (le_trans ?_ (mul_le_mul' le_rfl h1))
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_rpow (by positivity) (by positivity),
    ← ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume)).ne, ← measureReal_def,
    volume_real_closedBall_eq_euclideanBallVolume]
  refine ENNReal.ofReal_le_ofReal ((euclideanBallVolume_le_rpow _).trans ?_)
  refine rpow_le_rpow (by positivity) ?_ (by positivity)
  have h5 : 0 < q * y ^ (1 / q) := by positivity
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hn'.le
  rw [mul_div_assoc', le_div_iff₀ h5]
  have h6 : 2 * π * exp 1 * exp 1 ≤ 48 := by
    have h7 := pi_lt_d2
    have h8 := exp_one_lt_d9
    have h9 : exp 1 * exp 1 ≤ 7.4 := by nlinarith [exp_pos 1]
    nlinarith [pi_pos, exp_pos 1]
  calc 2 * π * exp 1 * (q * y ^ (1 / q)) ≤ 2 * π * exp 1 * (exp 1 * log (y + 1)) := by gcongr
    _ = 2 * π * exp 1 * exp 1 * log (y + 1) := by ring
    _ ≤ 48 * log (y + 1) := by gcongr
    _ = 12 * log (y + 1) * 4 := by ring

end TopComb
