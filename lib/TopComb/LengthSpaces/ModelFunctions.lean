module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Sturm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Trigonometry of the model planes for all curvatures at once

Write `sn = curvatureSine κ` and `cs = curvatureCosine κ` for the sine and cosine of the plane of
constant curvature `κ`: `sn r` is `sin (√κ r) / √κ`, `r` or `sinh (√(-κ) r) / √(-κ)`. This file adds
the addition formulas and the function

`hav κ r = sn (r / 2) ^ 2`,

which is `r ^ 2 / 4` for `κ = 0` and satisfies `κ * hav κ r = (1 - cs r) / 2` for all `κ`. With
`hav` in place of `cs` the formulas of plane trigonometry have one form for all real `κ`, without
division by `κ`: the law of cosines for a triangle with sides `a`, `b`, `c` and the angle `θ`
opposite `c` is `hav c = hav (a - b) + sn a * sn b * sin (θ / 2) ^ 2`.

Lengths below the diameter `π / √κ` of the model plane, for `κ > 0`, are described by the condition
`√κ * r < π`. It holds for every `r` if `κ ≤ 0`, because then `√κ = 0`.

## Main definitions

* `hav κ r`: the function above.
* `havInv κ u`: the inverse of `hav κ`; `r ≤ havInv κ u ↔ hav κ r ≤ u` (`le_havInv_iff`).

## Main results

* `sn_add`, `cs_add`, `sn_sub`, `cs_sub`: the addition formulas.
* `stewart_aux`, `stewart_aux'`: the two identities behind Stewart's theorem in the model planes.
* `sn_mul_sn_le`: the quotient `sn_κ(u) / sn_κ(v)` for `u ≤ v` is monotone in `κ` (Sturm).
-/

@[expose] public section

open Real Set TauCeti

noncomputable section

namespace TopComb.LengthSpaces

variable {κ : ℝ}

/-! ### Addition formulas -/

theorem sn_add (κ x y : ℝ) : curvatureSine κ (x + y) =
    curvatureSine κ x * curvatureCosine κ y + curvatureCosine κ x * curvatureSine κ y := by
  rcases lt_trichotomy 0 κ with h | rfl | h
  · simp only [curvatureSine_of_pos h, curvatureCosine_of_pos h, mul_add, sin_add]
    ring
  · simp
  · simp only [curvatureSine_of_neg h, curvatureCosine_of_neg h, mul_add, sinh_add]
    ring

theorem cs_add (κ x y : ℝ) : curvatureCosine κ (x + y) =
    curvatureCosine κ x * curvatureCosine κ y - κ * (curvatureSine κ x * curvatureSine κ y) := by
  rcases lt_trichotomy 0 κ with h | rfl | h
  · have h' := (sqrt_pos.2 h).ne'
    simp only [curvatureSine_of_pos h, curvatureCosine_of_pos h, mul_add, cos_add]
    field_simp
    rw [sq_sqrt h.le]
    ring
  · simp
  · have h' := (sqrt_pos.2 (neg_pos.2 h)).ne'
    simp only [curvatureSine_of_neg h, curvatureCosine_of_neg h, mul_add, cosh_add]
    field_simp
    rw [sq_sqrt (neg_pos.2 h).le]
    ring

theorem sn_sub (κ x y : ℝ) : curvatureSine κ (x - y) =
    curvatureSine κ x * curvatureCosine κ y - curvatureCosine κ x * curvatureSine κ y := by
  rw [sub_eq_add_neg, sn_add, curvatureCosine_neg, curvatureSine_neg]
  ring

theorem cs_sub (κ x y : ℝ) : curvatureCosine κ (x - y) =
    curvatureCosine κ x * curvatureCosine κ y + κ * (curvatureSine κ x * curvatureSine κ y) := by
  rw [sub_eq_add_neg, cs_add, curvatureCosine_neg, curvatureSine_neg]
  ring

theorem sn_sq_sub_sn_sq (κ x y : ℝ) : curvatureSine κ x ^ 2 - curvatureSine κ y ^ 2 =
    curvatureSine κ (x + y) * curvatureSine κ (x - y) := by
  rw [sn_add, sn_sub]
  linear_combination (-curvatureSine κ x ^ 2) * curvatureCosine_sq_add_mul_curvatureSine_sq κ y +
    curvatureSine κ y ^ 2 * curvatureCosine_sq_add_mul_curvatureSine_sq κ x

/-! ### Signs and monotonicity -/

private theorem lt_div_of_sqrt_mul_lt {t c : ℝ} (h : √κ * t < c) : 0 < κ → t < c / √κ :=
  fun hκ => (lt_div_iff₀' (sqrt_pos.2 hκ)).2 h

private theorem le_div_of_sqrt_mul_le {t c : ℝ} (h : √κ * t ≤ c) : 0 < κ → t ≤ c / √κ :=
  fun hκ => (le_div_iff₀' (sqrt_pos.2 hκ)).2 h

theorem sn_pos {t : ℝ} (ht : 0 < t) (h : √κ * t < π) : 0 < curvatureSine κ t :=
  curvatureSine_pos ht (lt_div_of_sqrt_mul_lt h)

theorem sn_nonneg {t : ℝ} (ht : 0 ≤ t) (h : √κ * t ≤ π) : 0 ≤ curvatureSine κ t :=
  curvatureSine_nonneg ht (le_div_of_sqrt_mul_le h)

theorem cs_pos {t : ℝ} (ht : 0 ≤ t) (h : √κ * t < π / 2) : 0 < curvatureCosine κ t :=
  curvatureCosine_pos ht fun hκ => by
    rw [← div_div]
    exact lt_div_of_sqrt_mul_lt h hκ

/-- The model sine is strictly increasing up to a quarter of the period. -/
theorem sn_lt_sn {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : √κ * t ≤ π / 2) :
    curvatureSine κ s < curvatureSine κ t := by
  rcases lt_trichotomy 0 κ with h | rfl | h
  · have h' := sqrt_pos.2 h
    rw [curvatureSine_of_pos h, curvatureSine_of_pos h]
    refine div_lt_div_of_pos_right (sin_lt_sin_of_lt_of_le_pi_div_two ?_ ht
      (mul_lt_mul_of_pos_left hst h')) h'
    linarith [mul_nonneg h'.le hs, pi_pos]
  · simpa using hst
  · have h' := sqrt_pos.2 (neg_pos.2 h)
    rw [curvatureSine_of_neg h, curvatureSine_of_neg h]
    exact div_lt_div_of_pos_right (sinh_lt_sinh.2 (mul_lt_mul_of_pos_left hst h')) h'

theorem sn_le_sn {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : √κ * t ≤ π / 2) :
    curvatureSine κ s ≤ curvatureSine κ t := by
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  · exact (sn_lt_sn hs hst ht).le

/-- **Monotonicity in the curvature.** For `0 ≤ u ≤ v` the quotient `sn_κ(u) / sn_κ(v)` is monotone
in `κ`; here multiplied out, for `μ ≤ κ`. This is Sturm's comparison theorem. -/
theorem sn_mul_sn_le {μ u v : ℝ} (hμ : μ ≤ κ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : √κ * v < π) :
    curvatureSine μ u * curvatureSine κ v ≤ curvatureSine κ u * curvatureSine μ v := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have hv0 : 0 < v := hu.trans_le huv
  -- Choose a bound between `v` and the first zero.
  obtain ⟨b, hvb, hb⟩ : ∃ b, v < b ∧ √κ * b < π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h | h
    · exact ⟨v + 1, lt_add_one v, by rw [← h]; simpa using pi_pos⟩
    · obtain ⟨b, h1, h2⟩ := exists_between ((lt_div_iff₀' h).2 hv)
      exact ⟨b, h1, (lt_div_iff₀' h).1 h2⟩
  have hb0 : 0 < b := hv0.trans hvb
  have hbd {t : ℝ} (ht : t ∈ Ioo 0 b) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht.2.le (sqrt_nonneg κ)).trans_lt hb
  have hμb {t : ℝ} (ht : t ∈ Ioo 0 b) : 0 < curvatureSine μ t :=
    sn_pos ht.1 ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt hμ) ht.1.le).trans_lt (hbd ht))
  have hmono := monotoneOn_div_curvatureSine (κ := κ) (b := b) (f := curvatureSine μ)
    (f' := curvatureCosine μ) (f'' := fun r => -μ * curvatureSine μ r)
    (le_div_of_sqrt_mul_le hb.le)
    (by
      have := (contDiff_curvatureSine μ).continuous.tendsto 0
      rw [curvatureSine_zero_right] at this
      exact this.mono_left nhdsWithin_le_nhds)
    (fun t _ => hasDerivAt_curvatureSine μ t) (fun t _ => hasDerivAt_curvatureCosine μ t)
    (fun t ht => by nlinarith [hμb ht])
  have hu' : u ∈ Ioo 0 b := ⟨hu, huv.trans_lt hvb⟩
  have hv' : v ∈ Ioo 0 b := ⟨hv0, hvb⟩
  have := hmono hu' hv' huv
  rw [div_le_div_iff₀ (sn_pos hu (hbd hu')) (sn_pos hv0 hv)] at this
  linarith

/-! ### The function `hav` -/

/-- The function `hav κ r = sn_κ(r / 2) ^ 2`. For `κ = 0` it is `r ^ 2 / 4`. -/
def hav (κ r : ℝ) : ℝ := curvatureSine κ (r / 2) ^ 2

theorem hav_nonneg (κ r : ℝ) : 0 ≤ hav κ r := sq_nonneg _

@[simp] theorem hav_zero_right (κ : ℝ) : hav κ 0 = 0 := by simp [hav]

@[simp] theorem hav_zero_left (r : ℝ) : hav 0 r = r ^ 2 / 4 := by
  simp [hav, div_pow]
  norm_num

@[simp] theorem hav_neg (κ r : ℝ) : hav κ (-r) = hav κ r := by simp [hav, neg_div]

theorem hav_sub_comm (κ a b : ℝ) : hav κ (a - b) = hav κ (b - a) := by
  rw [← neg_sub, hav_neg]

theorem hav_abs (κ r : ℝ) : hav κ |r| = hav κ r := by
  rcases abs_choice r with h | h <;> simp [h]

theorem continuous_hav (κ : ℝ) : Continuous (hav κ) :=
  ((contDiff_curvatureSine κ).continuous.comp (continuous_id.div_const 2)).pow 2

/-- `κ hav κ r = (1 - cs_κ(r)) / 2`. -/
theorem mul_hav (κ r : ℝ) : κ * hav κ r = (1 - curvatureCosine κ r) / 2 := by
  have h1 := cs_add κ (r / 2) (r / 2)
  rw [add_halves] at h1
  have h2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (r / 2)
  rw [hav]
  linear_combination h1 / 2 + h2 / 2

theorem hav_eq_div (hκ : κ ≠ 0) (r : ℝ) : hav κ r = (1 - curvatureCosine κ r) / 2 / κ := by
  rw [← mul_hav, mul_div_cancel_left₀ _ hκ]

theorem hav_sub_hav (κ x y : ℝ) : hav κ x - hav κ y =
    curvatureSine κ ((x + y) / 2) * curvatureSine κ ((x - y) / 2) := by
  rw [hav, hav, sn_sq_sub_sn_sq]
  congr 2 <;> ring

theorem hav_add_sub_hav_sub (κ a b : ℝ) :
    hav κ (a + b) - hav κ (a - b) = curvatureSine κ a * curvatureSine κ b := by
  rw [hav_sub_hav]
  congr 2 <;> ring

theorem hav_lt_hav {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : √κ * s ≤ π) : hav κ r < hav κ s := by
  have h2 : √κ * (s / 2) ≤ π / 2 := by linarith
  have h0 : √κ * (r / 2) ≤ π / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans h2
  exact pow_lt_pow_left₀ (sn_lt_sn (by positivity) (by linarith) h2)
    (sn_nonneg (by positivity) (by linarith [pi_pos])) two_ne_zero

theorem hav_le_hav {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : √κ * s ≤ π) : hav κ r ≤ hav κ s := by
  rcases hrs.eq_or_lt with rfl | hrs
  · rfl
  · exact (hav_lt_hav hr hrs hs).le

theorem hav_le_hav_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : √κ * r ≤ π) (hs' : √κ * s ≤ π) :
    hav κ r ≤ hav κ s ↔ r ≤ s :=
  ⟨fun h => le_of_not_gt fun hlt => (hav_lt_hav hs hlt hr').not_ge h, fun h => hav_le_hav hr h hs'⟩

/-- For `κ ≠ 0` the cosine `cs` is injective on `[0, π / √κ]`. -/
theorem eq_of_cs_eq (hκ : κ ≠ 0) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : √κ * r ≤ π)
    (hs' : √κ * s ≤ π) (h : curvatureCosine κ r = curvatureCosine κ s) : r = s := by
  have h1 : hav κ r = hav κ s := by rw [hav_eq_div hκ, hav_eq_div hκ, h]
  exact le_antisymm ((hav_le_hav_iff hr hs hr' hs').1 h1.le)
    ((hav_le_hav_iff hs hr hs' hr').1 h1.ge)

theorem hav_pos {r : ℝ} (hr : 0 < r) (h : √κ * r ≤ π) : 0 < hav κ r := by
  simpa using hav_lt_hav le_rfl hr h

/-! ### The inverse of `hav` -/

/-- The inverse of `hav κ`: the length `r` with `hav κ r = u`, that is, `2 arcsin (√κ √u) / √κ`,
`2 √u` or `2 arsinh (√(-κ) √u) / √(-κ)`. -/
def havInv (κ u : ℝ) : ℝ :=
  if 0 < κ then 2 * (arcsin (√κ * √u) / √κ)
  else if κ = 0 then 2 * √u else 2 * (arsinh (√(-κ) * √u) / √(-κ))

/-- `havInv κ` is a right adjoint of `hav κ`. -/
theorem le_havInv_iff {r u : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hu : 0 ≤ u) :
    r ≤ havInv κ u ↔ hav κ r ≤ u := by
  have h0 : 0 ≤ curvatureSine κ (r / 2) :=
    sn_nonneg (by positivity) (by nlinarith [sqrt_nonneg κ, pi_pos])
  have h1 : hav κ r ≤ u ↔ curvatureSine κ (r / 2) ≤ √u := (le_sqrt h0 hu).symm
  rw [h1]
  rcases lt_trichotomy 0 κ with h | rfl | h
  · have h' := sqrt_pos.2 h
    rw [havInv, ite_eq_left h, curvatureSine_of_pos h, div_le_iff₀ h', mul_comm (√u),
      ← le_arcsin_iff_sin_le' ⟨by linarith [mul_nonneg h'.le hr, pi_pos], by linarith⟩,
      ← div_le_iff₀' zero_lt_two, le_div_iff₀ h', mul_comm]
  · simp only [havInv, lt_self_iff_false, ite_false, ite_true, curvatureSine_zero_left]
    rw [div_le_iff₀' zero_lt_two]
  · have h' := sqrt_pos.2 (neg_pos.2 h)
    rw [havInv, ite_eq_right h.not_gt, ite_eq_right h.ne, curvatureSine_of_neg h, div_le_iff₀ h',
      mul_comm (√u), ← div_le_iff₀' zero_lt_two, le_div_iff₀ h',
      ← arsinh_le_arsinh (x := sinh _), arsinh_sinh, mul_comm]

theorem havInv_nonneg (κ u : ℝ) : 0 ≤ havInv κ u := by
  unfold havInv
  split_ifs
  · exact mul_nonneg zero_le_two (div_nonneg (arcsin_nonneg.2 (by positivity)) (sqrt_nonneg _))
  · positivity
  · exact mul_nonneg zero_le_two (div_nonneg (arsinh_nonneg_iff.2 (by positivity)) (sqrt_nonneg _))

theorem sqrt_mul_havInv_le (κ u : ℝ) : √κ * havInv κ u ≤ π := by
  by_cases h : 0 < κ
  · have h' := (sqrt_pos.2 h).ne'
    rw [havInv, ite_eq_left h]
    field_simp
    linarith [arcsin_le_pi_div_two (√κ * √u)]
  · rw [sqrt_eq_zero_of_nonpos (not_lt.1 h), zero_mul]
    exact pi_pos.le

theorem havInv_hav {r : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) : havInv κ (hav κ r) = r := by
  have h0 := havInv_nonneg κ (hav κ r)
  have h1 := sqrt_mul_havInv_le κ (hav κ r)
  refine le_antisymm ?_ ((le_havInv_iff hr hr' (hav_nonneg _ _)).2 le_rfl)
  exact (hav_le_hav_iff h0 hr h1 hr').1 ((le_havInv_iff h0 h1 (hav_nonneg _ _)).1 le_rfl)

theorem havInv_le_iff {r u : ℝ} (hr : 0 ≤ r) (hr' : √κ * r < π) (hu : 0 ≤ u) :
    havInv κ u ≤ r ↔ u ≤ hav κ r := by
  constructor
  · intro h
    by_contra! hlt
    -- A slightly longer length still has `hav` at most `u`.
    have hcont : ∀ᶠ s in nhdsWithin r (Ioi r), hav κ s < u ∧ √κ * s < π :=
      ((((continuous_hav κ).tendsto r).eventually_lt_const hlt).and
        (((continuous_const_mul (√κ)).tendsto r).eventually_lt_const hr')).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (hcont.and self_mem_nhdsWithin).exists
    exact absurd ((le_havInv_iff (hr.trans (le_of_lt hs3)) hs2.le hu).2 hs1.le)
      (not_le.2 (h.trans_lt hs3))
  · intro h
    by_contra! hlt
    have := (le_havInv_iff (havInv_nonneg κ u) (sqrt_mul_havInv_le κ u) hu).1 le_rfl
    exact ((hav_lt_hav hr hlt (sqrt_mul_havInv_le κ u)).trans_le this).not_ge h

theorem hav_havInv {u : ℝ} (hu : 0 ≤ u) (hu' : κ * u ≤ 1) : hav κ (havInv κ u) = u := by
  refine le_antisymm ((le_havInv_iff (havInv_nonneg κ u) (sqrt_mul_havInv_le κ u) hu).1 le_rfl) ?_
  rcases (sqrt_mul_havInv_le κ u).lt_or_eq with h | h
  · exact (havInv_le_iff (havInv_nonneg κ u) h hu).1 le_rfl
  · -- The length is half of the period, where `κ * hav = 1`.
    have hκ : 0 < κ := by
      by_contra hκ
      rw [sqrt_eq_zero_of_nonpos (not_lt.1 hκ), zero_mul] at h
      exact pi_pos.ne h
    have h1 := mul_hav κ (havInv κ u)
    rw [curvatureCosine_of_pos hκ, h, cos_pi] at h1
    exact le_of_mul_le_mul_left (by linarith) hκ

@[simp] theorem havInv_zero_left (u : ℝ) : havInv 0 u = 2 * √u := by simp [havInv]

/-! ### The identities behind Stewart's theorem -/

/-- The excess `sn p + sn q - sn (p + q)` as a product. -/
theorem mul_two_mul_sn_half (κ p q : ℝ) : κ * (2 *
    (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) * curvatureSine κ (q / 2))) =
      (curvatureSine κ p + curvatureSine κ q - curvatureSine κ (p + q)) / 2 := by
  have hp := sn_add κ (p / 2) (p / 2)
  have hq := sn_add κ (q / 2) (q / 2)
  have hpq := sn_add κ ((p + q) / 2) ((p + q) / 2)
  have hc := cs_add κ (p / 2) (q / 2)
  have hs := sn_add κ (p / 2) (q / 2)
  rw [add_halves] at hp hq hpq
  rw [← add_div] at hc hs
  rw [hp, hq, hpq, hc, hs]
  have h1 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (p / 2)
  have h2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ (q / 2)
  linear_combination (curvatureSine κ (p / 2) * curvatureCosine κ (p / 2)) * h2 +
    (curvatureSine κ (q / 2) * curvatureCosine κ (q / 2)) * h1

private theorem two_mul_mul_eq (hκ : κ ≠ 0) (p q : ℝ) :
    2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) * curvatureSine κ (q / 2)) =
      (curvatureSine κ p + curvatureSine κ q - curvatureSine κ (p + q)) / 2 / κ := by
  rw [eq_div_iff hκ, ← mul_two_mul_sn_half, mul_comm]

/-- An identity of model trigonometry: it compares the angles at the end point of a side of a
triangle that is divided into parts `p` and `q`. -/
theorem stewart_aux (κ a p q : ℝ) :
    curvatureSine κ q * hav κ a -
        2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) * curvatureSine κ (q / 2)) =
      curvatureSine κ (p + q) * hav κ (a - p) - curvatureSine κ p * hav κ (a - (p + q)) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp only [curvatureSine_zero_left, hav_zero_left]
    ring
  · rw [two_mul_mul_eq hκ, hav_eq_div hκ, hav_eq_div hκ, hav_eq_div hκ, cs_sub, cs_sub, sn_add,
      cs_add]
    field_simp
    linear_combination (curvatureSine κ q * curvatureCosine κ a) *
      curvatureCosine_sq_add_mul_curvatureSine_sq κ p

/-- An identity of model trigonometry: it compares the two angles at a point that divides a side of
a triangle into parts `p` and `q`. -/
theorem stewart_aux' (κ r p q : ℝ) :
    curvatureSine κ q * hav κ (r - p) + curvatureSine κ p * hav κ (r - q) +
        curvatureSine κ r * curvatureSine κ p * curvatureSine κ q =
      curvatureSine κ (p + q) * hav κ r +
        2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) *
        curvatureSine κ (q / 2)) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp only [curvatureSine_zero_left, hav_zero_left]
    ring
  · rw [two_mul_mul_eq hκ, hav_eq_div hκ, hav_eq_div hκ, hav_eq_div hκ, cs_sub, cs_sub, sn_add]
    field_simp
    ring

/-! ### Scaling -/

theorem hav_div_sq_mul (κ c r : ℝ) : hav (κ / c ^ 2) (c * r) = c ^ 2 * hav κ r := by
  rw [hav, mul_div_assoc, curvatureSine_div_sq_mul, mul_pow, hav]

theorem sqrt_div_sq_mul {c : ℝ} (hc : 0 < c) (κ r : ℝ) : √(κ / c ^ 2) * (c * r) = √κ * r := by
  rw [sqrt_div' κ (sq_nonneg c), sqrt_sq hc.le]
  field_simp

end TopComb.LengthSpaces
