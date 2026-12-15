module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TopComb.Basic.Defs

@[expose] public section

/-!
# Angles with integer lifts and their separation

The map from the Kühnel–Banchoff complex to `ℂP²` has coordinates of the form
`E ⟨ℓ, x⟩ = exp (2πi ⟨ℓ, x⟩ / 7)` for integer vectors `ℓ`. For probability vectors `x`, `y` the
difference `⟨ℓ, x⟩ - ⟨ℓ', y⟩` is the average of the integers `ℓ v - ℓ' w` with weights
`x v * y w`. So if these integers lie in an open interval `(7m, 7m + 7)` for all `v` in the
support of `x` and `w` in that of `y`, the two angles differ (`E_pair_ne`). A two-dimensional
version (`E_pair_ne_or_ne`) separates pairs of angles by a box and a linear functional.
-/

namespace TopComb.Embedding.KuehnelBanchoff

open Finset Complex

/-- The angle `exp (2πi t / 7)`. -/
noncomputable def E (t : ℝ) : ℂ := exp (((2 * Real.pi * t / 7 : ℝ) : ℂ) * I)

theorem norm_E (t : ℝ) : ‖E t‖ = 1 := norm_exp_ofReal_mul_I _

theorem continuous_E : Continuous E := by
  unfold E
  fun_prop

theorem E_add (s t : ℝ) : E (s + t) = E s * E t := by
  unfold E
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem E_seven_mul (m : ℤ) : E (7 * m) = 1 := by
  unfold E
  have : (((2 * Real.pi * (7 * (m : ℝ)) / 7 : ℝ) : ℂ) * I) = m * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [this, exp_int_mul_two_pi_mul_I]

theorem exists_of_E_eq {s t : ℝ} (h : E s = E t) : ∃ n : ℤ, s = t + 7 * n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 : (((2 * Real.pi * s / 7 - (2 * Real.pi * t / 7 + n * (2 * Real.pi)) : ℝ) : ℂ) * I) =
      0 := by
    push_cast at hn ⊢
    linear_combination hn
  have h2 : 2 * Real.pi * s / 7 - (2 * Real.pi * t / 7 + n * (2 * Real.pi)) = 0 := by
    have h1' := h1
    rw [mul_eq_zero] at h1'
    exact_mod_cast h1'.resolve_right I_ne_zero
  have h3 : (2 * Real.pi / 7) * (s - (t + 7 * n)) = 0 := by
    rw [← h2]
    ring
  have hpi : 2 * Real.pi / 7 ≠ 0 := by positivity
  have := (mul_eq_zero.1 h3).resolve_left hpi
  linarith

/-- The pairing `⟨ℓ, x⟩` of an integer vector with a real vector. -/
noncomputable def pair {n : ℕ} (l : Fin n → ℤ) (x : Fin n → ℝ) : ℝ := ∑ v, (l v : ℝ) * x v

theorem continuous_pair {n : ℕ} (l : Fin n → ℤ) : Continuous (pair l) := by
  unfold pair
  fun_prop

section Weighted

variable {n : ℕ} {x y : Fin n → ℝ} {S T : Finset (Fin n)}

theorem eq_zero_of_not_mem_supp {v : Fin n} (h : v ∉ supp x) : x v = 0 := by
  simpa [supp] using h

/-- The weighted average of `g` with weights `x v * y w`. -/
private theorem wsum_pos (hx0 : ∀ v, 0 ≤ x v) (hy0 : ∀ w, 0 ≤ y w) (hx1 : ∑ v, x v = 1)
    (hy1 : ∑ w, y w = 1) (hS : supp x ⊆ S) (hT : supp y ⊆ T) {g : Fin n → Fin n → ℝ}
    (hg : ∀ v ∈ S, ∀ w ∈ T, 0 < g v w) : 0 < ∑ v, ∑ w, x v * y w * g v w := by
  have hxv : ∃ v, 0 < x v := by
    by_contra h
    push Not at h
    have : ∑ v, x v ≤ 0 := Finset.sum_nonpos fun v _ => h v
    linarith
  have hyw : ∃ w, 0 < y w := by
    by_contra h
    push Not at h
    have : ∑ w, y w ≤ 0 := Finset.sum_nonpos fun w _ => h w
    linarith
  have hterm : ∀ v w, 0 ≤ x v * y w * g v w := by
    intro v w
    by_cases hv : v ∈ supp x
    · by_cases hw : w ∈ supp y
      · exact mul_nonneg (mul_nonneg (hx0 v) (hy0 w)) (hg v (hS hv) w (hT hw)).le
      · simp [eq_zero_of_not_mem_supp hw]
    · simp [eq_zero_of_not_mem_supp hv]
  obtain ⟨v, hv⟩ := hxv
  obtain ⟨w, hw⟩ := hyw
  refine Finset.sum_pos' (fun v _ => Finset.sum_nonneg fun w _ => hterm v w) ⟨v, mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun w _ => hterm v w) ⟨w, mem_univ _, ?_⟩
  have hvS : v ∈ S := hS (by simp [supp, hv.ne'])
  have hwT : w ∈ T := hT (by simp [supp, hw.ne'])
  exact mul_pos (mul_pos hv hw) (hg v hvS w hwT)

private theorem wsum_nonneg (hx0 : ∀ v, 0 ≤ x v) (hy0 : ∀ w, 0 ≤ y w) (hS : supp x ⊆ S)
    (hT : supp y ⊆ T) {g : Fin n → Fin n → ℝ} (hg : ∀ v ∈ S, ∀ w ∈ T, 0 ≤ g v w) :
    0 ≤ ∑ v, ∑ w, x v * y w * g v w := by
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
  by_cases hv : v ∈ supp x
  · by_cases hw : w ∈ supp y
    · exact mul_nonneg (mul_nonneg (hx0 v) (hy0 w)) (hg v (hS hv) w (hT hw))
    · simp [eq_zero_of_not_mem_supp hw]
  · simp [eq_zero_of_not_mem_supp hv]

private theorem wsum_affine (hx1 : ∑ v, x v = 1) (hy1 : ∑ w, y w = 1) (a c : ℝ)
    (g : Fin n → Fin n → ℝ) :
    ∑ v, ∑ w, x v * y w * (a * g v w + c) = a * ∑ v, ∑ w, x v * y w * g v w + c := by
  have : ∑ v, ∑ w, x v * y w * (a * g v w + c) =
      a * ∑ v, ∑ w, x v * y w * g v w + c * ((∑ v, x v) * ∑ w, y w) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [this, hx1, hy1]
  ring

/-- The difference of two pairings of probability vectors is the weighted average of the
differences of the lifts. -/
theorem pair_sub_pair (hx1 : ∑ v, x v = 1) (hy1 : ∑ w, y w = 1) (l l' : Fin n → ℤ) :
    pair l x - pair l' y = ∑ v, ∑ w, x v * y w * ((l v : ℝ) - l' w) := by
  unfold pair
  have h1 : ∑ v, (l v : ℝ) * x v = ∑ v, ∑ w, x v * y w * (l v : ℝ) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hy1]
    ring
  have h2 : ∑ w, (l' w : ℝ) * y w = ∑ v, ∑ w, x v * y w * (l' w : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hx1]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

variable (hx0 : ∀ v, 0 ≤ x v) (hy0 : ∀ w, 0 ≤ y w) (hx1 : ∑ v, x v = 1)
  (hy1 : ∑ w, y w = 1) (hS : supp x ⊆ S) (hT : supp y ⊆ T)
include hx0 hy0 hx1 hy1 hS hT

/-- If all differences `ℓ v - ℓ' w` over the supports lie in `(7m, 7m + 7)`, the angles
`E ⟨ℓ, x⟩` and `E ⟨ℓ', y⟩` differ. -/
theorem E_pair_ne (l l' : Fin n → ℤ) (m : ℤ)
    (h : ∀ v ∈ S, ∀ w ∈ T, 7 * m < l v - l' w ∧ l v - l' w < 7 * m + 7) :
    E (pair l x) ≠ E (pair l' y) := by
  intro he
  obtain ⟨k, hk⟩ := exists_of_E_eq he
  have hD := pair_sub_pair hx1 hy1 l l'
  set D := ∑ v, ∑ w, x v * y w * ((l v : ℝ) - l' w)
  have h1 : 0 < ∑ v, ∑ w, x v * y w * (1 * ((l v : ℝ) - l' w) + -(7 * m)) :=
    wsum_pos hx0 hy0 hx1 hy1 hS hT fun v hv w hw => by
      have := (h v hv w hw).1
      have : (7 * m : ℝ) < (l v - l' w : ℤ) := by exact_mod_cast this
      push_cast at this
      linarith
  have h2 : 0 < ∑ v, ∑ w, x v * y w * ((-1) * ((l v : ℝ) - l' w) + (7 * m + 7)) :=
    wsum_pos hx0 hy0 hx1 hy1 hS hT fun v hv w hw => by
      have := (h v hv w hw).2
      have : ((l v - l' w : ℤ) : ℝ) < 7 * m + 7 := by exact_mod_cast this
      push_cast at this
      linarith
  rw [wsum_affine hx1 hy1] at h1 h2
  have hDk : D = 7 * k := by linarith
  have hlt1 : (7 * m : ℝ) < 7 * k := by linarith
  have hlt2 : (7 * k : ℝ) < 7 * m + 7 := by linarith
  have a1 : m < k := by exact_mod_cast (by linarith : (m : ℝ) < k)
  have a2 : k < m + 1 := by exact_mod_cast (by linarith : (k : ℝ) < m + 1)
  omega

/-- The two-dimensional separation: if all pairs of differences over the supports lie within
`6` of `(7 p₁, 7 p₂)` and the functional `l` is negative on them after subtracting `(7 p₁, 7 p₂)`,
then one of the two pairs of angles differs. -/
theorem E_pair_ne_or_ne (l₁ l₁' l₂ l₂' : Fin n → ℤ) (p₁ p₂ : ℤ) (l : ℤ × ℤ)
    (h : ∀ v ∈ S, ∀ w ∈ T, |l₁ v - l₁' w - 7 * p₁| ≤ 6 ∧ |l₂ v - l₂' w - 7 * p₂| ≤ 6 ∧
      l.1 * (l₁ v - l₁' w - 7 * p₁) + l.2 * (l₂ v - l₂' w - 7 * p₂) < 0) :
    E (pair l₁ x) ≠ E (pair l₁' y) ∨ E (pair l₂ x) ≠ E (pair l₂' y) := by
  by_contra hc
  push Not at hc
  obtain ⟨k₁, hk₁⟩ := exists_of_E_eq hc.1
  obtain ⟨k₂, hk₂⟩ := exists_of_E_eq hc.2
  have hD₁ := pair_sub_pair hx1 hy1 l₁ l₁'
  have hD₂ := pair_sub_pair hx1 hy1 l₂ l₂'
  have cast_abs : ∀ z : ℤ, |z| ≤ 6 → (-6 : ℝ) ≤ z ∧ (z : ℝ) ≤ 6 := fun z hz => by
    constructor <;> [exact_mod_cast (abs_le.1 hz).1; exact_mod_cast (abs_le.1 hz).2]
  have b₁ : 0 ≤ ∑ v, ∑ w, x v * y w * (1 * ((l₁ v : ℝ) - l₁' w) + (6 - 7 * p₁)) :=
    wsum_nonneg hx0 hy0 hS hT fun v hv w hw => by
      have := cast_abs _ (h v hv w hw).1
      push_cast at this
      linarith
  have b₂ : 0 ≤ ∑ v, ∑ w, x v * y w * ((-1) * ((l₁ v : ℝ) - l₁' w) + (6 + 7 * p₁)) :=
    wsum_nonneg hx0 hy0 hS hT fun v hv w hw => by
      have := cast_abs _ (h v hv w hw).1
      push_cast at this
      linarith
  have b₃ : 0 ≤ ∑ v, ∑ w, x v * y w * (1 * ((l₂ v : ℝ) - l₂' w) + (6 - 7 * p₂)) :=
    wsum_nonneg hx0 hy0 hS hT fun v hv w hw => by
      have := cast_abs _ (h v hv w hw).2.1
      push_cast at this
      linarith
  have b₄ : 0 ≤ ∑ v, ∑ w, x v * y w * ((-1) * ((l₂ v : ℝ) - l₂' w) + (6 + 7 * p₂)) :=
    wsum_nonneg hx0 hy0 hS hT fun v hv w hw => by
      have := cast_abs _ (h v hv w hw).2.1
      push_cast at this
      linarith
  rw [wsum_affine hx1 hy1] at b₁ b₂ b₃ b₄
  have e₁ : k₁ = p₁ := by
    have u1 : (7 * k₁ : ℝ) ≤ 7 * p₁ + 6 := by linarith
    have u2 : (7 * p₁ : ℝ) - 6 ≤ 7 * k₁ := by linarith
    have u1' : 7 * k₁ ≤ 7 * p₁ + 6 := by exact_mod_cast u1
    have u2' : 7 * p₁ - 6 ≤ 7 * k₁ := by exact_mod_cast u2
    omega
  have e₂ : k₂ = p₂ := by
    have u1 : (7 * k₂ : ℝ) ≤ 7 * p₂ + 6 := by linarith
    have u2 : (7 * p₂ : ℝ) - 6 ≤ 7 * k₂ := by linarith
    have u1' : 7 * k₂ ≤ 7 * p₂ + 6 := by exact_mod_cast u1
    have u2' : 7 * p₂ - 6 ≤ 7 * k₂ := by exact_mod_cast u2
    omega
  subst e₁ e₂
  set g : Fin n → Fin n → ℝ := fun v w =>
    (l.1 : ℝ) * ((l₁ v : ℝ) - l₁' w - 7 * k₁) + (l.2 : ℝ) * ((l₂ v : ℝ) - l₂' w - 7 * k₂)
  have hneg : 0 < ∑ v, ∑ w, x v * y w * ((-1) * g v w + 0) :=
    wsum_pos hx0 hy0 hx1 hy1 hS hT fun v hv w hw => by
      have := (h v hv w hw).2.2
      have : ((l.1 * (l₁ v - l₁' w - 7 * k₁) + l.2 * (l₂ v - l₂' w - 7 * k₂) : ℤ) : ℝ) < 0 := by
        exact_mod_cast this
      push_cast at this
      simp only [g]
      linarith
  rw [wsum_affine hx1 hy1] at hneg
  have hsplit : ∑ v, ∑ w, x v * y w * g v w =
      (l.1 : ℝ) * ∑ v, ∑ w, x v * y w * (1 * ((l₁ v : ℝ) - l₁' w) + (-(7 * k₁))) +
        (l.2 : ℝ) * ∑ v, ∑ w, x v * y w * (1 * ((l₂ v : ℝ) - l₂' w) + (-(7 * k₂))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [g]
    ring
  rw [hsplit, wsum_affine hx1 hy1, wsum_affine hx1 hy1, ← hD₁, ← hD₂, hk₁, hk₂] at hneg
  linarith

end Weighted

end TopComb.Embedding.KuehnelBanchoff
