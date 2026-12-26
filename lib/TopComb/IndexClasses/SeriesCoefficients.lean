module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The power series of the index

Let `f` be a power series over `ℝ` with `f₀ = 1`, and `g = 1/f`. Suppose that for `m ≤ M` the
coefficient of `xᵐ` in `g^{m+1}` is `1` for even `m` and `0` for odd `m`. Then `x g' = g - g² + x²`
up to degree `M` (`TopComb.IndexClasses.coeff_ode`). This is the equation of `x / tanh x`. It
follows that the logarithmic derivative of `g` has nonzero coefficients in the positive even degrees
`≤ M`, and that for even `N ≤ M`, `N ≠ 0`, the coefficient of `x^N` in the alternating product of
the series `f(|S| x)` over the subsets `S` of a set with `N` elements is not zero
(`TopComb.IndexClasses.coeff_altProd_ne_zero`).
-/

noncomputable section

open PowerSeries Finset
open scoped fwdDiff

namespace TopComb.IndexClasses

/-- The operator `x d/dx`. -/
def eul (f : PowerSeries ℝ) : PowerSeries ℝ := X * d⁄dX f

theorem coeff_eul (f : PowerSeries ℝ) (k : ℕ) : coeff k (eul f) = k * coeff k f := by
  rcases k with - | k
  · simp [eul]
  · rw [eul, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem eul_mul (f g : PowerSeries ℝ) : eul (f * g) = eul f * g + f * eul g := by
  simp only [eul, Derivation.leibniz, smul_eq_mul]
  ring

theorem eul_pow (f : PowerSeries ℝ) (k : ℕ) : eul (f ^ (k + 1)) = (k + 1) * f ^ k * eul f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, eul_mul, ih]
    push_cast
    ring

theorem eul_one : eul 1 = 0 := by simp [eul]

theorem eul_rescale (r : ℝ) (f : PowerSeries ℝ) : eul (rescale r f) = rescale r (eul f) := by
  ext k
  rw [coeff_eul, coeff_rescale, coeff_rescale, coeff_eul]
  ring

/-- A product with a series of order greater than `M` does not contribute up to degree `M`. -/
theorem coeff_mul_eq_zero {F D : PowerSeries ℝ} {M k : ℕ} (hD : ∀ j ≤ M, coeff j D = 0)
    (hk : k ≤ M) : coeff k (F * D) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [hD p.2 (by have := mem_antidiagonal.1 hp; omega), mul_zero]

section Ode

variable {g : PowerSeries ℝ} {M : ℕ}

/-- **The differential equation** of the series given by the index. -/
theorem coeff_ode (hg : constantCoeff g = 1)
    (h : ∀ m ≤ M, coeff m (g ^ (m + 1)) = if Even m then 1 else 0) :
    ∀ k ≤ M, coeff k (eul g - g + g ^ 2 - X ^ 2) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  set D := eul g - g + g ^ 2 - X ^ 2 with hD
  rcases k with - | k
  · rw [hD, map_sub, map_add, map_sub, coeff_eul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_pow, hg]
    simp
  have h₁ : coeff (k + 1) (g ^ k * D) = coeff (k + 1) D := by
    rw [coeff_mul, Finset.sum_eq_single (0, k + 1)]
    · rw [coeff_zero_eq_constantCoeff_apply, map_pow, hg, one_pow, one_mul]
    · rintro ⟨a, b⟩ hp hne
      have hp' := mem_antidiagonal.1 hp
      dsimp only at hp' ⊢
      have hb : b < k + 1 := by
        rcases Nat.lt_or_ge b (k + 1) with h | h
        · exact h
        · exact absurd (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) hne
      rw [ih b hb (by omega), mul_zero]
    · exact fun h ↦ absurd (mem_antidiagonal.2 (zero_add _)) h
  have h₂ : ((k : PowerSeries ℝ) + 1) * (g ^ k * D) = eul (g ^ (k + 1)) +
      ((k : PowerSeries ℝ) + 1) * (g ^ (k + 1 + 1) - g ^ (k + 1) - g ^ k * X ^ 2) := by
    rw [eul_pow, hD]
    ring
  clear_value D
  have h₃ := congrArg (coeff (k + 1)) h₂
  have hc (F : PowerSeries ℝ) : coeff (k + 1) (((k : PowerSeries ℝ) + 1) * F) =
      ((k : ℝ) + 1) * coeff (k + 1) F := by
    rw [show (k : PowerSeries ℝ) + 1 = C ((k : ℝ) + 1) by simp, coeff_C_mul]
  rw [map_add, hc, hc, h₁, coeff_eul, map_sub, map_sub, h (k + 1) hk] at h₃
  have h₄ : coeff (k + 1) (g ^ k * X ^ 2) = if Even (k + 1) then 1 else 0 := by
    rcases k with - | k
    · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
      simp
    · rw [show k + 1 + 1 = k + 2 from rfl, coeff_mul_X_pow, h k (by omega)]
      simp [Nat.even_add]
  rw [h₄] at h₃
  have hk₀ : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast at h₃
  refine (mul_eq_zero.1 (?_ : ((k : ℝ) + 1) * _ = 0)).resolve_left hk₀
  rw [h₃]
  ring

end Ode

section Signs

variable {f g : PowerSeries ℝ} {M : ℕ}

/-- The signs of the coefficients of the square of a series with alternating coefficients. -/
theorem sign_sq {a b : ℕ → ℝ} {k : ℕ} (hk : k ≠ 0) (ha₀ : a 0 = 0) (hb₀ : b 0 = 0)
    (h : ∀ i < k, (Odd i → a i = 0 ∧ b i = 0) ∧ ∀ j, i = 2 * j → j ≠ 0 →
      0 < (-1) ^ (j + 1) * a i ∧ (-1) ^ (j + 1) * a i < (-1) ^ (j + 1) * b i) :
    (Odd k → ∑ p ∈ antidiagonal k, a p.1 * a p.2 = 0 ∧ ∑ p ∈ antidiagonal k, b p.1 * b p.2 = 0) ∧
    ∀ j, k = 2 * j → 0 ≤ (-1) ^ j * ∑ p ∈ antidiagonal k, a p.1 * a p.2 ∧
      (-1) ^ j * ∑ p ∈ antidiagonal k, a p.1 * a p.2 ≤
        (-1) ^ j * ∑ p ∈ antidiagonal k, b p.1 * b p.2 ∧
      (1 < j → 0 < (-1) ^ j * ∑ p ∈ antidiagonal k, a p.1 * a p.2) := by
  constructor
  · rintro ho
    constructor <;> refine Finset.sum_eq_zero fun p hp ↦ ?_ <;>
    · have hp' := mem_antidiagonal.1 hp
      by_cases h₁ : p.1 = 0
      · simp [h₁, ha₀, hb₀]
      by_cases h₂ : p.2 = 0
      · simp [h₂, ha₀, hb₀]
      rcases Nat.even_or_odd p.1 with h₃ | h₃
      · have h₄ : Odd p.2 := by
          rcases Nat.even_or_odd p.2 with h₄ | h₄
          · exact absurd (hp' ▸ h₃.add h₄) (Nat.not_even_iff_odd.2 ho)
          · exact h₄
        simp [(h p.2 (by omega)).1 h₄]
      · simp [(h p.1 (by omega)).1 h₃]
  · rintro j rfl
    have key (p) (hp : p ∈ antidiagonal (2 * j)) : 0 ≤ (-1) ^ j * (a p.1 * a p.2) ∧
        (-1) ^ j * (a p.1 * a p.2) ≤ (-1) ^ j * (b p.1 * b p.2) ∧
        (p.1 ≠ 0 → p.2 ≠ 0 → Even p.1 → 0 < (-1) ^ j * (a p.1 * a p.2)) := by
      have hp' := mem_antidiagonal.1 hp
      by_cases h₁ : p.1 = 0
      · simp [h₁, ha₀, hb₀]
      by_cases h₂ : p.2 = 0
      · simp [h₂, ha₀, hb₀]
      rcases Nat.even_or_odd p.1 with h₃ | h₃
      · obtain ⟨c, hc⟩ := h₃.two_dvd
        obtain ⟨d, hd⟩ : 2 ∣ p.2 := by omega
        obtain ⟨e₁, e₂⟩ := (h p.1 (by omega)).2 c hc (by omega)
        obtain ⟨e₃, e₄⟩ := (h p.2 (by omega)).2 d hd (by omega)
        obtain rfl : j = c + d := by omega
        have e (x y : ℝ) : (-1 : ℝ) ^ (c + d) * (x * y) =
            ((-1) ^ (c + 1) * x) * ((-1) ^ (d + 1) * y) := by ring
        rw [e, e]
        have := mul_pos e₁ e₃
        exact ⟨this.le, mul_le_mul e₂.le e₄.le e₃.le (e₁.trans e₂).le, fun _ _ _ ↦ this⟩
      · have := (h p.1 (by omega)).1 h₃
        rw [this.1, this.2]
        simpa using fun _ _ ↦ h₃
    rw [mul_sum, mul_sum]
    refine ⟨sum_nonneg fun p hp ↦ (key p hp).1, sum_le_sum fun p hp ↦ (key p hp).2.1, fun hj ↦ ?_⟩
    refine sum_pos' (fun p hp ↦ (key p hp).1) ⟨(2, 2 * j - 2), mem_antidiagonal.2 (by omega), ?_⟩
    exact (key _ (mem_antidiagonal.2 (by omega))).2.2 two_ne_zero (by dsimp only; omega) even_two

theorem coeff_signs (hf : constantCoeff f = 1) (hfg : f * g = 1)
    (hD : ∀ k ≤ M, coeff k (eul g - g + g ^ 2 - X ^ 2) = 0) :
    ∀ k ≤ M, k ≠ 0 → (Odd k → coeff k g = 0 ∧ coeff k (X ^ 2 * f) = 0) ∧ ∀ j, k = 2 * j →
      0 < (-1) ^ (j + 1) * coeff k g ∧
        (-1) ^ (j + 1) * coeff k g < (-1) ^ (j + 1) * coeff k (X ^ 2 * f) := by
  let a (k : ℕ) : ℝ := coeff k (g - 1)
  let b (k : ℕ) : ℝ := coeff k (X ^ 2 * f)
  have hg : constantCoeff g = 1 := by
    have := congrArg constantCoeff hfg
    rwa [map_mul, hf, one_mul, map_one] at this
  have ha {k : ℕ} (hk : k ≠ 0) : a k = coeff k g := by
    change coeff k (g - 1) = _
    rw [map_sub, coeff_one, ite_eq_right hk, sub_zero]
  have ha₀ : a 0 = 0 := by simp [a, hg]
  have hb₀ : b 0 = 0 := by simp [b]
  have hX (k : ℕ) : coeff k (X ^ 2 : PowerSeries ℝ) = if k = 2 then 1 else 0 := coeff_X_pow k 2
  have e₁ (k : ℕ) (hk : k ≤ M) (h₀ : k ≠ 0) : (k + 1 : ℝ) * a k =
      (if k = 2 then 1 else 0) - ∑ p ∈ antidiagonal k, a p.1 * a p.2 := by
    have h₁ := hD k hk
    rw [show eul g - g + g ^ 2 - X ^ 2 = eul g + (g - 1) + (g - 1) * (g - 1) - X ^ 2 by ring,
      map_sub, map_add, map_add, coeff_eul, coeff_mul, hX, ← ha h₀] at h₁
    linear_combination h₁
  have e₂ (k : ℕ) (hk : k ≤ M) : (k - 1 : ℝ) * b k =
      (if k = 2 then 1 else 0) - ∑ p ∈ antidiagonal k, b p.1 * b p.2 := by
    have h₀ : eul f * g + f * eul g = 0 := by rw [← eul_mul, hfg, eul_one]
    have hX₂ : eul (X ^ 2) = 2 * X ^ 2 := by
      ext k
      rw [coeff_eul, two_mul, map_add, hX]
      split_ifs with h
      · subst h
        norm_num
      · simp
    have h₁ : eul (X ^ 2 * f) = X ^ 2 * f + X ^ 2 - (X ^ 2 * f) * (X ^ 2 * f) -
        (X ^ 2 * f ^ 2) * (eul g - g + g ^ 2 - X ^ 2) := by
      rw [eul_mul, hX₂]
      linear_combination X ^ 2 * f * h₀ + (X ^ 2 * (f * g + 1) - X ^ 2 * f - X ^ 2 * eul f) * hfg
    have h₂ := congrArg (coeff k) h₁
    rw [map_sub, map_sub, map_add, coeff_eul, coeff_mul_eq_zero hD hk, coeff_mul k (X ^ 2 * f),
      hX] at h₂
    linear_combination h₂
  suffices h : ∀ k ≤ M, k ≠ 0 → (Odd k → a k = 0 ∧ b k = 0) ∧ ∀ j, k = 2 * j → j ≠ 0 →
      0 < (-1) ^ (j + 1) * a k ∧ (-1) ^ (j + 1) * a k < (-1) ^ (j + 1) * b k from
    fun k hk h₀ ↦ by
      rw [← ha h₀]
      exact ⟨(h k hk h₀).1, fun j hj ↦ (h k hk h₀).2 j hj (by omega)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk h₀
  obtain ⟨h₁, h₂⟩ := sign_sq h₀ ha₀ hb₀ fun i hi ↦ by
    by_cases h : i = 0
    · subst h
      exact ⟨fun h ↦ absurd h (by simp), fun j hj hj' ↦ absurd hj (by omega)⟩
    · exact ih i hi (by omega) h
  constructor
  · intro ho
    have h₃ := e₁ k hk h₀
    have h₄ := e₂ k hk
    have hk₂ : k ≠ 2 := by rintro rfl; exact absurd ho (by decide)
    rw [(h₁ ho).1, ite_eq_right hk₂, sub_zero] at h₃
    rw [(h₁ ho).2, ite_eq_right hk₂, sub_zero] at h₄
    refine ⟨(mul_eq_zero.1 h₃).resolve_left (by positivity), ?_⟩
    by_cases hk₁ : k = 1
    · subst hk₁
      simp [b, coeff_X_pow_mul']
    · refine (mul_eq_zero.1 h₄).resolve_left (sub_ne_zero.2 ?_)
      exact_mod_cast hk₁
  · rintro j rfl hj
    obtain ⟨h₃, h₄, h₅⟩ := h₂ j rfl
    set A := ∑ p ∈ antidiagonal (2 * j), a p.1 * a p.2
    set B := ∑ p ∈ antidiagonal (2 * j), b p.1 * b p.2
    have h₆ := congrArg ((-1 : ℝ) ^ (j + 1) * ·) (e₁ _ hk h₀)
    have h₇ := congrArg ((-1 : ℝ) ^ (j + 1) * ·) (e₂ _ hk)
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
    have hδ : ∃ δ : ℝ, (-1 : ℝ) ^ (j + 1) * (if 2 * j = 2 then 1 else 0) = δ ∧
        0 < δ + (-1) ^ j * A := by
      refine ⟨_, rfl, ?_⟩
      by_cases h : j = 1
      · subst h
        norm_num at h₃ ⊢
        linarith
      · rw [ite_eq_right (by omega), mul_zero, zero_add]
        exact h₅ (by omega)
    obtain ⟨δ, hδ, hpos⟩ := hδ
    rw [mul_sub, hδ, pow_succ] at h₆ h₇
    push_cast at h₆ h₇
    rw [pow_succ]
    change _ = δ - (-1) ^ j * -1 * A at h₆
    change _ = δ - (-1) ^ j * -1 * B at h₇
    have hG : 0 < (-1 : ℝ) ^ j * -1 * a (2 * j) := by
      by_contra h
      nlinarith
    refine ⟨hG, ?_⟩
    by_contra h
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * j - 1) (sub_nonneg.2 (not_lt.1 h))
    nlinarith

end Signs

section Logarithm

/-- **Logarithmic derivatives**: `x F' = F W`. -/
def LogD (F W : PowerSeries ℝ) : Prop := eul F = F * W

variable {F G W W' : PowerSeries ℝ}

theorem LogD.mul (h : LogD F W) (h' : LogD G W') : LogD (F * G) (W + W') := by
  rw [LogD, eul_mul, h, h']
  ring

theorem LogD.inv (h : LogD F W) (hF : constantCoeff F ≠ 0) : LogD F⁻¹ (-W) := by
  have h₁ : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F hF
  have h₂ := congrArg eul h₁
  rw [eul_mul, eul_one, h] at h₂
  rw [LogD]
  linear_combination F⁻¹ * h₂ - (eul F⁻¹ + F⁻¹ * W) * h₁

theorem LogD.rescale (h : LogD F W) (r : ℝ) :
    LogD (PowerSeries.rescale r F) (PowerSeries.rescale r W) := by
  rw [LogD, eul_rescale, h, map_mul]

theorem LogD.prod {ι : Type} (s : Finset ι) {F W : ι → PowerSeries ℝ} (h : ∀ i, LogD (F i) (W i)) :
    LogD (∏ i ∈ s, F i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LogD, eul_one]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i).mul ih

/-- The first nonzero coefficient. -/
theorem LogD.coeff_eq (h : LogD F W) (hF : constantCoeff F = 1) {N : ℕ}
    (hW : ∀ k < N, coeff k W = 0) : N * coeff N F = coeff N W := by
  rw [← coeff_eul, h, coeff_mul, Finset.sum_eq_single (0, N)]
  · rw [coeff_zero_eq_constantCoeff_apply, hF, one_mul]
  · rintro ⟨a, b⟩ hp hne
    have hp' := mem_antidiagonal.1 hp
    dsimp only at hp' ⊢
    have hb : b < N := by
      rcases Nat.lt_or_ge b N with h | h
      · exact h
      · exact absurd (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) hne
    rw [hW b hb, mul_zero]
  · exact fun h ↦ absurd (mem_antidiagonal.2 (zero_add _)) h

/-- Alternating sums of powers of the numbers of elements of subsets. -/
theorem sum_card_pow (N k : ℕ) (hk : k ≤ N) : ∑ S : Finset (Fin N), (-1 : ℝ) ^ #S * (#S : ℝ) ^ k =
    if k = N then (-1 : ℝ) ^ N * N.factorial else 0 := by
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin N)))
    (fun j ↦ (-1 : ℝ) ^ j * (j : ℝ) ^ k)
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [h]
  have h₁ := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun r : ℝ ↦ r ^ k) N 0
  have h₂ : ∑ m ∈ range (N + 1), N.choose m • ((-1 : ℝ) ^ m * (m : ℝ) ^ k) =
      (-1) ^ N * Δ_[(1 : ℝ)]^[N] (fun r : ℝ ↦ r ^ k) 0 := by
    rw [h₁, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have h₃ : (-1 : ℝ) ^ N * (-1) ^ (N - m) = (-1) ^ m := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm'
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
      simp
    rw [← h₃, nsmul_eq_mul, zsmul_eq_mul, zero_add, nsmul_one]
    push_cast
    ring
  rw [h₂]
  split_ifs with hk'
  · subst hk'
    rw [fwdDiff_iter_eq_factorial]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hk hk')]
    simp

/-- The alternating product of the series `f(|S| x)`. -/
def altProd (f : PowerSeries ℝ) (N : ℕ) : PowerSeries ℝ :=
  (∏ S : Finset (Fin N) with Even #S, PowerSeries.rescale (#S : ℝ) f) *
    (∏ S : Finset (Fin N) with ¬Even #S, PowerSeries.rescale (#S : ℝ) f)⁻¹

/-- **The top coefficient of the alternating product.** -/
theorem coeff_altProd_ne_zero {f : PowerSeries ℝ} {N : ℕ} (hN : N ≠ 0) (hN' : Even N)
    (hf : constantCoeff f = 1)
    (h : ∀ m ≤ N, coeff m (f ^ (m + 1))⁻¹ = if Even m then 1 else 0) :
    coeff N (altProd f N) ≠ 0 := by
  let g := f⁻¹
  have hfg : f * g = 1 := PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)
  have hg : constantCoeff g = 1 := by
    have := congrArg constantCoeff hfg
    rwa [map_mul, hf, one_mul, map_one] at this
  have hD := coeff_ode hg fun m hm ↦ by
    rw [← h m hm, (PowerSeries.eq_inv_iff_mul_eq_one (φ := g ^ (m + 1)) (ψ := f ^ (m + 1))
      (by simp [hf])).2 (by
      rw [← mul_pow, mul_comm, hfg, one_pow])]
  let u := eul g * f
  have hu {k : ℕ} (hk : k ≤ N) (h₀ : k ≠ 0) : coeff k u = coeff k (X ^ 2 * f) - coeff k g := by
    have h₁ : u = 1 - g + X ^ 2 * f + f * (eul g - g + g ^ 2 - X ^ 2) := by
      change eul g * f = _
      linear_combination (1 - g) * hfg
    rw [h₁, map_add, map_add, map_sub, coeff_mul_eq_zero hD hk, coeff_one, ite_eq_right h₀]
    ring
  have huN : coeff N u ≠ 0 := by
    obtain ⟨j, hj⟩ := hN'.two_dvd
    have h₁ := ((coeff_signs hf hfg hD N le_rfl hN).2 j hj).2
    rw [hu le_rfl hN]
    intro h₂
    rw [sub_eq_zero.1 h₂] at h₁
    exact lt_irrefl _ h₁
  have hL : LogD f (-u) := by
    have h₀ : eul f * g + f * eul g = 0 := by rw [← eul_mul, hfg, eul_one]
    change eul f = f * -(eul g * f)
    linear_combination f * h₀ - eul f * hfg
  have hc (r : ℝ) : constantCoeff (PowerSeries.rescale r f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hf]
  have hP (s : Finset (Finset (Fin N))) :
      constantCoeff (∏ S ∈ s, PowerSeries.rescale (#S : ℝ) f) = 1 := by
    rw [map_prod]
    exact prod_eq_one fun S _ ↦ hc _
  obtain ⟨W, hWdef, hW⟩ : ∃ W, W = _ ∧ LogD (altProd f N) W := ⟨_, rfl,
    (LogD.prod (univ.filter fun S : Finset (Fin N) ↦ Even #S)
    fun S ↦ hL.rescale (#S : ℝ)).mul ((LogD.prod (univ.filter fun S : Finset (Fin N) ↦ ¬Even #S)
      fun S ↦ hL.rescale (#S : ℝ)).inv (by rw [hP]; exact one_ne_zero))⟩
  have hWk (k : ℕ) : coeff k W =
      -coeff k u * ∑ S : Finset (Fin N), (-1 : ℝ) ^ #S * (#S : ℝ) ^ k := by
    rw [hWdef, map_add, map_neg, map_sum, map_sum, ← sum_filter_add_sum_filter_not univ
      (fun S : Finset (Fin N) ↦ Even #S), mul_add, mul_sum, mul_sum, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun S hS ↦ ?_
    · rw [coeff_rescale, map_neg, (mem_filter.1 hS).2.neg_one_pow]
      ring
    · rw [coeff_rescale, map_neg, (Nat.not_even_iff_odd.1 (mem_filter.1 hS).2).neg_one_pow]
      ring
  have h₁ := LogD.coeff_eq (F := altProd f N) hW (by
    rw [altProd, map_mul, hP, constantCoeff_inv, hP, inv_one, one_mul]) (N := N) fun k hk ↦ by
      rw [hWk, sum_card_pow N k hk.le, ite_eq_right hk.ne, mul_zero]
  rw [hWk, sum_card_pow N N le_rfl, ite_eq_left rfl] at h₁
  intro h₂
  rw [h₂, mul_zero] at h₁
  have h₃ : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  exact mul_ne_zero (neg_ne_zero.2 huN) (mul_ne_zero (pow_ne_zero _ (by norm_num)) h₃) h₁.symm

end Logarithm

end TopComb.IndexClasses
