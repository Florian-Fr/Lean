module

public import TopComb.FramedManifolds.Signature
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

/-!
# The index of forms that are invariant under `ℤ/3 × ℤ/q`

Let `q = 6 j - 1` and let vectors `v_g`, `g ∈ ℤ/3 × ℤ/q`, of a real vector space of dimension
at most `2 (q - 1)` satisfy `β(v_g, v_h) = F(h - g)` for a bilinear form `β`. Let `F` be an even
function whose sums over the two factors vanish, with `F(m, n) = 0` for `n ≠ 0, ±1` and
`F(1, -1) = 0`. These conditions determine `F` up to the factor `F(1, 1)`. If `F(1, 1) ≠ 0`, then
the index of `β` is `± 8 j`, with the sign of `F(1, 1)`
(`TopComb.BrieskornFibres.quadIndex_eq_of_cyclic`).

For the proof the form is diagonalized by the characters `(m, n) ↦ e^{2πi (m/3 + b n/q)}`: on the
plane of the character `b`, `0 < b < q`, it has the sign of
`- F(1, 1) cos (π (1/3 + b/q))` (`TopComb.BrieskornFibres.charSum_eq`). This is the count of signs
of E. Brieskorn for the exponents `(3, q, 2, …, 2)`.
-/

noncomputable section

open Module Finset TopComb.FramedManifolds

open scoped Real ComplexConjugate

namespace TopComb.BrieskornFibres

variable {q : ℕ} [NeZero q]

/-- **The character** `(m, n) ↦ e^{2πi (m/3 + b n/q)}` of `ℤ/3 × ℤ/q`. -/
def cyclicChar (b : ZMod q) (g : ZMod 3 × ZMod q) : ℂ :=
  ZMod.stdAddChar g.1 * ZMod.stdAddChar (g.2 * b)

theorem cyclicChar_add (b : ZMod q) (g h : ZMod 3 × ZMod q) :
    cyclicChar b (g + h) = cyclicChar b g * cyclicChar b h := by
  rw [cyclicChar, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem conj_stdAddChar {N : ℕ} [NeZero N] (m : ZMod N) :
    conj (ZMod.stdAddChar m) = ZMod.stdAddChar (-m) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem conj_cyclicChar (b : ZMod q) (g : ZMod 3 × ZMod q) :
    conj (cyclicChar b g) = cyclicChar b (-g) := by
  rw [cyclicChar, map_mul, conj_stdAddChar, conj_stdAddChar, cyclicChar, Prod.fst_neg, Prod.snd_neg,
    neg_mul]

/-- The sums of the products of two characters. -/
theorem sum_stdAddChar_mul (c : ZMod 3) (d : ZMod q) :
    ∑ g : ZMod 3 × ZMod q, (ZMod.stdAddChar (g.1 * c) * ZMod.stdAddChar (g.2 * d) : ℂ) =
      (if c = 0 then 3 else 0) * (if d = 0 then (q : ℂ) else 0) := by
  have h₁ := AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar 3)
  have h₂ := AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h₁ h₂
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, h₁, h₂]
  push_cast
  rfl

theorem sum_cyclicChar_mul (b b' : ZMod q) :
    ∑ g, cyclicChar b g * cyclicChar b' g = 0 := by
  refine (Finset.sum_congr rfl fun g _ => ?_).trans ((sum_stdAddChar_mul 2 (b + b')).trans ?_)
  · rw [mul_add, AddChar.map_add_eq_mul, mul_two, AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  · rw [ite_eq_right (by decide), zero_mul]

theorem sum_conj_cyclicChar_mul (b b' : ZMod q) :
    ∑ g, conj (cyclicChar b g) * cyclicChar b' g = if b = b' then (3 * q : ℂ) else 0 := by
  refine (Finset.sum_congr rfl fun g _ => ?_).trans ((sum_stdAddChar_mul 0 (b' - b)).trans ?_)
  · rw [conj_cyclicChar, cyclicChar, cyclicChar, mul_mul_mul_comm, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, Prod.fst_neg, neg_add_cancel, mul_zero, Prod.snd_neg, mul_sub,
      neg_mul, neg_add_eq_sub]
  · rw [ite_eq_left rfl]
    by_cases h : b = b'
    · rw [ite_eq_left (sub_eq_zero.2 h.symm), ite_eq_left h]
    · rw [ite_eq_right (sub_ne_zero.2 (Ne.symm h)), ite_eq_right h, mul_zero]

/-- The real function on `ℤ/3 × ℤ/q` with the coefficients `z`. -/
def charComb (z : ZMod q → ℂ) (g : ZMod 3 × ZMod q) : ℝ := (∑ b, z b * cyclicChar b g).re

/-- **The correlation of a real combination of characters with its translates.** -/
theorem sum_charComb_mul (z : ZMod q → ℂ) (d : ZMod 3 × ZMod q) :
    ∑ g, charComb z g * charComb z (g + d) =
      3 * q / 2 * ∑ b, Complex.normSq (z b) * (cyclicChar b d).re := by
  let A : ZMod 3 × ZMod q → ℂ := fun g => ∑ b, z b * cyclicChar b g
  have h₁ : ∑ g, A g * A (g + d) = 0 := by
    have h (g) : A g * A (g + d) = ∑ b, ∑ b', z b * z b' * cyclicChar b' d *
        (cyclicChar b g * cyclicChar b' g) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [cyclicChar_add]
      ring
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [← Finset.mul_sum, sum_cyclicChar_mul, mul_zero]
  have h₂ : ∑ g, conj (A g) * A (g + d) =
      3 * q * ∑ b, (Complex.normSq (z b) : ℂ) * cyclicChar b d := by
    have h (g) : conj (A g) * A (g + d) = ∑ b, ∑ b', conj (z b) * z b' * cyclicChar b' d *
        (conj (cyclicChar b g) * cyclicChar b' g) := by
      change conj (∑ b, z b * cyclicChar b g) * _ = _
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [cyclicChar_add, map_mul]
      ring
    simp_rw [h]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_conj_cyclicChar_mul]
    rw [Finset.sum_eq_single b (fun b' _ hb => by rw [ite_eq_right (Ne.symm hb), mul_zero])
      fun h => absurd (mem_univ _) h, ite_eq_left rfl, Complex.normSq_eq_conj_mul_self]
    ring
  have h₃ (x y : ℂ) : x.re * y.re = ((x * y).re + (conj x * y).re) / 2 := by
    rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h₄ : ∑ g, charComb z g * charComb z (g + d) =
      ((∑ g, A g * A (g + d)).re + (∑ g, conj (A g) * A (g + d)).re) / 2 := by
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun g _ => h₃ _ _
  have h₅ : (3 * (q : ℂ) * ∑ b, (Complex.normSq (z b) : ℂ) * cyclicChar b d).re =
      3 * q * ∑ b, Complex.normSq (z b) * (cyclicChar b d).re := by
    rw [show (3 * (q : ℂ)) = ((3 * q : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_sum]
    simp_rw [Complex.re_ofReal_mul]
  rw [h₄, h₁, h₂, h₅, Complex.zero_re, zero_add]
  ring

/-- **The conditions on the values of an invariant form** on the translates of a vector: `F` is
even, its sums over the two factors vanish, and it vanishes at `(m, n)` for `n ≠ 0, ±1` and
at `(1, -1)`. -/
structure IsCyclicPairing (F : ZMod 3 × ZMod q → ℝ) : Prop where
  map_neg : ∀ g, F (-g) = F g
  sum_left : ∀ n, ∑ m, F (m, n) = 0
  sum_right : ∀ m, ∑ n, F (m, n) = 0
  eq_zero : ∀ m n, n ≠ 0 → n ≠ 1 → n ≠ -1 → F (m, n) = 0
  eq_zero' : F (1, -1) = 0

theorem sum_zmod_three (f : ZMod 3 → ℝ) : ∑ m, f m = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

namespace IsCyclicPairing

variable {F : ZMod 3 × ZMod q → ℝ} (h : IsCyclicPairing F)

include h

/-- The sum over the second factor has three terms. -/
theorem sum_snd (hq : 5 ≤ q) (f : ZMod q → ℝ) (m : ZMod 3) :
    ∑ n, F (m, n) * f n = F (m, 0) * f 0 + F (m, 1) * f 1 + F (m, -1) * f (-1) := by
  have h1 : (1 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd one_pos h; omega
  have h2 : (1 : ZMod q) ≠ -1 := fun h => by
    have h' : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd two_pos h'
    omega
  have h3 : ∑ n ∈ ({0, 1, -1} : Finset (ZMod q)), F (m, n) * f n = ∑ n, F (m, n) * f n :=
    Finset.sum_subset (Finset.subset_univ _) fun n _ hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [h.eq_zero m n hn.1 hn.2.1 hn.2.2, zero_mul]
  rw [← h3, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simpa using h2
  · simpa using ⟨h1.symm, h1⟩

theorem values (hq : 5 ≤ q) :
    F (0, 0) = 2 * F (1, 1) ∧ F (1, 0) = -F (1, 1) ∧ F (2, 0) = -F (1, 1) ∧
      F (0, 1) = -F (1, 1) ∧ F (0, -1) = -F (1, 1) ∧ F (2, -1) = F (1, 1) ∧ F (2, 1) = 0 := by
  have e₁ : F (2, -1) = F (1, 1) := h.map_neg (1, 1)
  have e₂ : F (2, 1) = 0 := by
    have := h.map_neg (1, -1)
    rwa [h.eq_zero', Prod.neg_mk, neg_neg] at this
  have e₃ : F (0, -1) = F (0, 1) := by simpa using h.map_neg (0, 1)
  have e₄ : F (2, 0) = F (1, 0) := by
    have := h.map_neg (1, 0)
    rwa [Prod.neg_mk, neg_zero] at this
  have s₁ := h.sum_left 1
  have s₂ := h.sum_left 0
  rw [sum_zmod_three] at s₁ s₂
  have s₃ := h.sum_snd hq 1 1
  simp only [Pi.one_apply, mul_one] at s₃
  rw [h.sum_right, h.eq_zero'] at s₃
  refine ⟨?_, ?_, ?_, ?_, ?_, e₁, e₂⟩ <;> linarith

theorem eq_zero_of_apply_one_one (hq : 5 ≤ q) (h0 : F (1, 1) = 0) : F = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.values hq
  rw [h0] at h1 h2 h3 h4 h5 h6
  refine funext fun ⟨m, n⟩ => ?_
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by revert m; decide
  by_cases hn : n = 0 ∨ n = 1 ∨ n = -1
  · rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;>
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h.eq_zero']
  · push Not at hn
    exact h.eq_zero m n hn.1 hn.2.1 hn.2.2

/-- **The value of the form on the plane of a character**, up to a positive factor. -/
theorem charSum_eq (hq : 5 ≤ q) (b : ZMod q) :
    ∑ d, F d * (cyclicChar b d).re = -8 * F (1, 1) * (Real.sin (π / 3) *
      Real.sin (π * b.val / q)) * Real.cos (π * (1 / 3 + b.val / q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.values hq
  let A : ℝ := 2 * π / 3
  let B : ℝ := 2 * π * b.val / q
  have hexp (x : ℝ) : (Complex.exp (x * Complex.I)).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
  have hA : (ZMod.stdAddChar (1 : ZMod 3) : ℂ) = Complex.exp (A * Complex.I) := by
    have := ZMod.stdAddChar_coe (N := 3) 1
    push_cast at this
    rw [this]
    congr 1
    simp only [A]
    push_cast
    ring
  have hB : (ZMod.stdAddChar b : ℂ) = Complex.exp (B * Complex.I) := by
    have h := ZMod.stdAddChar_coe (N := q) b.val
    rw [show (((b.val : ℕ) : ℤ) : ZMod q) = b by push_cast; exact ZMod.natCast_zmod_val b] at h
    rw [h]
    congr 1
    simp only [B]
    push_cast
    ring
  have c1 : (cyclicChar b (1, 0)).re = Real.cos A := by
    rw [cyclicChar, zero_mul, AddChar.map_zero_eq_one, mul_one, hA, hexp]
  have c2 : (cyclicChar b (0, 1)).re = Real.cos B := by
    rw [cyclicChar, one_mul, AddChar.map_zero_eq_one, one_mul, hB, hexp]
  have c3 : (cyclicChar b (1, 1)).re = Real.cos (A + B) := by
    rw [cyclicChar, one_mul, hA, hB, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hexp]
  have c0 : (cyclicChar b (0, 0)).re = 1 := by
    rw [cyclicChar, zero_mul, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, one_mul,
      Complex.one_re]
  have c4 : (cyclicChar b (2, 0)).re = Real.cos A := by
    rw [← c1, ← Complex.conj_re, conj_cyclicChar]
    congr 2
    exact Prod.ext (show (-2 : ZMod 3) = 1 by decide) (by simp)
  have c5 : (cyclicChar b (0, -1)).re = Real.cos B := by
    rw [← c2, ← Complex.conj_re, conj_cyclicChar]
    congr 2
    exact Prod.ext neg_zero (by simp)
  have c6 : (cyclicChar b (2, -1)).re = Real.cos (A + B) := by
    rw [← c3, ← Complex.conj_re, conj_cyclicChar]
    congr 2
    exact Prod.ext (show (-2 : ZMod 3) = 1 by decide) (by simp)
  rw [Fintype.sum_prod_type, sum_zmod_three]
  simp_rw [h.sum_snd hq fun n => (cyclicChar b (_, n)).re]
  rw [h1, h2, h3, h4, h5, h6, h7, h.eq_zero', c0, c1, c2, c3, c4, c5, c6]
  have e₁ : π * (1 / 3 + b.val / q) = A / 2 + B / 2 := by simp only [A, B]; ring
  have e₂ : π / 3 = A / 2 := by simp only [A]; ring
  have e₃ : π * b.val / q = B / 2 := by simp only [B]; ring
  rw [e₁, e₂, e₃, Real.cos_add, Real.cos_add]
  have sA : Real.sin A = 2 * Real.sin (A / 2) * Real.cos (A / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ A two_ne_zero]
  have sB : Real.sin B = 2 * Real.sin (B / 2) * Real.cos (B / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ B two_ne_zero]
  have cA : Real.cos A = 1 - 2 * Real.sin (A / 2) ^ 2 := by
    have := Real.cos_two_mul' (A / 2)
    rw [mul_div_cancel₀ A two_ne_zero] at this
    linarith [Real.sin_sq_add_cos_sq (A / 2)]
  have cB : Real.cos B = 1 - 2 * Real.sin (B / 2) ^ 2 := by
    have := Real.cos_two_mul' (B / 2)
    rw [mul_div_cancel₀ B two_ne_zero] at this
    linarith [Real.sin_sq_add_cos_sq (B / 2)]
  rw [sA, sB, cA, cB]
  ring

end IsCyclicPairing

/-- The sign of the form on the plane of the character `b`. -/
theorem sign_charSum {j : ℕ} (hq : q + 1 = 6 * j) {F : ZMod 3 × ZMod q → ℝ}
    (h : IsCyclicPairing F) (hpos : 0 < F (1, 1)) {b : ZMod q} (hb : b ≠ 0) :
    (b.val < j → ∑ d, F d * (cyclicChar b d).re < 0) ∧
      (j ≤ b.val → 0 < ∑ d, F d * (cyclicChar b d).re) := by
  have hπ := Real.pi_pos
  have hj : 1 ≤ j := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hb0 : (0 : ℝ) < b.val := Nat.cast_pos.2
    (Nat.pos_of_ne_zero fun h => hb ((ZMod.val_eq_zero b).1 h))
  have hbq : (b.val : ℝ) < q := Nat.cast_lt.2 (ZMod.val_lt b)
  have hr1 : (b.val : ℝ) / q < 1 := (div_lt_one hq0).2 hbq
  have hr0 : (0 : ℝ) < b.val / q := div_pos hb0 hq0
  have hsin : 0 < Real.sin (π / 3) * Real.sin (π * b.val / q) := by
    refine mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [mul_div_assoc]
    nlinarith
  have hqj : (q : ℝ) + 1 = 6 * j := by exact_mod_cast hq
  rw [h.charSum_eq (by omega)]
  constructor
  · intro hlt
    have h1 : ((b.val : ℝ) + 1) ≤ j := by exact_mod_cast hlt
    have h2 : (b.val : ℝ) / q < 1 / 6 := by
      rw [div_lt_iff₀ hq0]
      linarith
    have hc : 0 < Real.cos (π * (1 / 3 + b.val / q)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have := mul_pos (mul_pos hpos hsin) hc
    linarith
  · intro hle
    have h1 : (j : ℝ) ≤ b.val := by exact_mod_cast hle
    have h2 : 1 / 6 < (b.val : ℝ) / q := by
      rw [lt_div_iff₀ hq0]
      linarith
    have hc : Real.cos (π * (1 / 3 + b.val / q)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    have := mul_pos (mul_pos hpos hsin) (neg_pos.2 hc)
    linarith

/-- The number of the planes with a positive sign minus that of the planes with a negative
sign. -/
theorem sum_sign_eq {j : ℕ} (hq : q + 1 = 6 * j) (w : {b : ZMod q // b ≠ 0} → ℝ)
    (h₁ : ∀ b, b.1.val < j → w b < 0) (h₂ : ∀ b, j ≤ b.1.val → 0 < w b) :
    ∑ b, (SignType.sign (w b) : ℤ) = 4 * j := by
  classical
  let s : ℕ → ℤ := fun i => if i < j then -1 else 1
  have e₁ : ∑ b, (SignType.sign (w b) : ℤ) = ∑ b : {b : ZMod q // b ≠ 0}, s b.1.val :=
    Finset.sum_congr rfl fun b _ => by
      by_cases hb : b.1.val < j
      · rw [sign_neg (h₁ b hb)]
        exact (ite_eq_left hb).symm
      · rw [sign_pos (h₂ b (not_lt.1 hb))]
        exact (ite_eq_right hb).symm
  have e₂ : ∑ b : {b : ZMod q // b ≠ 0}, s b.1.val = ∑ i ∈ Finset.Ico 1 q, s i := by
    refine Finset.sum_bij (fun b _ => b.1.val) (fun b _ => ?_) (fun b _ b' _ h => ?_)
      (fun i hi => ?_) fun _ _ => rfl
    · rw [Finset.mem_Ico]
      exact ⟨Nat.pos_of_ne_zero fun h => b.2 ((ZMod.val_eq_zero _).1 h), ZMod.val_lt _⟩
    · exact Subtype.ext (ZMod.val_injective q h)
    · rw [Finset.mem_Ico] at hi
      refine ⟨⟨(i : ZMod q), fun h => ?_⟩, mem_univ _, ZMod.val_natCast_of_lt hi.2⟩
      have := ZMod.val_natCast_of_lt hi.2
      rw [h, ZMod.val_zero] at this
      omega
  have e₃ : ∑ i ∈ Finset.Ico 1 j, s i = ∑ i ∈ Finset.Ico 1 j, (-1 : ℤ) :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_Ico.1 hi).2
  have e₄ : ∑ i ∈ Finset.Ico j q, s i = ∑ i ∈ Finset.Ico j q, (1 : ℤ) :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hi).1)
  rw [e₁, e₂, ← Finset.sum_Ico_consecutive s (show 1 ≤ j by omega) (show j ≤ q by omega), e₃, e₄,
    Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico]
  simp only [smul_neg, nsmul_eq_mul, mul_one]
  omega

section Form

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The vector with the coefficients `z` in the planes of the characters. -/
def charVector (v : ZMod 3 × ZMod q → V) : ({b : ZMod q // b ≠ 0} → ℂ) →ₗ[ℝ] V where
  toFun z := ∑ g, (∑ b, z b * cyclicChar b.1 g).re • v g
  map_add' z z' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← add_smul, ← Complex.add_re, ← Finset.sum_add_distrib]
    simp_rw [Pi.add_apply, add_mul]
  map_smul' c z := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_smul, ← Complex.re_ofReal_mul, Finset.mul_sum]
    simp_rw [Pi.smul_apply, Complex.real_smul, mul_assoc]

/-- **The form in the coordinates of the characters** is diagonal. -/
theorem form_charVector {β : LinearMap.BilinForm ℝ V} {v : ZMod 3 × ZMod q → V}
    {F : ZMod 3 × ZMod q → ℝ} (hF : ∀ g g', β (v g) (v g') = F (g' - g))
    (z : {b : ZMod q // b ≠ 0} → ℂ) :
    β (charVector v z) (charVector v z) =
      ∑ b, 3 * q / 2 * (∑ d, F d * (cyclicChar b.1 d).re) * Complex.normSq (z b) := by
  let z' : ZMod q → ℂ := fun b => if h : b ≠ 0 then z ⟨b, h⟩ else 0
  have hz (b : {b : ZMod q // b ≠ 0}) : z' b.1 = z b := dite_eq_left b.2
  have hz0 : z' 0 = 0 := dite_eq_right (not_not.2 rfl)
  have hext {M : Type} [AddCommMonoid M] (f : ZMod q → M) (hf : f 0 = 0) :
      ∑ b : {b : ZMod q // b ≠ 0}, f b.1 = ∑ b, f b := by
    rw [← Finset.sum_subtype (univ.filter fun b : ZMod q => b ≠ 0) (by simp) f]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
    rw [Finset.mem_filter, not_and, not_not] at hb
    rw [hb (mem_univ _), hf]
  have h₁ : charVector v z = ∑ g, charComb z' g • v g := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [charComb, ← hext (fun b => z' b * cyclicChar b g) (by rw [hz0, zero_mul])]
    simp_rw [hz]
  have h₂ : β (charVector v z) (charVector v z) =
      ∑ g, ∑ g', charComb z' g * charComb z' g' * F (g' - g) := by
    rw [h₁]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hF,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => by ring
  have h₃ : ∑ g, ∑ g', charComb z' g * charComb z' g' * F (g' - g) =
      ∑ d, F d * ∑ g, charComb z' g * charComb z' (g + d) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun d g => F d * _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine (Fintype.sum_equiv (Equiv.addLeft g) _ _ fun d => ?_).symm
    rw [Equiv.coe_addLeft, add_sub_cancel_left]
    ring
  rw [h₂, h₃]
  simp_rw [sum_charComb_mul]
  have h₄ := hext (fun b => 3 * q / 2 * (∑ d, F d * (cyclicChar b d).re) * Complex.normSq (z' b))
    (by rw [hz0, map_zero, mul_zero])
  simp_rw [hz] at h₄
  rw [h₄]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

/-- **The index of the diagonal form** `∑ w_b |z_b|²` on a power of `ℂ`. -/
theorem quadIndex_eq_two_mul_sum {κ : Type} [Fintype κ] (w : κ → ℝ) (Q : QuadraticForm ℝ (κ → ℂ))
    (hQ : ∀ z, Q z = ∑ b, w b * Complex.normSq (z b)) :
    quadIndex Q = 2 * ∑ b, (SignType.sign (w b) : ℤ) := by
  let e : (κ → ℂ) ≃ₗ[ℝ] (κ × Fin 2 → ℝ) :=
    (LinearEquiv.piCongrRight fun _ => Complex.basisOneI.equivFun).trans
      (LinearEquiv.curry ℝ ℝ κ (Fin 2)).symm
  have h₁ : quadIndex Q =
      quadIndex (QuadraticMap.weightedSumSquares ℝ fun p : κ × Fin 2 => w p.1) := by
    refine quadIndex_eq_of_linearEquiv e fun z => ?_
    rw [QuadraticMap.weightedSumSquares_apply, Fintype.sum_prod_type, hQ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two, Complex.normSq_apply, mul_add]
    rfl
  rw [h₁, quadIndex_weightedSumSquares, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_two, two_mul]

/-- **The index of an invariant form.** Let `q = 6 j - 1`, let `V` be a real vector space of
dimension at most `2 (q - 1)` and `v_g ∈ V`, `g ∈ ℤ/3 × ℤ/q`, vectors with `β(v_g, v_h) = F(h - g)`
where `F` satisfies `TopComb.BrieskornFibres.IsCyclicPairing`. If `F(1, 1) > 0`, then the index of
`β` is `8 j`. -/
theorem quadIndex_eq_of_cyclic {j : ℕ} (hq : q + 1 = 6 * j) [FiniteDimensional ℝ V]
    (hV : finrank ℝ V ≤ 2 * (q - 1)) {β : LinearMap.BilinForm ℝ V} {v : ZMod 3 × ZMod q → V}
    {F : ZMod 3 × ZMod q → ℝ} (hF : ∀ g g', β (v g) (v g') = F (g' - g)) (h : IsCyclicPairing F)
    (hpos : 0 < F (1, 1)) : quadIndex (LinearMap.BilinMap.toQuadraticMap β) = 8 * j := by
  let w : {b : ZMod q // b ≠ 0} → ℝ := fun b => 3 * q / 2 * ∑ d, F d * (cyclicChar b.1 d).re
  have hq0 : (0 : ℝ) < 3 * q / 2 := by
    have : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
    positivity
  have hw₁ : ∀ b, b.1.val < j → w b < 0 := fun b hb =>
    mul_neg_of_pos_of_neg hq0 ((sign_charSum hq h hpos b.2).1 hb)
  have hw₂ : ∀ b, j ≤ b.1.val → 0 < w b := fun b hb =>
    mul_pos hq0 ((sign_charSum hq h hpos b.2).2 hb)
  have hw₀ (b) : w b ≠ 0 := by
    by_cases hb : b.1.val < j
    · exact (hw₁ b hb).ne
    · exact (hw₂ b (not_lt.1 hb)).ne'
  have hpolar (z z' : {b : ZMod q // b ≠ 0} → ℂ) :
      β (charVector v z) (charVector v z') + β (charVector v z') (charVector v z) =
        ∑ b, w b * (2 * (conj (z b) * z' b).re) := by
    have h₁ := form_charVector hF (z + z')
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      form_charVector hF z, form_charVector hF z'] at h₁
    have h₂ : ∑ b, 3 * q / 2 * (∑ d, F d * (cyclicChar b.1 d).re) *
        Complex.normSq ((z + z') b) = ∑ b, w b * Complex.normSq (z b) +
          ∑ b, w b * Complex.normSq (z' b) + ∑ b, w b * (2 * (conj (z b) * z' b).re) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Pi.add_apply, Complex.normSq_add, Complex.mul_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h₂] at h₁
    linarith
  have hinj : Function.Injective (charVector v) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => funext fun b => ?_
    have h₁ := hpolar z (Pi.single b (z b))
    rw [hz, map_zero, map_zero, LinearMap.zero_apply, add_zero,
      Finset.sum_eq_single b (fun b' _ hb => by
        rw [Pi.single_eq_of_ne hb, mul_zero, Complex.zero_re, mul_zero, mul_zero])
      (fun h => absurd (mem_univ b) h), Pi.single_eq_same, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, eq_comm] at h₁
    exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_left
      (hw₀ b))).resolve_left two_ne_zero)
  have hcard : Fintype.card {b : ZMod q // b ≠ 0} = q - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
  have hdim : finrank ℝ ({b : ZMod q // b ≠ 0} → ℂ) = 2 * (q - 1) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
      hcard, smul_eq_mul, mul_comm]
  have hd : finrank ℝ ({b : ZMod q // b ≠ 0} → ℂ) = finrank ℝ V :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) (hdim ▸ hV)
  let e := LinearEquiv.ofInjectiveOfFinrankEq (charVector v) hinj hd
  have h₁ := quadIndex_eq_of_linearEquiv (Q := (LinearMap.BilinMap.toQuadraticMap β).comp
    (charVector v)) (Q' := LinearMap.BilinMap.toQuadraticMap β) e fun _ => rfl
  rw [← h₁, quadIndex_eq_two_mul_sum w _ fun z => form_charVector hF z, sum_sign_eq hq w hw₁ hw₂]
  ring

end Form

end TopComb.BrieskornFibres
