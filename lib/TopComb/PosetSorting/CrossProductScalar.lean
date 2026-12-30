module

public import TopComb.PosetSorting.GapForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar bounds for the cross-product ratios

The test vector `(q,p)` in the mixed inequality yields Favard's lower bound.
A bound on either square, or a bound on the product of the two outer counts,
gives the two quantitative improvements in Chan–Pak–Panova, §2.3.
-/

@[expose] public section
noncomputable section

namespace TopComb.PosetSorting.GapForm

variable {a b c p q r : ℝ}

/-- The mixed inequality implies Favard's bound on the cross product. -/
theorem half (h : GapForm a b c p q r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpq : 0 < p*q) : c*r ≤ 2*(p*q) := by
  apply le_of_mul_le_mul_right _ hpq
  linarith only [h.mixed q p, mul_nonneg (mul_nonneg ha (sq_nonneg q)) hc,
    mul_nonneg (mul_nonneg hb (sq_nonneg p)) hc]

/-- A ratio bound on either of the two sides suffices, even if the opposite
outer count vanishes. -/
theorem oneSide (h : GapForm a b c p q r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpq : 0 < p*q) {D : ℝ} (hd : 0 < D)
    (hD : p^2 ≤ D*(c*a) ∨ q^2 ≤ D*(c*b)) :
    (1/2 + 1/(8*D))*c*r ≤ p*q := by
  have hdiag : (p*q)^2 ≤ D*((a*q^2+b*p^2)*c) := by
    rcases hD with hA | hB
    · linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg q),
        mul_nonneg (mul_nonneg (mul_nonneg hd.le hb) (sq_nonneg p)) hc]
    · linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg p),
        mul_nonneg (mul_nonneg (mul_nonneg hd.le ha) (sq_nonneg q)) hc]
  have hcross : p*q + 2*D*c*r ≤ 4*D*(p*q) := by
    apply le_of_mul_le_mul_right _ hpq
    linarith only [hdiag, mul_le_mul_of_nonneg_left (h.mixed q p) hd.le]
  field_simp
  linarith only [hcross, h.half ha hb hc hpq]

/-- When both outer counts are positive, combine their joint bound with
the arithmetic-geometric mean inequality. -/
theorem twoSides (h : GapForm a b c p q r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpq : 0 < p*q) {M : ℝ} (hm : 0 < M) (hM : r^2 ≤ M^2 * (a*b)) :
    (1/2 + 1/(2*M))*c*r ≤ p*q := by
  have hdiag : 2*r*p*q ≤ M*(a*q^2+b*p^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg (2*p*q)),
      mul_nonneg (sq_nonneg M) (sq_nonneg (a*q^2-b*p^2))]
  have hcross : c*r + M*c*r ≤ 2*M*(p*q) := by
    apply le_of_mul_le_mul_right _ hpq
    linarith only [mul_le_mul_of_nonneg_right hdiag hc,
      mul_le_mul_of_nonneg_left (h.mixed q p) hm.le]
  field_simp
  linarith only [hcross]


private theorem other_variant (h : a*c ≤ p^2) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h₁ : p*q < c*r) : a*q ≤ p*r := by
  by_contra! h₂
  have hlt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁.le h₂ (mul_nonneg hp hr)
    ((mul_nonneg hp hq).trans_lt h₁)
  linarith only [hlt, mul_le_mul_of_nonneg_right h (mul_nonneg hq hr)]

/-- Log-concavity in each direction precludes any two simultaneous failures. -/
theorem variants (h : GapForm a b c p q r) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (c*r ≤ p*q ∧ a*q ≤ p*r) ∨ (c*r ≤ p*q ∧ b*p ≤ q*r) ∨ (a*q ≤ p*r ∧ b*p ≤ q*r) := by
  rcases le_or_gt (c*r) (p*q) with h₀ | h₀
  · rcases le_or_gt (a*q) (p*r) with h₁ | h₁
    · exact .inl ⟨h₀,h₁⟩
    · rw [mul_comm p r] at h₁
      have h₂ := other_variant (by rw [mul_comm b a]; exact h.ab : b*a ≤ r^2) hr hp hq h₁
      rw [mul_comm r q] at h₂
      exact .inr (.inl ⟨h₀,h₂⟩)
  · exact .inr (.inr ⟨other_variant h.ac hp hq hr h₀,
      other_variant h.bc hq hp hr (by rwa [mul_comm q p])⟩)

end TopComb.PosetSorting.GapForm
