module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Star

/-!
# Rays crossing segments and triangles in the plane

Planar facts used in Section 6 of arXiv:1602.04131. For vectors `x, y` of the plane,
`cross x y = x₀ y₁ − x₁ y₀`. A ray `{s • u | s > 0}` from the origin whose line avoids the
endpoints of a segment `[a, b]` meets that segment exactly when `cross u a` and `cross u b` have
opposite signs and `cross a b` has the sign of `cross u b` (`exists_smul_mem_segment_iff`). A ray
from the origin whose line avoids the vertices of a triangle not containing the origin meets an
even number of its three sides (`rayMeets_triangle_iff`).
-/

@[expose] public section

noncomputable section

namespace EuclideanRips

/-- The cross product `x₀ y₁ − x₁ y₀` of two vectors of the plane. -/
def cross (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 * y 1 - x 1 * y 0

variable {u a b c : EuclideanSpace ℝ (Fin 2)}

theorem cross_add_right (x y z : EuclideanSpace ℝ (Fin 2)) :
    cross x (y + z) = cross x y + cross x z := by
  simp only [cross, PiLp.add_apply]
  ring

theorem cross_smul_right (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cross x (t • y) = t * cross x y := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cross_comm (x y : EuclideanSpace ℝ (Fin 2)) : cross x y = -cross y x := by
  simp only [cross]
  ring

/-- A vector whose cross product with a nonzero vector `u` vanishes is a multiple of `u`. -/
theorem exists_eq_smul_of_cross_eq_zero (hu : u ≠ 0) (h : cross u a = 0) :
    ∃ t : ℝ, a = t • u := by
  have hn : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h0
    apply hu
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  refine ⟨(u 0 * a 0 + u 1 * a 1) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
  simp only [cross] at h
  ext i
  fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
    field_simp
  · linear_combination (-u 1) * h
  · linear_combination u 0 * h

/-- The sign condition for a ray from the origin to cross a segment `[a, b]`, in terms of
`fa = cross u a`, `fb = cross u b` and `cab = cross a b`. -/
def Crosses (fa fb cab : ℝ) : Prop :=
  (fa < 0 ∧ 0 < fb ∧ 0 < cab) ∨ (fb < 0 ∧ 0 < fa ∧ cab < 0)

/-- The ray `{s • u | s > 0}` meets the segment `[a, b]`, whose endpoints are off the line of
`u`, exactly when the sign condition `Crosses` holds. -/
theorem exists_smul_mem_segment_iff (hu : u ≠ 0) (ha : cross u a ≠ 0) (hb : cross u b ≠ 0) :
    (∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ a b) ↔ Crosses (cross u a) (cross u b) (cross a b) := by
  constructor
  · rintro ⟨s, hs, α, β, hα, hβ, hαβ, hx⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hx
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have e1 : α * cross u a + β * cross u b = 0 := by
      simp only [cross]
      linear_combination u 0 * h1 - u 1 * h0
    have e2 : α * cross a b = s * cross u b := by
      simp only [cross]
      linear_combination b 1 * h0 - b 0 * h1
    rcases hb.lt_or_gt with hb' | hb'
    · have hαc : α * cross a b < 0 := by rw [e2]; exact mul_neg_of_pos_of_neg hs hb'
      have hα' : 0 < α := lt_of_le_of_ne hα (by rintro rfl; simp at hαc)
      refine Or.inr ⟨hb', ?_, ?_⟩
      · rcases ha.lt_or_gt with ha' | ha'
        · nlinarith
        · exact ha'
      · nlinarith
    · have hαc : 0 < α * cross a b := by rw [e2]; exact mul_pos hs hb'
      have hα' : 0 < α := lt_of_le_of_ne hα (by rintro rfl; simp at hαc)
      refine Or.inl ⟨?_, hb', ?_⟩
      · rcases ha.lt_or_gt with ha' | ha'
        · exact ha'
        · nlinarith
      · nlinarith
  · intro h
    have hd : cross u b - cross u a ≠ 0 := by
      rcases h with h | h <;> linarith [h.1, h.2.1]
    set α := cross u b / (cross u b - cross u a)
    set β := -cross u a / (cross u b - cross u a)
    have hα : 0 < α := by
      rcases h with h | h
      · exact div_pos h.2.1 (by linarith [h.1, h.2.1])
      · exact div_pos_of_neg_of_neg h.1 (by linarith [h.1, h.2.1])
    have hβ : 0 < β := by
      rcases h with h | h
      · exact div_pos (by linarith [h.1]) (by linarith [h.1, h.2.1])
      · exact div_pos_of_neg_of_neg (by linarith [h.2.1]) (by linarith [h.1, h.2.1])
    have hαβ : α + β = 1 := by
      simp only [α, β]
      field_simp
      ring
    have hcr : cross u (α • a + β • b) = 0 := by
      rw [cross_add_right, cross_smul_right, cross_smul_right]
      simp only [α, β]
      field_simp
      ring
    obtain ⟨t, ht⟩ := exists_eq_smul_of_cross_eq_zero hu hcr
    have e : α * cross a b = t * cross u b := by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      simp only [cross]
      linear_combination b 1 * h0 - b 0 * h1
    refine ⟨t, ?_, α, β, hα.le, hβ.le, hαβ, ht⟩
    rcases h with h | h
    · nlinarith [mul_pos hα h.2.2]
    · nlinarith [mul_neg_of_pos_of_neg hα h.2.2]

/-- The parity of the sign conditions for the three sides of a triangle whose cross products do
not all have the same sign. -/
theorem crosses_parity {fa fb fc α β γ : ℝ} (hfa : fa ≠ 0) (hfb : fb ≠ 0) (hfc : fc ≠ 0)
    (hid : fa * α + fb * β + fc * γ = 0)
    (hpos : ¬(0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 < α + β + γ))
    (hneg : ¬(α ≤ 0 ∧ β ≤ 0 ∧ γ ≤ 0 ∧ α + β + γ < 0)) :
    (Crosses fa fb γ ↔ ¬(Crosses fb fc α ↔ Crosses fc fa β)) := by
  rcases hfa.lt_or_gt with ha | ha <;> rcases hfb.lt_or_gt with hb | hb <;>
    rcases hfc.lt_or_gt with hc | hc <;>
    simp only [Crosses, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, true_and, false_and,
      or_false, false_or, iff_false, not_true_eq_false, false_iff, not_lt, not_le, not_iff] <;>
    constructor <;> intro h <;> by_contra h' <;> rw [not_lt] at h' <;>
    first
    | exact hpos ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    | exact hneg ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem even_ite_add_ite_add_ite (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    Even ((if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) : ℕ) ↔
      (P ↔ ¬(Q ↔ R)) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR, Nat.odd_iff]

/-- A ray from the origin whose line avoids the vertices of a triangle that does not contain the
origin meets an even number of the sides of the triangle: it meets `[a, b]` exactly when it meets
one of `[b, c]`, `[c, a]` but not both. -/
theorem rayMeets_triangle_iff (hu : u ≠ 0) (ha : cross u a ≠ 0) (hb : cross u b ≠ 0)
    (hc : cross u c ≠ 0)
    (h0 : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → p + q + r = 1 → p • a + q • b + r • c ≠ 0) :
    ((∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ a b) ↔
      ¬((∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ b c) ↔ ∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ c a)) := by
  rw [exists_smul_mem_segment_iff hu ha hb, exists_smul_mem_segment_iff hu hb hc,
    exists_smul_mem_segment_iff hu hc ha]
  have hsame : ∀ S : ℝ, S = cross b c + cross c a + cross a b → S ≠ 0 →
      0 ≤ cross b c / S → 0 ≤ cross c a / S → 0 ≤ cross a b / S → False := by
    intro S hS hS0 h1 h2 h3
    refine h0 _ _ _ h1 h2 h3 (by rw [← add_div, ← add_div, ← hS, div_self hS0]) ?_
    ext i
    fin_cases i <;>
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Fin.zero_eta, Fin.mk_one] <;> field_simp <;> ring
  refine crosses_parity ha hb hc (by simp only [cross]; ring) ?_ ?_
  · rintro ⟨h1, h2, h3, h4⟩
    exact hsame _ rfl h4.ne' (div_nonneg h1 h4.le) (div_nonneg h2 h4.le) (div_nonneg h3 h4.le)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hsame _ rfl h4.ne (div_nonneg_of_nonpos h1 h4.le) (div_nonneg_of_nonpos h2 h4.le)
      (div_nonneg_of_nonpos h3 h4.le)

end EuclideanRips
