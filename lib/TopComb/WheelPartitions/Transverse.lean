module

public import TopComb.WheelPartitions.Quarters
public import TopComb.WheelPartitions.Measures

/-!
# A quartering pair has transverse lines
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

theorem Quarters.side_neg (h : Quarters μ u b) (i : Idx) (p : Plane) :
    side u b (i+2) p = -side u b i p := by
  rw [side, side, h.1, h.2.1, inner_neg_left]
  ring

theorem Quarters.ae_side (h : Quarters μ u b) (ha : μ ≪ volume) (i : Idx) :
    ∀ᵐ p ∂μ, side u b i p ≠ 0 := by
  rw [ae_iff]
  simpa [side, sub_eq_zero] using PowerDiagrams.measure_setOf_inner_eq ha (h.2.2.1 i) (b i)

theorem Quarters.strict_sector (h : Quarters μ u b) (ha : μ ≪ volume) (i : Idx) :
    ∃ p, 0 < side u b i p ∧ 0 < side u b (i+1) p := by
  by_contra! he
  have hz : μ (sector u b i) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ((h.ae_side ha i).and (h.ae_side ha (i+1))))
    intro p hp he'
    exact he'.2 (le_antisymm (he p (lt_of_le_of_ne hp.1 he'.1.symm)) hp.2)
  have hm := h.2.2.2 i
  simp [Measure.real, hz] at hm

theorem Quarters.nonnegative (h : Quarters μ u b) (ha : μ ≪ volume)
    (i : Idx) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x • u i + y • u (i+1) = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨p, hp, hp'⟩ := h.strict_sector ha i
  obtain ⟨q, hq, hq'⟩ := h.strict_sector ha (i+2)
  rw [h.side_neg i] at hq
  rw [show i+2+1 = i+1+2 by abel, h.side_neg] at hq'
  have hconst (z : Plane) : x * side u b i z + y * side u b (i+1) z =
      -(x * b i + y * b (i+1)) := by
    have hi := congrArg (fun v : Plane => ⟪v, z⟫) he
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hi
    unfold side
    linarith
  have hc := (hconst p).trans (hconst q).symm
  constructor
  · by_contra he'
    linarith [mul_pos (hx.lt_of_ne (Ne.symm he')) hp, mul_nonneg hy hp'.le,
      mul_nonneg hx hq.le, mul_nonneg hy hq'.le]
  · by_contra he'
    linarith [mul_pos (hy.lt_of_ne (Ne.symm he')) hp', mul_nonneg hx hp.le,
      mul_nonneg hx hq.le, mul_nonneg hy hq'.le]

/-- Adjacent normals are linearly independent. -/
def Transverse (u : Idx → Plane) : Prop :=
  ∀ (i : Idx) (x y : ℝ), x • u i + y • u (i+1) = 0 → x = 0 ∧ y = 0

theorem Quarters.transverse (h : Quarters μ u b) (ha : μ ≪ volume) : Transverse u := by
  intro i x y he
  have hinv (a c : ℝ) (ha' : a ≤ 0) (hc : 0 ≤ c)
      (he' : a • u i + c • u (i+1) = 0) : a = 0 ∧ c = 0 := by
    have hz : c • u (i+1) + (-a) • u (i+1+1) = 0 := by
      rw [show i+1+1 = i+2 by abel, h.1, neg_smul, smul_neg, neg_neg, add_comm, he']
    simpa using (h.nonnegative ha _ hc (neg_nonneg.mpr ha') hz).symm
  have hn : (-x) • u i + (-y) • u (i+1) = 0 := by
    rw [neg_smul, neg_smul, ← neg_add, he, neg_zero]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact h.nonnegative ha i hx hy he
  · simpa using hinv _ _ (neg_nonpos.mpr hx) (neg_nonneg.mpr hy) hn
  · exact hinv _ _ hx hy he
  · simpa using h.nonnegative ha i (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) hn

end TopComb.WheelPartitions.Cobweb
