module

public import Mathlib.Data.Finset.Insert

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Numerical rank calculation for the Spin(11) orbit

Wang rank bounds, Poincaré symmetry, and three primitive-degree factors
determine the Betti numbers. The factors give eight short alternating-sum
equations, one for each indicated degree and residue.
-/

namespace MetricReconstruction
namespace SpinElevenRanks

/-- The rational Betti table of the fiber `Spin(10)`. -/
def fiber (j : ℕ) : ℕ :=
  if j = 18 ∨ j = 27 then 2 else
  if j ∈ ({0, 3, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26,
    29, 30, 31, 33, 34, 35, 36, 38, 42, 45} : Finset ℕ) then 1 else 0

/-- The fiber Betti table shifted by the dimension of the orbit sphere. -/
def relative (j : ℕ) : ℕ := if j < 10 then 0 else fiber (j - 10)

private def lowerSupport : Finset ℕ := {9, 12, 16, 18, 19, 20, 21, 23, 24, 25, 27}

private def lowerRank (d : ℕ → ℕ) (j : ℕ) : ℤ :=
  if j ≤ 54 then
    if min j (54 - j) ∈ lowerSupport then d (min j (54 - j)) else 0
  else 0

private def dimensionFormula (d : ℕ → ℕ) (j : ℕ) : ℤ :=
  (fiber j : ℤ) + relative j - lowerRank d j - lowerRank d (j - 1)

private def residueQuotient (b : ℕ → ℤ) (p r : ℕ) : ℕ → ℤ
  | 0 => b r
  | a + 1 => b (r + (a + 1) * p) - residueQuotient b p r a

private theorem residueQuotient_eq (b q : ℕ → ℕ) (p r : ℕ) (hr : r < p)
    (hq : ∀ j, b j = q j + (if p ≤ j then q (j - p) else 0)) (a : ℕ) :
    residueQuotient (fun j => b j) p r a = (q (r + a * p) : ℤ) := by
  induction a with
  | zero =>
    have h := hq r
    rw [ite_eq_right (by omega), add_zero] at h
    simp only [residueQuotient, Nat.zero_mul, Nat.add_zero, h]
  | succ a ih =>
    have hmul : (a + 1) * p = a * p + p := Nat.succ_mul a p
    have hle : p ≤ r + (a + 1) * p := by omega
    have hsub : r + (a + 1) * p - p = r + a * p := by omega
    have h := hq (r + (a + 1) * p)
    rw [ite_eq_left hle, hsub] at h
    change (b (r + (a + 1) * p) : ℤ) - residueQuotient (fun j => b j) p r a = _
    rw [h, Nat.cast_add, ih, add_sub_cancel_right]

private theorem residueQuotient_congr {f g : ℕ → ℤ} {p r a : ℕ}
    (h : ∀ j ≤ r + a * p, f j = g j) :
    residueQuotient f p r a = residueQuotient g p r a := by
  induction a with
  | zero => exact h r (by simp)
  | succ a ih =>
    have hm : (a + 1) * p = a * p + p := Nat.succ_mul a p
    have h' : ∀ j ≤ r + a * p, f j = g j := fun j hj => h j (by omega)
    change f (r + (a + 1) * p) - residueQuotient f p r a = _
    rw [h _ le_rfl, ih h']
    rfl

private theorem fiber_eq_zero_of_gt {j : ℕ} (hj : 45 < j) : fiber j = 0 := by
  rw [fiber, ite_eq_right (by omega), ite_eq_right]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem rank_sum_symmetric {j : ℕ} (hj : j ≤ 55) :
    fiber j + relative j = fiber (55 - j) + relative (55 - j) := by
  interval_cases j <;> decide

private def support : Finset ℕ :=
  {9, 12, 16, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 31, 33, 34, 35, 36, 38, 42, 45}

private theorem support_check (j : ℕ) (hj : j ≤ 45) :
    j ∉ support → fiber j = 0 ∨ relative (j + 1) = 0 := by
  interval_cases j <;> decide

private theorem delta_zero_of_notMem {d : ℕ → ℕ} (hd : ∀ j, d j ≤ fiber j ∧ d j ≤ relative (j + 1))
    {j : ℕ} (hj : j ∉ support) : d j = 0 := by
  have ha := (hd j).1
  have hb := (hd j).2
  by_cases hc : j ≤ 45
  · rcases support_check j hc hj with h | h
    · rw [h] at ha
      omega
    · rw [h] at hb
      omega
  · rw [fiber_eq_zero_of_gt (by omega)] at ha
    omega

private theorem delta_symmetric {b d : ℕ → ℕ}
    (hw : ∀ j, b j + d j + d (j - 1) = fiber j + relative j)
    (hpd : ∀ j ≤ 55, b j = b (55 - j))
    (h0d : d 0 = 0) (h54 : d 54 = 0) : ∀ j ≤ 54, d j = d (54 - j) := by
  intro j hj
  induction j with
  | zero => exact h0d.trans h54.symm
  | succ j ih =>
    have hj' : j ≤ 54 := by omega
    have hlow := hw (j + 1)
    have hhigh := hw (55 - (j + 1))
    have hs := rank_sum_symmetric (j := j + 1) (by omega)
    have hp := hpd (j + 1) (by omega)
    rw [show j + 1 - 1 = j by omega] at hlow
    rw [show 55 - (j + 1) = 54 - j by omega,
      show 54 - j - 1 = 54 - (j + 1) by omega] at hhigh
    have hd := ih hj'
    rw [show 55 - (j + 1) = 54 - j by omega] at hp hs
    omega

private theorem delta_eq_lower {d : ℕ → ℕ}
    (hd : ∀ j, d j ≤ fiber j ∧ d j ≤ relative (j + 1))
    (hs : ∀ j ≤ 54, d j = d (54 - j)) (j : ℕ) :
    (d j : ℤ) = lowerRank d j := by
  by_cases hj : j ≤ 54
  · have hm : min j (54 - j) ≤ 27 := by omega
    have he : d j = d (min j (54 - j)) := by
      by_cases hh : j ≤ 54 - j
      · rw [min_eq_left hh]
      · rw [min_eq_right (by omega)]
        exact hs j hj
    rw [lowerRank, ite_eq_left hj, he]
    split_ifs with hm'
    · rfl
    · have hzero := delta_zero_of_notMem hd (j := min j (54 - j)) (by
        simp only [lowerSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
        simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or]
        omega)
      exact_mod_cast hzero
  · have hz : d j = 0 := by
      have h := (hd j).1
      rw [fiber_eq_zero_of_gt (by omega)] at h
      omega
    rw [lowerRank, ite_eq_right hj, hz]
    rfl

private def expectedDelta (j : ℕ) : ℕ :=
  if j = 27 then 2 else if j ∈ ({9, 12, 16, 19, 20, 23, 24} : Finset ℕ) then 1 else 0

private theorem expected_delta_closed (j : ℕ) :
    dimensionFormula expectedDelta j =
      if j ∈ ({18, 22, 26, 29, 33, 37} : Finset ℕ) then 2 else
      if j ∈ ({0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55} :
        Finset ℕ) then 1 else 0 := by
  by_cases hj : j ≤ 55
  · interval_cases j <;> decide
  · have h₁ : j - 1 > 54 := by omega
    have h₂ : j - 10 > 45 := by omega
    have h₃ : ¬ j < 10 := by omega
    have h₄ : ¬ j ≤ 54 := by omega
    have hj₂ : j ∉ ({18, 22, 26, 29, 33, 37} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    have hj₁ : j ∉ ({0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [dimensionFormula, relative, ite_eq_right h₃, fiber_eq_zero_of_gt h₂,
      fiber_eq_zero_of_gt (show 45 < j by omega), lowerRank, ite_eq_right h₄, lowerRank,
      ite_eq_right (not_le_of_gt h₁), ite_eq_right hj₂, ite_eq_right hj₁]
    norm_num

private theorem expected_delta_formula (d : ℕ → ℕ)
    (h9 : d 9 = 1) (h12 : d 12 = 1) (h16 : d 16 = 1) (h18 : d 18 = 0)
    (h19 : d 19 = 1) (h20 : d 20 = 1) (h21 : d 21 = 0) (h23 : d 23 = 1)
    (h24 : d 24 = 1) (h25 : d 25 = 0) (h27 : d 27 = 2) (j : ℕ) :
    dimensionFormula d j = dimensionFormula expectedDelta j := by
  have h (i : ℕ) (hi : i ∈ lowerSupport) : d i = expectedDelta i := by
    simp only [lowerSupport, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | rw [h9] | rw [h12] | rw [h16] | rw [h18] | rw [h19] | rw [h20] | rw [h21] |
        rw [h23] | rw [h24] | rw [h25] | rw [h27]) <;> decide
  have he (i : ℕ) : lowerRank d i = lowerRank expectedDelta i := by
    unfold lowerRank
    split_ifs with h1 h2
    · rw [h _ h2]
    · rfl
    · rfl
  simp only [dimensionFormula, he]

set_option maxHeartbeats 450000 in
private theorem delta_unique (d : ℕ → ℕ)
    (e₃ : -2 * (d 12 : ℤ) + d 16 - 2 * d 18 - d 19 + d 20 + 2 * d 21 - d 23 -
      2 * d 24 - d 25 + d 27 + 2 = 0)
    (e₇ : (d 12 : ℤ) - d 19 - 2 * d 20 - d 21 + d 27 = 0)
    (e₇' : (d 12 : ℤ) - d 18 - d 19 - d 21 + d 25 = 0)
    (e₇'' : (d 16 : ℤ) - d 18 - d 23 + d 24 + d 25 - 1 = 0)
    (e₁₁ : (d 12 : ℤ) + d 20 + d 21 - d 23 - 1 = 0)
    (e₁₁' : 2 * (d 16 : ℤ) - d 27 = 0)
    (e₁₁'' : (d 12 : ℤ) + d 19 + d 20 - d 23 - d 24 - 1 = 0)
    (e₁₁''' : (d 18 : ℤ) - d 25 = 0)
    (hd16 : d 16 ≤ 1) (hd24 : d 24 ≤ 1) (hd25 : d 25 ≤ 1) :
    d 12 = 1 ∧ d 16 = 1 ∧ d 18 = 0 ∧ d 19 = 1 ∧ d 20 = 1 ∧ d 21 = 0 ∧
      d 23 = 1 ∧ d 24 = 1 ∧ d 25 = 0 ∧ d 27 = 2 := by
  have h18 : d 18 = d 25 := by clear * - e₁₁'''; omega
  have h27 : d 27 = 2 * d 16 := by clear * - e₁₁'; omega
  have h19 : d 19 = d 24 + d 21 := by clear * - e₁₁'' e₁₁; omega
  have h12 : d 12 = d 24 + 2 * d 21 := by clear * - e₇' h18 h19; omega
  have h20 : d 20 = d 16 := by clear * - e₇ h12 h19 h27; omega
  have h23 : d 23 + 1 = d 16 + d 24 := by clear * - e₇'' h18; omega
  have h21 : d 21 = 0 := by clear * - e₁₁ h12 h20 h23; omega
  have hl : d 16 + 1 = 2 * d 24 + d 25 := by
    clear * - e₃ h12 h18 h19 h20 h21 h23 h27
    omega
  have h24 : d 24 = 1 := by clear * - hl h23 hd24 hd25; omega
  have h16 : d 16 = 1 := by clear * - hl h24 hd16; omega
  have h25 : d 25 = 0 := by clear * - hl h24 h16; omega
  refine ⟨?_, h16, h18.trans h25, ?_, h20.trans h16, h21, ?_, h24, h25, ?_⟩
  · rw [h12, h24, h21]
  · rw [h19, h24, h21]
  · clear * - h23 h16 h24
    omega
  · rw [h27, h16]

set_option maxHeartbeats 700000 in
/-- The Wang equations and Poincaré symmetry determine the `Spin(11)`
rational Betti table once the factors in degrees 3, 7 and 11 are known. -/
theorem betti_eq_of_wang_duality_factors (b d : ℕ → ℕ)
    (hd : ∀ j, d j ≤ fiber j ∧ d j ≤ relative (j + 1))
    (hw : ∀ j, b j + d j + (if j = 0 then 0 else d (j - 1)) = fiber j + relative j)
    (hpd : ∀ j ≤ 55, b j = b (55 - j)) (hb9 : b 9 = 0)
    (hf : ∀ p, p = 3 ∨ p = 7 ∨ p = 11 →
      ∃ q : ℕ → ℕ, ∀ j, b j = q j + (if p ≤ j then q (j - p) else 0)) (j : ℕ) :
    b j = if j ∈ ({18, 22, 26, 29, 33, 37} : Finset ℕ) then 2 else
      if j ∈ ({0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55} :
        Finset ℕ) then 1 else 0 := by
  have hd0 := delta_zero_of_notMem hd (j := 0) (by decide)
  have hd54 := delta_zero_of_notMem hd (j := 54) (by decide)
  have hw' (i : ℕ) : b i + d i + d (i - 1) = fiber i + relative i := by
    by_cases hi : i = 0
    · subst i
      simpa [hd0] using hw 0
    · simpa only [ite_eq_right hi] using hw i
  have h₉ : d 9 = 1 := by
    have hh := hw' 9
    have hd8 := delta_zero_of_notMem hd (j := 8) (by decide)
    norm_num [fiber, relative, hb9, hd8] at hh
    omega
  have hb (i : ℕ) : (b i : ℤ) = dimensionFormula d i := by
    have hh := hw' i
    have hf₁ := delta_eq_lower hd (delta_symmetric hw' hpd hd0 hd54) i
    have hf₂ := delta_eq_lower hd (delta_symmetric hw' hpd hd0 hd54) (i - 1)
    unfold dimensionFormula
    omega
  have hb0 {i : ℕ} (hi : 55 < i) : b i = 0 := by
    have hh := hw' i
    rw [relative, ite_eq_right (by omega : ¬ i < 10), fiber_eq_zero_of_gt (by omega : 45 < i),
      fiber_eq_zero_of_gt (by omega : 45 < i - 10), add_zero] at hh
    omega
  have hqZero {p r a : ℕ} (hr : r < p) (hlarge : 55 < r + a * p + p)
      (hp : p = 3 ∨ p = 7 ∨ p = 11) : residueQuotient (dimensionFormula d) p r a = 0 := by
    obtain ⟨q, hq⟩ := hf p hp
    have h := hq (r + a * p + p)
    rw [hb0 hlarge, ite_eq_left (by omega), Nat.add_sub_cancel] at h
    have hq' : q (r + a * p) = 0 := by omega
    have hc := residueQuotient_congr (p := p) (r := r) (a := a) (fun i _ => hb i)
    rw [← hc, residueQuotient_eq b q p r hr hq a, hq']
    rfl
  have h₃ := hqZero (p := 3) (r := 0) (a := 18) (by decide) (by decide) (Or.inl rfl)
  have h₇ := hqZero (p := 7) (r := 0) (a := 7) (by decide) (by decide) (Or.inr (Or.inl rfl))
  have h₇' := hqZero (p := 7) (r := 1) (a := 7) (by decide) (by decide) (Or.inr (Or.inl rfl))
  have h₇'' := hqZero (p := 7) (r := 2) (a := 7) (by decide) (by decide) (Or.inr (Or.inl rfl))
  have h₁₁ := hqZero (p := 11) (r := 1) (a := 4) (by decide) (by decide) (Or.inr (Or.inr rfl))
  have h₁₁' := hqZero (p := 11) (r := 5) (a := 4) (by decide) (by decide) (Or.inr (Or.inr rfl))
  have h₁₁'' := hqZero (p := 11) (r := 2) (a := 4) (by decide) (by decide) (Or.inr (Or.inr rfl))
  have h₁₁''' := hqZero (p := 11) (r := 4) (a := 4) (by decide) (by decide) (Or.inr (Or.inr rfl))
  norm_num [residueQuotient, dimensionFormula, lowerRank, lowerSupport, fiber, relative, h₉] at h₃ h₇ h₇' h₇'' h₁₁ h₁₁' h₁₁'' h₁₁'''
  ring_nf at h₃ h₇ h₇' h₇'' h₁₁ h₁₁' h₁₁'' h₁₁'''
  have hd16 := (hd 16).1
  have hd24 := (hd 24).1
  have hd25 := (hd 25).1
  norm_num [fiber, relative] at hd16 hd24 hd25
  obtain ⟨h12, h16, h18, h19, h20, h21, h23, h24, h25, h27⟩ := delta_unique d
    (by clear * - h₃; omega) (by clear * - h₇; omega) (by clear * - h₇'; omega)
    (by clear * - h₇''; omega) (by clear * - h₁₁; omega) (by clear * - h₁₁'; omega)
    (by clear * - h₁₁''; omega) (by clear * - h₁₁'''; omega) hd16 hd24 hd25
  have hh := (hb j).trans ((expected_delta_formula d h₉ h12 h16 h18 h19 h20 h21 h23 h24 h25 h27 j).trans
    (expected_delta_closed j))
  exact_mod_cast hh

end SpinElevenRanks
end MetricReconstruction
