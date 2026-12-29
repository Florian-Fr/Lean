module

public import TopComb.DenseRips.Limits
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Distance gaps for integral exponents

Convexity of the power function bounds the power of the interpolated
radius by the interpolation of its powers. This gives the integer cutoff
in Corollary 27 directly.
-/

@[expose] public section
noncomputable section

open TopComb.Nerve
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n k : ℕ}

theorem grid_power_int (hp : p ≠ ∞) (hk : p.toReal = k) (x y : grid p n) :
    ∃ m : ℤ, dist x y ^ p.toReal = (m : ℝ) := by
  choose i hi using x.property
  choose j hj using y.property
  refine ⟨∑ t, |i t - j t| ^ k, ?_⟩
  rw [Subtype.dist_eq, dist_power hp, Int.cast_sum]
  exact Finset.sum_congr rfl fun t _ => by
    rw [hi, hj, hk, Real.rpow_natCast, Int.cast_pow, Int.cast_abs, Int.cast_sub]

/-- The integer Mₚ,ₙ of Corollary 27. -/
def gapCut (q : ℝ) (n : ℕ) : ℤ :=
  max (n : ℤ) (⌊lpScale q n ^ q - 1 / (1 - lpBound q n)⌋ + 1)

theorem gapCut_le {q : ℝ} {m : ℤ} (h : gapCut q n ≤ m) : (n : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast (max_le_iff.mp h).1

theorem gap_interpolation (hp : p ≠ ∞) {m : ℤ} (hm : gapCut p.toReal n ≤ m) :
    lpBound p.toReal n * (m : ℝ) ^ p.toReal⁻¹ + (n : ℝ) ^ (1 / p.toReal) / 2 <
      ((m : ℝ) + 1) ^ p.toReal⁻¹ := by
  set q := p.toReal
  set j := lpBound q n
  set R := lpScale q n
  have hq : 1 ≤ q := real_one_le hp
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hj : 0 ≤ j := (jung_nonneg _).trans (jung_lp hp n)
  have hj' : 0 < 1 - j := sub_pos.mpr (lpBound_lt_one hp n)
  have hR : 0 ≤ R := by
    change 0 ≤ (n : ℝ) ^ (1/q) / (2 * (1 - j))
    positivity
  have hδ : (n : ℝ) ^ (1 / q) / 2 = (1 - j) * R := by
    change _ = (1 - j) * ((n : ℝ) ^ (1/q) / (2 * (1 - j)))
    field_simp
  have hm' : 0 ≤ (m : ℝ) := (Nat.cast_nonneg _).trans (gapCut_le hm)
  have h₁ : R ^ q - 1 / (1 - j) < (m : ℝ) :=
    Int.floor_lt.mp (Int.add_one_le_iff.mp (max_le_iff.mp hm).2)
  have h₂ := (lt_div_iff₀ hj').mp (show R ^ q - (m : ℝ) < 1 / (1 - j) by linarith)
  rw [hδ, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) hq']
  have h := (convexOn_rpow hq).2
    (Set.mem_Ici.mpr (by positivity : 0 ≤ (m : ℝ) ^ q⁻¹)) (Set.mem_Ici.mpr hR)
    hj hj'.le (by ring)
  simp only [smul_eq_mul, Real.rpow_inv_rpow hm' hq'.ne'] at h
  exact h.trans_lt (by nlinarith)

theorem power_gap (hp : p ≠ ∞) (hk : p.toReal = k) {m : ℤ}
    (hm : gapCut p.toReal n ≤ m) :
    (∀ r, (m : ℝ) ^ p.toReal⁻¹ ≤ r → r < ((m : ℝ) + 1) ^ p.toReal⁻¹ →
      ContractibleSpace (Poly (vietorisRipsLe (grid p n) r))) ∧
    (∀ r, (m : ℝ) ^ p.toReal⁻¹ < r → r ≤ ((m : ℝ) + 1) ^ p.toReal⁻¹ →
      ContractibleSpace (Poly (vietorisRipsLt (grid p n) r))) := by
  have hq := zero_lt_one.trans_le (real_one_le hp)
  have hm' : 0 ≤ (m : ℝ) := (Nat.cast_nonneg _).trans (gapCut_le hm)
  refine gap_contractible (covers_grid hp n) ?_ ?_ ?_
  · intro x y hxy
    obtain ⟨i, hi⟩ := grid_power_int hp hk x y
    rw [Real.lt_rpow_inv_iff_of_pos dist_nonneg (by positivity) hq, hi] at hxy
    rw [Real.le_rpow_inv_iff_of_pos dist_nonneg hm' hq, hi]
    have h : i < m + 1 := by exact_mod_cast hxy
    exact_mod_cast (show i ≤ m by omega)
  · rw [one_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.rpow_lt_rpow (by positivity) ((gapCut_le hm).trans_lt (lt_add_one _))
      (inv_pos.mpr hq)
  · exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_right (jung_lp hp n) (by positivity)) _) (gap_interpolation hp hm)

/-- **Corollary 27 of arXiv:2406.08664**, both gap-improved scales. -/
theorem grid_integral (hp : p ≠ ∞) (hk : p.toReal = k) (n : ℕ) (r : ℝ) :
    ((gapCut p.toReal n : ℝ) ^ p.toReal⁻¹ < r →
      ContractibleSpace (Poly (vietorisRipsLt (grid p n) r))) ∧
    ((gapCut p.toReal n : ℝ) ^ p.toReal⁻¹ ≤ r →
      ContractibleSpace (Poly (vietorisRipsLe (grid p n) r))) := by
  have hq := zero_lt_one.trans_le (real_one_le hp)
  have hc : 0 ≤ (gapCut p.toReal n : ℝ) :=
    (Nat.cast_nonneg _).trans (gapCut_le le_rfl)
  have hn : 0 ≤ (gapCut p.toReal n : ℝ) ^ p.toReal⁻¹ := by positivity
  constructor
  · intro hr
    have hr' := hn.trans hr.le
    rw [Real.rpow_inv_lt_iff_of_pos hc hr' hq] at hr
    have h : gapCut p.toReal n ≤ ⌈r ^ p.toReal⌉ - 1 :=
      Int.le_sub_one_of_lt (Int.lt_ceil.mpr hr)
    have hl : 0 ≤ ((⌈r ^ p.toReal⌉ - 1 : ℤ) : ℝ) := hc.trans (by exact_mod_cast h)
    refine (power_gap hp hk h).2 r ?_ ?_
    · rw [Real.rpow_inv_lt_iff_of_pos hl hr' hq]
      push_cast
      linarith [Int.ceil_lt_add_one (r ^ p.toReal)]
    · rw [Real.le_rpow_inv_iff_of_pos hr' (by positivity) hq]
      push_cast
      linarith [Int.le_ceil (r ^ p.toReal)]
  · intro hr
    have hr' := hn.trans hr
    rw [Real.rpow_inv_le_iff_of_pos hc hr' hq] at hr
    have h := Int.le_floor.mpr hr
    have hl : 0 ≤ (⌊r ^ p.toReal⌋ : ℝ) := hc.trans (by exact_mod_cast h)
    refine (power_gap hp hk h).1 r ?_ ?_
    · exact (Real.rpow_inv_le_iff_of_pos hl hr' hq).mpr (Int.floor_le _)
    · exact (Real.lt_rpow_inv_iff_of_pos hr' (by positivity) hq).mpr (Int.lt_floor_add_one _)

theorem half_lt_lpBound {q : ℝ} (hq : 1 ≤ q) (hn : 2 ≤ n) : 1 / 2 < lpBound q n := by
  have hq' := zero_lt_one.trans_le hq
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hf : 0 < momentFactor q := by unfold momentFactor; positivity
  refine lt_min ?_ (div_lt_div_of_pos_right (Real.one_lt_rpow hn' (inv_pos.mpr hq'))
    (by norm_num))
  unfold powerBound
  rw [Real.lt_rpow_inv_iff_of_pos (by norm_num) (by positivity) hq', lt_div_iff₀ hf]
  refine lt_of_le_of_lt (b := (1:ℝ)/2) ?_ ((div_lt_div_iff₀ (by norm_num)
    (by positivity)).mpr (by linarith))
  rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), momentFactor,
    ← Real.rpow_add (by norm_num)]
  have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
    (show -q + min (q - 1) 1 ≤ -1 by linarith [min_le_left (q-1) 1])
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_one, one_div] using h

/-- The scale in Corollary 27 is strictly better in every dimension ≥ 2. -/
theorem gapCut_lt (hp : p ≠ ∞) (hn : 2 ≤ n) :
    (gapCut p.toReal n : ℝ) ^ p.toReal⁻¹ < lpScale p.toReal n := by
  have hq := zero_lt_one.trans_le (real_one_le hp)
  have hj := half_lt_lpBound (real_one_le hp) hn
  have hj' := sub_pos.mpr (lpBound_lt_one hp n)
  have hn' : 0 < n := by omega
  have h : (n : ℝ) ^ p.toReal⁻¹ < lpScale p.toReal n := by
    unfold lpScale
    rw [one_div, lt_div_iff₀ (by positivity)]
    exact mul_lt_of_lt_one_right (by positivity) (by linarith)
  have hR := (by positivity : 0 ≤ (n : ℝ) ^ p.toReal⁻¹).trans h.le
  have hc := (Nat.cast_nonneg _).trans (gapCut_le (n := n) (q := p.toReal) le_rfl)
  rw [Real.rpow_inv_lt_iff_of_pos hc hR hq]
  unfold gapCut
  push_cast
  refine max_lt ((Real.rpow_inv_lt_iff_of_pos (by positivity) hR hq).mp h) ?_
  have hi : 1 < 1 / (1 - lpBound p.toReal n) := (lt_div_iff₀ hj').mpr (by linarith)
  linarith [Int.floor_le (lpScale p.toReal n ^ p.toReal - 1 / (1 - lpBound p.toReal n))]

end TopComb.DenseRips
