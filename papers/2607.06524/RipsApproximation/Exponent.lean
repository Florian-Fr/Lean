module

public import RipsApproximation.LargeGirth
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

/-!
# The exponent of the superlinear lower bound

Remark 3.10 of arXiv:2607.06524, for `j = ⌊c²⌋`.

* `RipsApproximation.remark_3_10_k`, `RipsApproximation.remark_3_10_table`: the values of `k(c)`,
  and the table of `k(c)`, `d(c)` and `α(c)` for `j ≤ 6`.
* `RipsApproximation.remark_3_10_bounds`: `4 / (9 j - 4) ≤ α(c) ≤ 4 / (9 j - 10)` for `c ≥ √2`.
* `RipsApproximation.remark_3_10_asymptotics`: `α(c) ∼ 4 / (9 c²)` as `c → ∞`.
* `RipsApproximation.remark_3_10_asymptotics_cech`: `α(√2 c) ∼ 2 / (9 c²)` as `c → ∞`.
-/

open Filter Asymptotics
open scoped NNReal

namespace RipsApproximation

theorem one_le_of_two_le_floor_sq {c : ℝ≥0} (hc : 2 ≤ ⌊c ^ 2⌋₊) : 1 ≤ c := by
  by_contra h
  have h₁ : c ^ 2 < 1 := pow_lt_one₀ zero_le (not_le.1 h) two_ne_zero
  have h₂ := (Nat.floor_lt_one zero_le).2 h₁
  omega

/-- The value of `k(c)` in Remark 3.10 of arXiv:2607.06524, for `j = ⌊c²⌋`. -/
theorem remark_3_10_k {c : ℝ≥0} (hc : 1 ≤ c) :
    (⌊c ^ 2⌋₊ ≤ 2 → kc c = 3) ∧
      (3 ≤ ⌊c ^ 2⌋₊ → (Odd ⌊c ^ 2⌋₊ → kc c = 3 * ⌊c ^ 2⌋₊ - 4) ∧
        (Even ⌊c ^ 2⌋₊ → kc c = 3 * ⌊c ^ 2⌋₊ - 3)) := by
  rw [kc_eq hc, halfGirth]
  refine ⟨fun h => by omega, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨l, hl⟩; omega
  · rintro ⟨l, hl⟩; omega

/-- The table of Remark 3.10 of arXiv:2607.06524: the values of `k(c)`, `d(c)` and `α(c)` for
`⌊c²⌋ = 1, …, 6`. -/
theorem remark_3_10_table {c : ℝ≥0} (hc : 1 ≤ c) :
    (⌊c ^ 2⌋₊ = 1 → kc c = 3 ∧ dc c = 3 ∧ alpha c = 1 / 3) ∧
      (⌊c ^ 2⌋₊ = 2 → kc c = 3 ∧ dc c = 3 ∧ alpha c = 1 / 3) ∧
      (⌊c ^ 2⌋₊ = 3 → kc c = 5 ∧ dc c = 5 ∧ alpha c = 1 / 5) ∧
      (⌊c ^ 2⌋₊ = 4 → kc c = 9 ∧ dc c = 8 ∧ alpha c = 1 / 8) ∧
      (⌊c ^ 2⌋₊ = 5 → kc c = 11 ∧ dc c = 9 ∧ alpha c = 1 / 9) ∧
      (⌊c ^ 2⌋₊ = 6 → kc c = 15 ∧ dc c = 12 ∧ alpha c = 1 / 12) := by
  rw [alpha_eq hc, dc_eq hc, kc_eq hc, halfGirth]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] <;> norm_num

/-- The bounds `(9 j - 10) / 4 ≤ d(c) ≤ 9 j / 4 - 1` for `j = ⌊c²⌋ ≥ 2`. -/
theorem dc_bounds {c : ℝ≥0} (hc : 2 ≤ ⌊c ^ 2⌋₊) :
    (9 * (⌊c ^ 2⌋₊ : ℝ) - 10) / 4 ≤ dc c ∧ (dc c : ℝ) ≤ 9 * (⌊c ^ 2⌋₊ : ℝ) / 4 - 1 := by
  have hc' := one_le_of_two_le_floor_sq hc
  have h₁ : 4 * dc c + 4 ≤ 9 * ⌊c ^ 2⌋₊ := by
    rw [dc_eq hc', halfGirth]; omega
  have h₂ : 9 * ⌊c ^ 2⌋₊ ≤ 4 * dc c + 10 := by
    rw [dc_eq hc', halfGirth]; omega
  have h₃ : (4 : ℝ) * dc c + 4 ≤ 9 * ⌊c ^ 2⌋₊ := by exact_mod_cast h₁
  have h₄ : 9 * (⌊c ^ 2⌋₊ : ℝ) ≤ 4 * dc c + 10 := by exact_mod_cast h₂
  constructor <;> linarith

/-- The bounds of Remark 3.10 of arXiv:2607.06524:
`4 / (9 j) ≤ 4 / (9 j - 4) ≤ α(c) ≤ 4 / (9 j - 10)` for `c ≥ √2` and `j = ⌊c²⌋`. -/
theorem remark_3_10_bounds {c : ℝ≥0} (hc : NNReal.sqrt 2 ≤ c) :
    4 / (9 * (⌊c ^ 2⌋₊ : ℝ)) ≤ 4 / (9 * (⌊c ^ 2⌋₊ : ℝ) - 4) ∧
      4 / (9 * (⌊c ^ 2⌋₊ : ℝ) - 4) ≤ alpha c ∧
      alpha c ≤ 4 / (9 * (⌊c ^ 2⌋₊ : ℝ) - 10) := by
  have hc₁ : 2 ≤ ⌊c ^ 2⌋₊ := Nat.le_floor (by exact_mod_cast NNReal.sqrt_le_iff_le_sq.1 hc)
  have hc' := one_le_of_two_le_floor_sq hc₁
  have hj : (2 : ℝ) ≤ ⌊c ^ 2⌋₊ := by exact_mod_cast hc₁
  obtain ⟨h₃, h₄⟩ := dc_bounds hc₁
  have h₅ : (0 : ℝ) < dc c := Nat.cast_pos.2 (by rw [dc]; omega)
  rw [alpha_eq hc']
  refine ⟨div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) h₅]
    linarith
  · rw [div_le_div_iff₀ h₅ (by linarith)]
    linarith

/-- The asymptotics of Remark 3.10 of arXiv:2607.06524: `α(c) ∼ 4 / (9 c²)` as `c → ∞`. -/
theorem remark_3_10_asymptotics :
    alpha ~[atTop] fun c : ℝ≥0 => 4 / (9 * (c : ℝ) ^ 2) := by
  have hsq : Tendsto (fun c : ℝ≥0 => (c : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hj : Tendsto (fun c : ℝ≥0 => (⌊c ^ 2⌋₊ : ℝ) / (c : ℝ) ^ 2) atTop (nhds 1) := by
    refine (tendsto_nat_floor_div_atTop.comp hsq).congr fun c => ?_
    rw [Function.comp_apply, ← NNReal.coe_pow]
    exact congrArg (fun n : ℕ => (n : ℝ) / _) (Nonneg.nat_floor_coe (c ^ 2))
  have h₀ (b : ℝ) : Tendsto (fun c : ℝ≥0 => (9 * ((⌊c ^ 2⌋₊ : ℝ) / (c : ℝ) ^ 2) -
      b * ((c : ℝ) ^ 2)⁻¹) / 4) atTop (nhds (9 / 4)) := by
    simpa using ((hj.const_mul 9).sub ((tendsto_inv_atTop_zero.comp hsq).const_mul b)).div_const 4
  have hlarge : ∀ᶠ c : ℝ≥0 in atTop, 2 ≤ ⌊c ^ 2⌋₊ ∧ (0 : ℝ) < (c : ℝ) ^ 2 := by
    filter_upwards [hsq.eventually_ge_atTop 2] with c hc
    exact ⟨Nat.le_floor (by exact_mod_cast hc), by linarith⟩
  have hd : Tendsto (fun c : ℝ≥0 => (dc c : ℝ) / (c : ℝ) ^ 2) atTop (nhds (9 / 4)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h₀ 10) (h₀ 4) ?_ ?_ <;>
    · filter_upwards [hlarge] with c ⟨hc, hx⟩
      obtain ⟨h₁, h₂⟩ := dc_bounds hc
      have h₃ (a b : ℝ) : (9 * (a / (c : ℝ) ^ 2) - b * ((c : ℝ) ^ 2)⁻¹) / 4 =
          (9 * a - b) / 4 / (c : ℝ) ^ 2 := by ring
      rw [h₃]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
  refine isEquivalent_of_tendsto_one ?_
  have h₁ := (hd.inv₀ (by norm_num)).mul_const (9 / 4 : ℝ)
  rw [inv_mul_cancel₀ (by norm_num)] at h₁
  refine h₁.congr' ?_
  filter_upwards [hlarge] with c ⟨hc, hx⟩
  rw [Pi.div_apply, alpha_eq (one_le_of_two_le_floor_sq hc), inv_div]
  field_simp

/-- The asymptotics of the exponent of Corollary 3.12: `α(√2 c) ∼ 2 / (9 c²)` as `c → ∞`. -/
theorem remark_3_10_asymptotics_cech :
    (fun c : ℝ≥0 => alpha (NNReal.sqrt 2 * c)) ~[atTop] fun c : ℝ≥0 => 2 / (9 * (c : ℝ) ^ 2) := by
  have h : Tendsto (fun c : ℝ≥0 => NNReal.sqrt 2 * c) atTop atTop :=
    tendsto_id.const_mul_atTop (NNReal.sqrt_pos.2 two_pos)
  refine (remark_3_10_asymptotics.comp_tendsto h).congr_right (.of_forall fun c => ?_)
  have h₁ : ((NNReal.sqrt 2 * c : ℝ≥0) : ℝ) ^ 2 = 2 * (c : ℝ) ^ 2 := by
    rw [← NNReal.coe_pow, mul_pow, NNReal.sq_sqrt]
    rfl
  rw [Function.comp_apply, h₁, mul_left_comm, ← div_div]
  norm_num

end RipsApproximation
