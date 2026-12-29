module

public import TopComb.TopologicalPach.FieldBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # The power upper bound for the topological Pach number, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Real

/-- **Theorem 1.2** of arXiv:1610.05053. The constant can be taken to be `16d`. -/
theorem upper {d n : ℕ} (hd : 0 < d) (hn : (2*d)^d ≤ n) :
    (number d n : ℝ) ≤ 16 * d * (n:ℝ) ^ (d:ℝ)⁻¹ := by
  let : NeZero n := ⟨(lt_of_lt_of_le (by positivity) hn).ne'⟩
  let r := (n:ℝ) ^ (d:ℝ)⁻¹
  have hr : 2 * (d:ℝ) ≤ r := by
    have h : (2 * (d:ℝ))^d ≤ n := by exact_mod_cast hn
    have := rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (d:ℝ)⁻¹)
    rwa [← rpow_natCast_mul (by positivity), mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),
      rpow_one] at this
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (⌊r⌋₊ + 2) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have hlo' : 2 * (d+1) ≤ q := by
    have h : 2*d ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr)
    omega
  have hn' : n ≤ q^d := by
    have hqr : r ≤ (q:ℝ) := (Nat.lt_floor_add_one r).le.trans
      (by exact_mod_cast (show ⌊r⌋₊ + 1 ≤ q by omega))
    have := pow_le_pow_left₀ (by unfold r; positivity) hqr d
    unfold r at this
    rw [rpow_inv_natCast_pow (by positivity) hd.ne'] at this
    exact_mod_cast this
  have hq' : (q:ℝ) ≤ 4 * r := by
    have hi : (q:ℝ) ≤ 2 * ((⌊r⌋₊:ℝ) + 2) := by exact_mod_cast hhi
    linarith [Nat.floor_le (by unfold r; positivity : 0 ≤ r),
      show (1:ℝ) ≤ d by exact_mod_cast hd]
  have hf := field_bound (d := d) (n := n) (ZMod q) (by rwa [ZMod.card]) (by rwa [ZMod.card])
  rw [ZMod.card] at hf
  calc
    _ ≤ 2 * ((d:ℝ)+1) * q := by exact_mod_cast hf
    _ ≤ 2 * (2 * (d:ℝ)) * (4 * r) := by
      have h : (d:ℝ)+1 ≤ 2 * d := by linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]
      gcongr
    _ = 16 * d * r := by ring

end TopComb.TopologicalPach
