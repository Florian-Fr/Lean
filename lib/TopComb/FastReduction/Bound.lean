module

public import TopComb.FastReduction.Cost

/-!
# Summing multiplication weights over the recursion tree

When the number of rows is fixed, halving the width doubles the
number of tiles. The total weight at the next depth has ratio
4 divided by 2 to the power ω, which is strictly less than one.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

variable {ω : ℝ}

theorem leaf_cost (q : ℕ) (hq : 1 ≤ q) (h : Nat.card ι ≤ q) (l : List (V × W)) :
    (solve B 0 q l).bill.weight ω ≤ 4 * (q : ℝ) := by
  cases l with
  | nil =>
    have : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    simp only [solve,Bill.weight,Nat.cast_one,List.map_nil,List.sum_nil,add_zero]
    linarith
  | cons e _ =>
    rcases e with ⟨x,y⟩
    have hp := (Elimination.probes B y (Elimination.rows ι)).trans_eq Elimination.rows_length
    rw [solve,single]
    split <;> simp only [Bill.weight,List.map_nil,List.sum_nil,add_zero] <;>
      exact_mod_cast (by omega)

theorem node_bound (x y : Bill) {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (hω : 2 < ω)
    (hx : x.weight ω ≤ factor ω * ((2*q : ℕ) : ℝ) * (b : ℝ)^ω)
    (hy : y.weight ω ≤ factor ω * ((2*q : ℕ) : ℝ) * (b : ℝ)^ω) :
    (Bill.node x y b q).weight ω ≤ factor ω * (q : ℝ) * ((b : ℝ)*2)^ω := by
  refine (Bill.weight_node x y hb hq hω.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by norm_num)]
  push_cast at hx hy
  have hs := mul_le_mul_of_nonneg_right (factor_step hω)
    (show 0 ≤ (q : ℝ) * (b : ℝ)^ω by positivity)
  linarith only [hs,hx,hy]

/-- All matrix orders and all scalar charges of the recursive procedure. -/
theorem solve_cost (d q : ℕ) (hq : 1 ≤ q) (h : Nat.card ι ≤ q*2^d) (l : List (V × W))
    (hω : 2 < ω) :
    (solve B d q l).bill.weight ω ≤ factor ω * (q : ℝ) * ((2^d : ℕ) : ℝ)^ω := by
  induction d generalizing q l with
  | zero =>
    rw [pow_zero,Nat.cast_one,Real.one_rpow,mul_one]
    rw [pow_zero,mul_one] at h
    exact (leaf_cost B q hq h l).trans
      (mul_le_mul_of_nonneg_right (factor_ge hω) (by positivity))
  | succ d ih =>
    have he : Nat.card ι ≤ 2*q*2^d := h.trans_eq (by ring)
    rw [solve,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    apply node_bound _ _ (by exact Nat.one_le_pow _ _ (by decide)) hq hω
    · exact ih _ (by omega) he _
    exact ih _ (by omega) he _

end TopComb.FastReduction
