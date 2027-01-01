module

public import TopComb.PresentationReduction.Algorithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rectangular matrix multiplication charges

The cost unit pays for a constant number of elementary operations on
one entry. Square multiplication of side `2^d` is charged `(2*q)^d`,
with `q = 2^(ω-1)`. The estimate uses row chunks, so that the dependence
on the row count is linear at fixed column capacity.
-/

@[expose] public section

noncomputable section

namespace TopComb.PresentationReduction

variable (q : ℝ)

/-- Cost of one square product. -/
def square (d : ℕ) := (2*q)^d

/-- Cost envelope for row chunks at depth `d`. -/
def rect (m d : ℕ) := ((m : ℝ) + 2^d)*q^d

/-- Cost of a product or an entry pass at the given growth factor. -/
def charge : Operation → ℝ
  | .product m d => chunks m d * square q d
  | .entries n => n

/-- Total cost of an operation list. -/
def cost (ops : List Operation) := (ops.map (charge q)).sum

@[simp] theorem cost_append (a b : List Operation) :
    cost q (a ++ b) = cost q a + cost q b := by simp [cost]

@[simp] theorem cost_entries (n : ℕ) :
    cost q [.entries n] = (n : ℝ) := by simp [cost,charge]

@[simp] theorem cost_product (m d : ℕ) :
    cost q [.product m d] = chunks m d * square q d := by simp [cost,charge]

variable {q} {m n d : ℕ}

theorem chunks_capacity (m d : ℕ) : chunks m d * 2^d ≤ m+2^d := by
  unfold chunks
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem product_le (hq : 2 ≤ q) (m d : ℕ) :
    cost q [.product m d] ≤ rect q m d := by
  rw [cost_product,square,mul_pow,← mul_assoc]
  have hc : (chunks m d : ℝ) * 2^d ≤ (m : ℝ)+2^d := by
    exact_mod_cast chunks_capacity m d
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)

theorem product_le_square (hq : 2 ≤ q) (h : m ≤ 2^d) :
    cost q [.product m d] ≤ 2 * square q d := by
  refine (product_le hq m d).trans ?_
  have h' : (m : ℝ) ≤ 2^d := by exact_mod_cast h
  rw [rect,square,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

theorem square_le_rect (hq : 2 ≤ q) (m d : ℕ) :
    square q d ≤ rect q m d := by
  rw [square,mul_pow,rect]
  exact mul_le_mul_of_nonneg_right (by simp) (pow_nonneg (by linarith) _)

theorem square_entries_le (hq : 2 ≤ q) (h : n ≤ 2^(d+1)) :
    cost q [.entries (n^2)] ≤ 4 * square q d := by
  have hh : (n : ℝ) ≤ 2^d * 2 := by
    have : (n : ℝ) ≤ 2^(d+1) := by exact_mod_cast h
    rwa [pow_succ] at this
  rw [cost_entries,square,mul_pow,Nat.cast_pow]
  calc
    _ ≤ ((2:ℝ)^d * 2)^2 := pow_le_pow_left₀ (by positivity) hh _
    _ = 4 * (2^d * 2^d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _) (by positivity))
      (by norm_num)

theorem clear_entries_le (hq : 2 ≤ q) (m d : ℕ) :
    cost q [.entries (5*(m + 2^d)*2^d)] ≤ 5 * rect q m d := by
  rw [cost_entries,rect,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _) (by positivity)

theorem square_step (hq : 2 ≤ q) (d : ℕ) : 4*square q d ≤ square q (d+1) := by
  have hp : 0 ≤ q := by linarith
  rw [square,square,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem rect_step (hq : 2 ≤ q) (m d : ℕ) : q*rect q m d ≤ rect q m (d+1) := by
  have hp : 0 ≤ q := by linarith
  rw [rect,rect,pow_succ,pow_succ,mul_comm q,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ 2^d by positivity])
    (by positivity)

end TopComb.PresentationReduction
