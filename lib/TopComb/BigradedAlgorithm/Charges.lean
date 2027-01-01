module

public import TopComb.PresentationReduction.Complexity
public import TopComb.BigradedAlgorithm.Nullspace

/-! # Charges for the matrix operations used in the presentation algorithm -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

namespace Work

variable [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  {ω : ℝ} {n : ℕ}

theorem expand (h : 0 < n) (ω : ℝ) :
    (n : ℝ) * n ^ (ω - 1) = (n : ℝ) ^ ω := by
  rw [mul_comm, ← Real.rpow_add_one (by positivity : (n : ℝ) ≠ 0), sub_add_cancel]

/-- The actual reduction trace with the basis change retained. -/
def column (ω : ℝ) (A : Matrix I J K) := cost (scale ω) (oneParam A true).ops

theorem column_le (h : 2 < ω) (hn : 0 < n) (A : Matrix I J K)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    column ω A ≤ 2 * constant ω * n ^ ω := by
  refine (oneParam_tall A true h hn hi hj).trans_eq ?_
  rw [← expand hn ω]
  ring

/-- Trace of the triangular inverse with minimum dyadic capacity. -/
def inversion (ω : ℝ) (A : Matrix I I K) (ha : Triangular A) :=
  cost (scale ω) (invert (depth (Fintype.card I)) A ha (capacity _)).ops

/-- The division-and-product inverse computes the inverse used in the formula. -/
theorem invert_spec (A : Matrix I I K) (ha : Triangular A) :
    (invert (depth (Fintype.card I)) A ha (capacity _)).value.val = inverse A := by
  let R := (invert (depth (Fintype.card I)) A ha (capacity _)).value
  have hi : Function.Injective A.mulVec :=
    mulVec_injective_iff_isUnit.mpr (triangular_unit fun i =>
      ⟨ha.diag i, fun k hk => ha.upper k i hk⟩)
  apply Matrix.ext_of_mulVec_single
  intro j
  apply hi
  rw [inverse_right hi, mulVec_mulVec, R.property, one_mulVec]

theorem dyadic_le (h : 2 < ω) (hn : 0 < n) {m : ℕ} (hm : m ≤ n) :
    square (scale ω) (depth m) ≤ (2 : ℝ) ^ ω * n ^ ω := by
  rw [square_spec, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast depth_le hn hm) (by linarith)

theorem inversion_le (h : 2 < ω) (hn : 0 < n) (A : Matrix I I K) (ha : Triangular A)
    (hi : Fintype.card I ≤ n) : inversion ω A ha ≤ 4 * 2 ^ ω * n ^ ω := by
  rw [mul_assoc]
  exact (invert_cost (scale_gt h).le _ _ ha _).trans
    (mul_le_mul_of_nonneg_left (dyadic_le h hn hi) (by norm_num))

/-- One padded product with all dimensions bounded by `n`. -/
def product (ω : ℝ) (n : ℕ) := cost (scale ω) [.product n (depth n)]

theorem product_le (h : 2 < ω) (hn : 0 < n) :
    product ω n ≤ 2 * 2 ^ ω * n ^ ω := by
  have hc : chunks n (depth n) ≤ 2 := by
    have hs := capacity n
    have hp : 0 < 2 ^ depth n := by positivity
    have hx := (Nat.div_lt_iff_lt_mul hp).mpr (show n < 2 * 2 ^ depth n by omega)
    unfold chunks
    omega
  rw [product, cost_product, mul_assoc]
  exact mul_le_mul (by exact_mod_cast hc) (dyadic_le h hn le_rfl)
    (by rw [square_spec]; positivity) (by norm_num)

end Work

end TopComb.BigradedAlgorithm
