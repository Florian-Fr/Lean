module

public import TopComb.CliffordClasses.Excision

/-!
# The product formula for the classes of graded bundles with an odd operator

For two data `(E, Γ, D, f, p)` and `(E', Γ', D', f', p')` on `X` as in `TopComb.OddFamily`, the
operator `D ⊗ Γ' + 1 ⊗ D'` of `E ⊗ E'` is odd for the grading `Γ ⊗ Γ'` and has the square `f + f'`.
With the function `min(p, p')` they form the product data.

* `OddFamily.prod`: the product data;
* `OddFamily.toK_prod`: **the product formula**: the class of the product data is the product of the
  classes in `K(X)`.

## The proof

Let `R' = (p' Γ' + D') / r'`, `r' = √(p'² + f')`, and let `e`, `n`, `q` be the projections onto
`R'⁺`, `E'⁻`, `E'⁺`. The product of the classes is the class of `E ⊗ (R'⁺ ⊕ E'⁻)` with the operator
`D ⊗ (1, -1)` and the function `p`. The operator `(0, e n; n e, 0)` of `R'⁺ ⊕ E'⁻` is odd with a
scalar square, which is positive where `p' ≤ 0` or `f' > 0`; it may be added, and then `p` may be
replaced by `min(p, p')`. The operator is multiplied by a function such that `(q e, v n)`,
`v² = (r' + p') / 2r'`, takes it to `D'`; this map to `E ⊗ E'` is an isomorphism where `p' ≥ 0`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TopComb

open KTheory

/-! ### Two involutions -/

section TwoInvolutions

variable {κ : Type*} [Fintype κ]

/-- For two involutions `A`, `B` with `A B + B A = 2 c` the projections `a = (1 + A) / 2` and
`b = (1 + B) / 2` satisfy `a b a = (1 + c) / 2 · a`. -/
theorem half_mul_half_mul_half {P A B : Matrix κ κ ℂ} {c : ℝ} (hA : A * A = P) (hPA : P * A = A)
    (hAP : A * P = A) (hPB : P * B = B) (hBP : B * P = B) (h : A * B + B * A = (2 * c) • P) :
    ((2⁻¹ : ℝ) • (P + A)) * ((2⁻¹ : ℝ) • (P + B)) * ((2⁻¹ : ℝ) • (P + A)) =
      (2⁻¹ * (1 + c)) • ((2⁻¹ : ℝ) • (P + A)) := by
  have hP : P * P = P := by rw [← hA, Matrix.mul_assoc, hA, hAP, hA]
  have h₁ : B * A = (2 * c) • P - A * B := by rw [← h, add_sub_cancel_left]
  have h₂ : A * B * A = (2 * c) • A - B := by
    rw [Matrix.mul_assoc, h₁, Matrix.mul_sub, Matrix.mul_smul, hAP, ← Matrix.mul_assoc, hA, hPB]
  have h₃ : A * B * P = A * B := by rw [Matrix.mul_assoc, hBP]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hP, hPA, hAP, hPB,
    hBP, hA, h₂, h₃, h₁]
  module

omit [Fintype κ] in
theorem self_eq_neg_iff {A : Matrix κ κ ℂ} : A = -A ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero]⟩
  have h' : (2 : ℝ) • A = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel A
  exact (smul_eq_zero.1 h').resolve_left two_ne_zero

end TwoInvolutions

namespace OddFamily

section Pointwise

variable {X κ : Type} [TopologicalSpace X] [Fintype κ] (F : OddFamily X κ) (x : X)

/-- The number `(r + p) / 2r`, `r = √(p² + f)`. -/
def wt : ℝ := 2⁻¹ * (1 + F.ht x / F.len x)

theorem abs_ht_le_len : |F.ht x| ≤ F.len x := by
  rw [len, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (F.sq_nonneg x))

theorem wt_eq : F.wt x = (F.len x + F.ht x) / (2 * F.len x) := by
  have := (F.len_pos x).ne'
  rw [wt]
  field_simp

theorem one_sub_wt_eq : 1 - F.wt x = (F.len x - F.ht x) / (2 * F.len x) := by
  have := (F.len_pos x).ne'
  rw [wt]
  field_simp
  ring

theorem wt_nonneg : 0 ≤ F.wt x := by
  rw [wt_eq]
  exact div_nonneg (by linarith [neg_abs_le (F.ht x), F.abs_ht_le_len x])
    (by linarith [F.len_pos x])

theorem one_sub_wt_nonneg : 0 ≤ 1 - F.wt x := by
  rw [one_sub_wt_eq]
  exact div_nonneg (by linarith [le_abs_self (F.ht x), F.abs_ht_le_len x])
    (by linarith [F.len_pos x])

theorem wt_pos (h : 0 ≤ F.ht x) : 0 < F.wt x := by
  rw [wt_eq]
  exact div_pos (by linarith [F.len_pos x]) (by linarith [F.len_pos x])

theorem one_sub_wt_pos (h : F.ht x ≤ 0) : 0 < 1 - F.wt x := by
  rw [one_sub_wt_eq]
  exact div_pos (by linarith [F.len_pos x]) (by linarith [F.len_pos x])

/-- `(2r)² · (r + p) / 2r · (r - p) / 2r = f`. -/
theorem four_mul_wt : (2 * F.len x) ^ 2 * F.wt x * (1 - F.wt x) = F.sq x := by
  have h := F.len_sq x
  have := (F.len_pos x).ne'
  have h' : F.sq x = F.len x ^ 2 - F.ht x ^ 2 := by linarith
  rw [one_sub_wt_eq, wt_eq, h']
  field_simp
  ring

theorem continuous_wt : Continuous F.wt :=
  continuous_const.mul (continuous_const.add (F.continuous_ht.div F.continuous_len
    fun x ↦ (F.len_pos x).ne'))

variable [DecidableEq κ]

/-- The eigenbundle `E⁺` of the grading. -/
def even : IdemFamily X κ := F.neg.minus

theorem even_apply : F.even x = (2⁻¹ : ℝ) • (F.pr x + F.gr x) := by
  change (2⁻¹ : ℝ) • (F.pr x + - -F.gr x) = _
  rw [neg_neg]

theorem even_add_minus : F.even x + F.minus x = F.pr x := by
  rw [even_apply, minus_apply]
  module

theorem gr_mul_even : F.gr x * F.even x = F.even x := by
  rw [even_apply, Matrix.mul_smul, Matrix.mul_add, F.gr_mul_pr, F.gr_mul_gr, add_comm]

theorem even_mul_gr : F.even x * F.gr x = F.even x := by
  rw [even_apply, Matrix.smul_mul, Matrix.add_mul, F.pr_mul_gr, F.gr_mul_gr, add_comm]

theorem gr_mul_minus : F.gr x * F.minus x = -F.minus x := by
  rw [minus_apply, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, F.gr_mul_pr, F.gr_mul_gr]
  module

theorem minus_mul_gr : F.minus x * F.gr x = -F.minus x := by
  rw [minus_apply, Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, F.pr_mul_gr, F.gr_mul_gr]
  module

theorem pr_mul_even : F.pr x * F.even x = F.even x := by
  rw [← F.gr_mul_gr, Matrix.mul_assoc, gr_mul_even, gr_mul_even]

theorem even_mul_pr : F.even x * F.pr x = F.even x := by
  rw [← F.gr_mul_gr, ← Matrix.mul_assoc, even_mul_gr, even_mul_gr]

theorem pr_mul_minus : F.pr x * F.minus x = F.minus x := by
  rw [← F.gr_mul_gr, Matrix.mul_assoc, gr_mul_minus, Matrix.mul_neg, gr_mul_minus, neg_neg]

theorem minus_mul_pr : F.minus x * F.pr x = F.minus x := by
  rw [← F.gr_mul_gr, ← Matrix.mul_assoc, minus_mul_gr, Matrix.neg_mul, minus_mul_gr, neg_neg]

theorem plus_mul_pr : F.plus x * F.pr x = F.plus x := by
  rw [plus_apply, Matrix.smul_mul, Matrix.add_mul, F.pr_mul_pr, F.inv_mul_pr]

theorem inv_mul_plus : F.inv x * F.plus x = F.plus x := by
  rw [plus_apply, Matrix.mul_smul, Matrix.mul_add, F.inv_mul_pr, F.inv_mul_inv, add_comm]

theorem plus_mul_inv : F.plus x * F.inv x = F.plus x := by
  rw [plus_apply, Matrix.smul_mul, Matrix.add_mul, F.pr_mul_inv, F.inv_mul_inv, add_comm]

theorem even_mul_minus : F.even x * F.minus x = 0 := by
  have h : F.even x * F.minus x = -(F.even x * F.minus x) := by
    conv_lhs => rw [← F.even_mul_gr, Matrix.mul_assoc, gr_mul_minus, Matrix.mul_neg]
  exact self_eq_neg_iff.1 h

theorem minus_mul_even : F.minus x * F.even x = 0 := by
  have h : F.minus x * F.even x = -(F.minus x * F.even x) := by
    conv_lhs => rw [← F.gr_mul_even, ← Matrix.mul_assoc, minus_mul_gr, Matrix.neg_mul]
  exact self_eq_neg_iff.1 h

theorem op_mul_minus : F.op x * F.minus x = F.even x * F.op x := by
  rw [minus_apply, even_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, F.op_mul_pr, F.pr_mul_op, F.gr_mul_op]

theorem minus_mul_op : F.minus x * F.op x = F.op x * F.even x := by
  rw [minus_apply, even_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.neg_mul, F.op_mul_pr, F.pr_mul_op, F.gr_mul_op, neg_neg]

theorem plus_even_plus : F.plus x * F.even x * F.plus x = F.wt x • F.plus x := by
  rw [plus_apply, even_apply]
  exact half_mul_half_mul_half (F.inv_mul_inv x) (F.pr_mul_inv x) (F.inv_mul_pr x) (F.pr_mul_gr x)
    (F.gr_mul_pr x) (F.inv_mul_gr_add x)

theorem even_plus_even : F.even x * F.plus x * F.even x = F.wt x • F.even x := by
  rw [plus_apply, even_apply]
  exact half_mul_half_mul_half (F.gr_mul_gr x) (F.pr_mul_gr x) (F.gr_mul_pr x) (F.pr_mul_inv x)
    (F.inv_mul_pr x) ((add_comm _ _).trans (F.inv_mul_gr_add x))

theorem plus_minus_plus : F.plus x * F.minus x * F.plus x = (1 - F.wt x) • F.plus x := by
  have h : F.minus x = F.pr x - F.even x := by rw [← F.even_add_minus, add_sub_cancel_left]
  rw [h, Matrix.mul_sub, Matrix.sub_mul, plus_mul_pr, F.plus.mul_self, plus_even_plus, sub_smul,
    one_smul]

theorem minus_plus_minus : F.minus x * F.plus x * F.minus x = (1 - F.wt x) • F.minus x := by
  have h : F.minus x = (2⁻¹ : ℝ) • (F.pr x + -F.gr x) := rfl
  have h' : 1 - F.wt x = 2⁻¹ * (1 + -(F.ht x / F.len x)) := by
    rw [wt]
    ring
  rw [h, h', plus_apply]
  refine half_mul_half_mul_half (by rw [neg_mul_neg, F.gr_mul_gr]) (F.neg.pr_mul_gr x)
    (F.neg.gr_mul_pr x) (F.pr_mul_inv x) (F.inv_mul_pr x) ?_
  rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_add, add_comm, F.inv_mul_gr_add]
  module

omit [DecidableEq κ] in
theorem two_len_wt : 2 * F.len x * F.wt x = F.len x + F.ht x := by
  have := (F.len_pos x).ne'
  rw [wt_eq]
  field_simp

/-- `D q e = (r + p) n e`. -/
theorem op_mul_even_mul_plus : F.op x * F.even x * F.plus x =
    (2 * F.len x * F.wt x) • (F.minus x * F.plus x) := by
  rw [two_len_wt, ← minus_mul_op, Matrix.mul_assoc, F.op_eq, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, inv_mul_plus, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, minus_mul_gr, Matrix.neg_mul]
  module

/-- `e q D = (r + p) e n`. -/
theorem plus_mul_even_mul_op : F.plus x * F.even x * F.op x =
    (2 * F.len x * F.wt x) • (F.plus x * F.minus x) := by
  rw [two_len_wt, Matrix.mul_assoc, ← op_mul_minus, ← Matrix.mul_assoc, F.op_eq, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, plus_mul_inv, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_assoc _ (F.gr x), gr_mul_minus, Matrix.mul_neg]
  module

/-- `D n = 2 r q e n`. -/
theorem op_mul_minus_eq : F.op x * F.minus x =
    (2 * F.len x) • (F.even x * F.plus x * F.minus x) := by
  have h : F.even x * F.plus x * F.minus x = (2⁻¹ : ℝ) • (F.even x * F.inv x * F.minus x) := by
    rw [plus_apply, Matrix.mul_smul, Matrix.mul_add, even_mul_pr, Matrix.smul_mul, Matrix.add_mul,
      even_mul_minus, zero_add]
  have h' : F.op x * F.minus x = F.even x * F.op x * F.minus x := by
    rw [← op_mul_minus, Matrix.mul_assoc, F.minus.mul_self]
  rw [h, h', F.op_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, even_mul_gr, even_mul_minus]
  module

/-- `n D = 2 r n e q`. -/
theorem minus_mul_op_eq : F.minus x * F.op x =
    (2 * F.len x) • (F.minus x * F.plus x * F.even x) := by
  have h : F.minus x * F.plus x * F.even x = (2⁻¹ : ℝ) • (F.minus x * F.inv x * F.even x) := by
    rw [plus_apply, Matrix.mul_smul, Matrix.mul_add, minus_mul_pr, Matrix.smul_mul, Matrix.add_mul,
      minus_mul_even, zero_add]
  have h' : F.minus x * F.op x = F.minus x * F.op x * F.even x := by
    rw [minus_mul_op, Matrix.mul_assoc, F.even.mul_self]
  rw [h, h', F.op_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, minus_mul_gr, Matrix.neg_mul, minus_mul_even]
  module

end Pointwise

/-! ### The product data -/

section Prod

variable {X ι κ : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (F : OddFamily X ι) (F' : OddFamily X κ)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem kronecker_neg_eq (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) :=
  Matrix.ext fun _ _ ↦ mul_neg _ _

section Juxtapose

variable {l m n : Type*}

theorem smul_fromCols' (a : ℝ) (A : Matrix l m ℂ) (B : Matrix l n ℂ) :
    a • fromCols A B = fromCols (a • A) (a • B) := Matrix.ext fun _ j ↦ by cases j <;> rfl

theorem smul_fromRows' (a : ℝ) (A : Matrix m l ℂ) (B : Matrix n l ℂ) :
    a • fromRows A B = fromRows (a • A) (a • B) := Matrix.ext fun i _ ↦ by cases i <;> rfl

theorem fromCols_add' (A A' : Matrix l m ℂ) (B B' : Matrix l n ℂ) :
    fromCols A B + fromCols A' B' = fromCols (A + A') (B + B') :=
  Matrix.ext fun _ j ↦ by cases j <;> rfl

theorem fromRows_add' (A A' : Matrix m l ℂ) (B B' : Matrix n l ℂ) :
    fromRows A B + fromRows A' B' = fromRows (A + A') (B + B') :=
  Matrix.ext fun i _ ↦ by cases i <;> rfl

end Juxtapose

/-- **The product data** `(E ⊗ E', Γ ⊗ Γ', D ⊗ Γ' + 1 ⊗ D', f + f', min(p, p'))`. -/
def prod : OddFamily X (ι × κ) where
  pr x := F.pr x ⊗ₖ F'.pr x
  gr x := F.gr x ⊗ₖ F'.gr x
  op x := F.op x ⊗ₖ F'.gr x + F.pr x ⊗ₖ F'.op x
  sq x := F.sq x + F'.sq x
  ht x := min (F.ht x) (F'.ht x)
  continuous_pr := MvNEquiv.continuous_kronecker F.continuous_pr F'.continuous_pr
  continuous_gr := MvNEquiv.continuous_kronecker F.continuous_gr F'.continuous_gr
  continuous_op := (MvNEquiv.continuous_kronecker F.continuous_op F'.continuous_gr).add
    (MvNEquiv.continuous_kronecker F.continuous_pr F'.continuous_op)
  continuous_sq := F.continuous_sq.add F'.continuous_sq
  continuous_ht := F.continuous_ht.min F'.continuous_ht
  gr_mul_gr x := by rw [← mul_kronecker_mul, F.gr_mul_gr, F'.gr_mul_gr]
  pr_mul_gr x := by rw [← mul_kronecker_mul, F.pr_mul_gr, F'.pr_mul_gr]
  gr_mul_pr x := by rw [← mul_kronecker_mul, F.gr_mul_pr, F'.gr_mul_pr]
  pr_mul_op x := by
    rw [Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_op, F'.pr_mul_gr,
      F.pr_mul_pr, F'.pr_mul_op]
  op_mul_pr x := by
    rw [Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.op_mul_pr, F'.gr_mul_pr,
      F.pr_mul_pr, F'.op_mul_pr]
  gr_mul_op x := by
    rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, F.gr_mul_op, F'.gr_mul_op, F.gr_mul_pr, F.pr_mul_gr,
      neg_kronecker_eq, kronecker_neg_eq, neg_add]
  op_mul_op x := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, F.op_mul_op, F.op_mul_pr, F.pr_mul_op, F.pr_mul_pr,
      F'.gr_mul_gr, F'.gr_mul_op, F'.op_mul_op, smul_kronecker, kronecker_smul, kronecker_neg_eq]
    module
  sq_nonneg x := add_nonneg (F.sq_nonneg x) (F'.sq_nonneg x)
  pos x := by
    have h₁ := F.pos x
    have h₂ := F'.pos x
    have h₃ := F.sq_nonneg x
    have h₄ := F'.sq_nonneg x
    rcases min_choice (F.ht x) (F'.ht x) with h | h <;> rw [h] <;> linarith

variable [CompactSpace X]

/-- **The product formula.** The class of the product data is the product of the classes. -/
theorem toK_prod : (F.prod F').toK = F.toK * F'.toK := by
  let S := (F.twist F'.plus).sum (F.twist F'.minus).neg (fun _ ↦ rfl) fun _ ↦ rfl
  have hS : S.toK = F.toK * F'.toK := by
    rw [show S.toK = _ from toK_sum _ _ _ _, toK_neg, toK_twist, toK_twist,
      show F'.toK = F'.plus.toK - F'.minus.toK from rfl, mul_sub, sub_eq_add_neg]
  let J : S.Extra :=
    { op := fun x ↦ fromBlocks 0 (F.pr x ⊗ₖ (F'.plus x * F'.minus x))
        (F.pr x ⊗ₖ (F'.minus x * F'.plus x)) 0
      sq := fun x ↦ 1 - F'.wt x
      continuous_op := continuous_const.matrix_fromBlocks
        (MvNEquiv.continuous_kronecker F.continuous_pr
          (F'.plus.continuous.matrix_mul F'.minus.continuous))
        (MvNEquiv.continuous_kronecker F.continuous_pr
          (F'.minus.continuous.matrix_mul F'.plus.continuous)) continuous_const
      continuous_sq := continuous_const.sub F'.continuous_wt
      pr_mul_op := fun x ↦ by
        change fromBlocks (F.pr x ⊗ₖ F'.plus x) 0 0 (F.pr x ⊗ₖ F'.minus x) * _ = _
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          ← mul_kronecker_mul, F.pr_mul_pr, ← Matrix.mul_assoc, F'.plus.mul_self,
          F'.minus.mul_self]
      op_mul_pr := fun x ↦ by
        change _ * fromBlocks (F.pr x ⊗ₖ F'.plus x) 0 0 (F.pr x ⊗ₖ F'.minus x) = _
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          ← mul_kronecker_mul, F.pr_mul_pr, Matrix.mul_assoc, F'.plus.mul_self,
          F'.minus.mul_self]
      gr_mul_op := fun x ↦ by
        change fromBlocks (F.gr x ⊗ₖ F'.plus x) 0 0 (-(F.gr x ⊗ₖ F'.minus x)) * _ =
          -(_ * fromBlocks (F.gr x ⊗ₖ F'.plus x) 0 0 (-(F.gr x ⊗ₖ F'.minus x)))
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.neg_mul, Matrix.mul_neg, fromBlocks_neg, neg_neg, neg_zero, ← mul_kronecker_mul,
          F.pr_mul_gr, F.gr_mul_pr]
        rw [Matrix.mul_assoc _ (F'.minus x), F'.minus.mul_self, ← Matrix.mul_assoc,
          F'.plus.mul_self, ← Matrix.mul_assoc, F'.minus.mul_self, Matrix.mul_assoc _ (F'.plus x),
          F'.plus.mul_self]
      op_mul_op := fun x ↦ by
        change _ = (1 - F'.wt x) • fromBlocks (F.pr x ⊗ₖ F'.plus x) 0 0 (F.pr x ⊗ₖ F'.minus x)
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          ← mul_kronecker_mul, F.pr_mul_pr, fromBlocks_smul, smul_zero]
        have h₁ : F'.plus x * F'.minus x * (F'.minus x * F'.plus x) =
            (1 - F'.wt x) • F'.plus x := by
          rw [← F'.plus_minus_plus, Matrix.mul_assoc, ← Matrix.mul_assoc (F'.minus x),
            F'.minus.mul_self, ← Matrix.mul_assoc]
        have h₂ : F'.minus x * F'.plus x * (F'.plus x * F'.minus x) =
            (1 - F'.wt x) • F'.minus x := by
          rw [← F'.minus_plus_minus, Matrix.mul_assoc, ← Matrix.mul_assoc (F'.plus x),
            F'.plus.mul_self, ← Matrix.mul_assoc]
        rw [h₁, h₂, kronecker_smul, kronecker_smul]
      anti := fun x ↦ by
        change fromBlocks (F.op x ⊗ₖ F'.plus x) 0 0 (-(F.op x ⊗ₖ F'.minus x)) * _ +
          _ * fromBlocks (F.op x ⊗ₖ F'.plus x) 0 0 (-(F.op x ⊗ₖ F'.minus x)) = 0
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.neg_mul, Matrix.mul_neg, fromBlocks_add, ← mul_kronecker_mul, F.pr_mul_op,
          F.op_mul_pr]
        rw [Matrix.mul_assoc _ (F'.minus x), F'.minus.mul_self, ← Matrix.mul_assoc,
          F'.plus.mul_self, ← Matrix.mul_assoc, F'.minus.mul_self, Matrix.mul_assoc _ (F'.plus x),
          F'.plus.mul_self, add_neg_cancel, neg_add_cancel, neg_zero, fromBlocks_zero]
      sq_nonneg := F'.one_sub_wt_nonneg }
  have eqe (x) : F'.plus x * F'.even x * (F'.even x * F'.plus x) =
      F'.plus x * F'.even x * F'.plus x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F'.even x), F'.even.mul_self, ← Matrix.mul_assoc]
  have qeq (x) : F'.even x * F'.plus x * (F'.plus x * F'.even x) =
      F'.even x * F'.plus x * F'.even x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F'.plus x), F'.plus.mul_self, ← Matrix.mul_assoc]
  have hJ (x) : J.sq x = 1 - F'.wt x := rfl
  have hSs (x) : S.sq x = F.sq x := rfl
  have hSh (x) : S.ht x = F.ht x := rfl
  let m : C(X, ℝ) := ⟨fun x ↦ min (F.ht x) (F'.ht x), F.continuous_ht.min F'.continuous_ht⟩
  let v : C(X, ℝ) := ⟨fun x ↦ √(F'.wt x), F'.continuous_wt.sqrt⟩
  let s : C(X, ℝ) := ⟨fun x ↦ 2 * F'.len x * √(F'.wt x),
    (continuous_const.mul F'.continuous_len).mul F'.continuous_wt.sqrt⟩
  have hv (x) : v x * v x = F'.wt x := Real.mul_self_sqrt (F'.wt_nonneg x)
  have hsv (x) : s x = 2 * F'.len x * v x := rfl
  have hs2 (x) : s x ^ 2 * (1 - F'.wt x) = F'.sq x := by
    rw [← F'.four_mul_wt x, ← hv, hsv]
    ring
  -- positivity along the two segments
  have key₁ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (x : X) :
      0 < ((1 - t) * F.ht x + t * m x) ^ 2 + (F.sq x + t ^ 2 * (1 - F'.wt x)) := by
    have hf := F.sq_nonneg x
    have hj := F'.one_sub_wt_nonneg x
    rcases hf.eq_or_lt with hf0 | hf0
    swap
    · positivity
    have hp : F.ht x ≠ 0 := fun h ↦ by
      have := F.pos x
      rw [h, ← hf0] at this
      norm_num at this
    rcases h₀.eq_or_lt with rfl | ht
    · rw [sub_zero, one_mul, zero_mul, add_zero]
      positivity
    rcases le_or_gt (F'.ht x) 0 with h' | h'
    · have := F'.one_sub_wt_pos x h'
      positivity
    · have hq : (1 - t) * F.ht x + t * m x ≠ 0 := by
        change (1 - t) * F.ht x + t * min (F.ht x) (F'.ht x) ≠ 0
        rcases lt_or_gt_of_ne hp with h | h
        · rw [min_eq_left (h.le.trans h'.le)]
          exact fun h0 ↦ hp (by linarith)
        · have h3 : 0 < min (F.ht x) (F'.ht x) := lt_min h h'
          exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h.le) (mul_pos ht h3)).ne'
      positivity
  have key₂ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (x : X) :
      0 < m x ^ 2 + (F.sq x + ((1 - t) + t * s x) ^ 2 * (1 - F'.wt x)) := by
    have hf := F.sq_nonneg x
    have hj := F'.one_sub_wt_nonneg x
    have hl := F'.len_pos x
    rcases hf.eq_or_lt with hf0 | hf0
    swap
    · positivity
    have hp : F.ht x ≠ 0 := fun h ↦ by
      have := F.pos x
      rw [h, ← hf0] at this
      norm_num at this
    by_cases hm : m x = 0
    · have hp' : F'.ht x = 0 := by
        change min (F.ht x) (F'.ht x) = 0 at hm
        rcases min_choice (F.ht x) (F'.ht x) with h | h
        · exact absurd (h.symm.trans hm) hp
        · exact h.symm.trans hm
      have h₃ := F'.one_sub_wt_pos x hp'.le
      have h₄ : 0 < s x := mul_pos (by linarith) (Real.sqrt_pos.2 (F'.wt_pos x hp'.ge))
      have h₅ : 0 < (1 - t) + t * s x := by
        rcases h₀.eq_or_lt with rfl | ht
        · norm_num
        · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos ht h₄)
      positivity
    · positivity
  have h₁ (x) : 0 < m x ^ 2 + ((1 : C(X, ℝ)) x ^ 2 * S.sq x + (1 : C(X, ℝ)) x ^ 2 * J.sq x) := by
    refine (key₁ 1 zero_le_one le_rfl x).trans_eq ?_
    rw [hSs, hJ, ContinuousMap.one_apply]
    ring
  have h₂ (x) : 0 < m x ^ 2 + ((1 : C(X, ℝ)) x ^ 2 * S.sq x + s x ^ 2 * J.sq x) := by
    refine (key₂ 1 zero_le_one le_rfl x).trans_eq ?_
    rw [hSs, hJ, ContinuousMap.one_apply]
    ring
  rw [← hS, toK_eq_toK_vary J h₁ fun t ht₀ ht₁ x ↦ ?_, toK_vary J h₁ h₂ fun t ht₀ ht₁ x ↦ ?_]
  · -- the comparison with the product data
    refine (toK_eq_of_intertwine _ (F.prod F')
      ⟨fun x ↦ fromCols (F.pr x ⊗ₖ (F'.even x * F'.plus x)) (v x • (F.pr x ⊗ₖ F'.minus x)),
        continuous_fromCols (MvNEquiv.continuous_kronecker F.continuous_pr
          (F'.even.continuous.matrix_mul F'.plus.continuous))
          (v.continuous.smul (MvNEquiv.continuous_kronecker F.continuous_pr F'.minus.continuous))⟩
      ⟨fun x ↦ fromRows (F.pr x ⊗ₖ (F'.plus x * F'.even x)) (v x • (F.pr x ⊗ₖ F'.minus x)),
        continuous_fromRows (MvNEquiv.continuous_kronecker F.continuous_pr
          (F'.plus.continuous.matrix_mul F'.even.continuous))
          (v.continuous.smul (MvNEquiv.continuous_kronecker F.continuous_pr F'.minus.continuous))⟩
      ⟨F'.wt, F'.continuous_wt⟩ F'.wt_nonneg (fun x hx _ ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
      (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
      (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ rfl).symm
    · exact F'.wt_pos x (le_trans hx (min_le_right _ _))
    · change fromRows _ _ * fromCols _ _ = F'.wt x • fromBlocks (F.pr x ⊗ₖ F'.plus x) 0 0
        (F.pr x ⊗ₖ F'.minus x)
      rw [fromRows_mul_fromCols, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        F.pr_mul_pr, F'.minus.mul_self, eqe, F'.plus_even_plus, ← Matrix.mul_assoc,
        F'.minus_mul_even, Matrix.zero_mul, Matrix.mul_assoc, F'.even_mul_minus, Matrix.mul_zero,
        kronecker_zero, smul_zero, smul_smul, hv, kronecker_smul, fromBlocks_smul, smul_zero]
    · change fromCols _ _ * fromRows _ _ = F'.wt x • (F.pr x ⊗ₖ F'.pr x)
      rw [fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, F.pr_mul_pr, F'.minus.mul_self, qeq, F'.even_plus_even, smul_smul, hv,
        kronecker_smul, ← smul_add, ← kronecker_add, F'.even_add_minus]
    · change fromCols _ _ * fromBlocks (F.pr x ⊗ₖ F'.plus x) 0 0 (F.pr x ⊗ₖ F'.minus x) = _
      rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
        Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_pr, F'.minus.mul_self,
        Matrix.mul_assoc, F'.plus.mul_self]
      rfl
    · change (F.pr x ⊗ₖ F'.pr x) * fromCols _ _ = _
      rw [mul_fromCols, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_pr,
        F'.pr_mul_minus, ← Matrix.mul_assoc, F'.pr_mul_even]
      rfl
    · change fromBlocks (F.pr x ⊗ₖ F'.plus x) 0 0 (F.pr x ⊗ₖ F'.minus x) * fromRows _ _ = _
      rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_pr, F'.minus.mul_self,
        ← Matrix.mul_assoc, F'.plus.mul_self]
      rfl
    · change fromRows _ _ * (F.pr x ⊗ₖ F'.pr x) = _
      rw [fromRows_mul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_pr,
        F'.minus_mul_pr, Matrix.mul_assoc, F'.even_mul_pr]
      rfl
    · change fromCols _ _ * fromBlocks (F.gr x ⊗ₖ F'.plus x) 0 0 (-(F.gr x ⊗ₖ F'.minus x)) =
        (F.gr x ⊗ₖ F'.gr x) * fromCols _ _
      rw [fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, Matrix.mul_zero, add_zero,
        zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_gr, F.gr_mul_pr,
        F'.minus.mul_self, F'.gr_mul_minus, kronecker_neg_eq, ← Matrix.mul_assoc, F'.gr_mul_even,
        Matrix.mul_assoc, F'.plus.mul_self]
    · change fromBlocks (F.gr x ⊗ₖ F'.plus x) 0 0 (-(F.gr x ⊗ₖ F'.minus x)) * fromRows _ _ =
        fromRows _ _ * (F.gr x ⊗ₖ F'.gr x)
      rw [fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
        zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, F.pr_mul_gr, F.gr_mul_pr,
        F'.minus.mul_self, F'.minus_mul_gr, kronecker_neg_eq, ← Matrix.mul_assoc,
        F'.plus.mul_self, Matrix.mul_assoc, F'.even_mul_gr]
    · change fromCols _ _ * ((1 : ℝ) • fromBlocks (F.op x ⊗ₖ F'.plus x) 0 0
          (-(F.op x ⊗ₖ F'.minus x)) + s x • fromBlocks 0 (F.pr x ⊗ₖ (F'.plus x * F'.minus x))
          (F.pr x ⊗ₖ (F'.minus x * F'.plus x)) 0) =
        (F.op x ⊗ₖ F'.gr x + F.pr x ⊗ₖ F'.op x) * fromCols _ _
      have h₁ : F'.even x * F'.plus x * F'.plus x = F'.even x * F'.plus x := by
        rw [Matrix.mul_assoc, F'.plus.mul_self]
      rw [one_smul, Matrix.mul_add, Matrix.mul_smul, fromCols_mul_fromBlocks,
        fromCols_mul_fromBlocks, Matrix.add_mul, mul_fromCols, mul_fromCols]
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_neg, ← mul_kronecker_mul, F.pr_mul_op, F.op_mul_pr, F.pr_mul_pr,
        ← Matrix.mul_assoc, h₁, F'.minus.mul_self, F'.gr_mul_even, F'.gr_mul_minus,
        F'.op_mul_even_mul_plus,
        F'.op_mul_minus_eq, smul_fromCols', fromCols_add', kronecker_neg_eq, kronecker_smul,
        smul_smul, smul_neg]
      rw [hsv, mul_assoc _ (v x) (v x), hv, mul_comm (v x)]
    · change ((1 : ℝ) • fromBlocks (F.op x ⊗ₖ F'.plus x) 0 0
          (-(F.op x ⊗ₖ F'.minus x)) + s x • fromBlocks 0 (F.pr x ⊗ₖ (F'.plus x * F'.minus x))
          (F.pr x ⊗ₖ (F'.minus x * F'.plus x)) 0) * fromRows _ _ =
        fromRows _ _ * (F.op x ⊗ₖ F'.gr x + F.pr x ⊗ₖ F'.op x)
      have h₁ : F'.plus x * F'.even x * F'.gr x = F'.plus x * F'.even x := by
        rw [Matrix.mul_assoc, F'.even_mul_gr]
      have h₂ : F'.minus x * F'.plus x * F'.plus x = F'.minus x * F'.plus x := by
        rw [Matrix.mul_assoc, F'.plus.mul_self]
      have h₃ : F'.plus x * F'.minus x * F'.minus x = F'.plus x * F'.minus x := by
        rw [Matrix.mul_assoc, F'.minus.mul_self]
      rw [one_smul, Matrix.add_mul, Matrix.smul_mul, fromBlocks_mul_fromRows,
        fromBlocks_mul_fromRows, Matrix.mul_add, fromRows_mul, fromRows_mul]
      simp only [Matrix.zero_mul, add_zero, zero_add, smul_zero, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.neg_mul, ← mul_kronecker_mul, F.pr_mul_op, F.op_mul_pr, F.pr_mul_pr,
        ← Matrix.mul_assoc, h₁, h₂, h₃, F'.plus.mul_self,
        F'.minus.mul_self, F'.minus_mul_gr, F'.plus_mul_even_mul_op,
        F'.minus_mul_op_eq, smul_fromRows', fromRows_add', kronecker_neg_eq, kronecker_smul,
        smul_smul, smul_neg]
      rw [hsv, mul_assoc _ (v x) (v x), hv, mul_comm (v x)]
    · change F.sq x + F'.sq x = (1 : ℝ) ^ 2 * F.sq x + s x ^ 2 * (1 - F'.wt x)
      rw [hs2, one_pow, one_mul]
  · refine (key₂ t ht₀ ht₁ x).trans_eq ?_
    rw [hSs, hJ, ContinuousMap.one_apply]
    ring
  · refine (key₁ t ht₀ ht₁ x).trans_eq ?_
    rw [hSs, hJ, hSh, ContinuousMap.one_apply]
    ring

end Prod

end OddFamily

end TopComb
