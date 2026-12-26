module

public import TopComb.KTheory.Clutching.Class

/-!
# Classes of graded bundles with an odd operator

Let `E` be a complex vector bundle over `X` with a grading `Γ` and an odd operator `D` whose square
is a function `f ≥ 0`, and let `p` be a real function on `X` with `p² + f > 0`. Then
`R = (p Γ + D) / √(p² + f)` is an involution of `E`, and the difference of the classes of the
eigenbundles `R⁺` and `Γ⁻` is a class in `K(X)`.

* `TopComb.OddFamily X ι`: the data `(E, Γ, D, f, p)`, as families of matrices;
* `TopComb.OddFamily.toK`: **the class** `[R⁺] - [Γ⁻]`;
* `OddFamily.toK_comp`, `OddFamily.toK_sum`, `OddFamily.toK_neg`, `OddFamily.toK_twist`: pullbacks,
  direct sums, the change of the signs of `Γ` and `D`, and tensor products with bundles;
* `OddFamily.toK_congr`: isomorphic data have the same class;
* `OddFamily.vary`, `OddFamily.toK_vary`: invariance under deformations of `p` and `D`, where a
  second odd operator that anticommutes with `D` may be added;
* `OddFamily.toK_eq_zero_of_ht_neg`, `OddFamily.toK_eq_zero_of_sq_pos`: the class vanishes if `p <
  0`, or if `f > 0` where `p ≥ 0`; `OddFamily.toK_of_ht_pos`: it is `[Γ⁺] - [Γ⁻]` if `p > 0`.

See M. F. Atiyah, R. Bott, A. Shapiro, *Clifford modules*, Topology 3 (1964), for classes of graded
bundles with odd operators.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Kronecker unitInterval

namespace TopComb

open KTheory

/-! ### Eigenbundles of involutions -/

section Halves

variable {ι : Type*} [Fintype ι] {P R : Matrix ι ι ℂ}

theorem half_mul_half (h₁ : P * P = P) (h₂ : P * R = R) (h₃ : R * P = R) (h₄ : R * R = P) :
    ((2⁻¹ : ℝ) • (P + R)) * ((2⁻¹ : ℝ) • (P + R)) = (2⁻¹ : ℝ) • (P + R) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₁, h₂, h₃,
    h₄]
  module

theorem half_mul_half_neg (h₁ : P * P = P) (h₂ : P * R = R) (h₃ : R * P = R)
    (h₄ : R * R = P) : ((2⁻¹ : ℝ) • (P + R)) * ((2⁻¹ : ℝ) • (P + -R)) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_neg, Matrix.mul_neg, h₁, h₂, h₃, h₄]
  module

theorem half_neg_mul_half (h₁ : P * P = P) (h₂ : P * R = R) (h₃ : R * P = R)
    (h₄ : R * R = P) : ((2⁻¹ : ℝ) • (P + -R)) * ((2⁻¹ : ℝ) • (P + R)) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.neg_mul, Matrix.neg_mul, h₁, h₂, h₃, h₄]
  module

variable (P R) in
omit [Fintype ι] in
theorem half_add_half :
    (2⁻¹ : ℝ) • (P + R) + (2⁻¹ : ℝ) • (P + -R) = P := by module

theorem diag_mul_diag {κ : Type*} [Fintype κ] (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) :
    fromBlocks A 0 0 C * fromBlocks B 0 0 D = fromBlocks (A * B) 0 0 (C * D) := by
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

omit [Fintype ι] in
theorem neg_kronecker_eq {κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) :=
  Matrix.ext fun _ _ ↦ neg_mul _ _

end Halves

/-- **Graded bundles with an odd operator.** The bundle `E` over `X` is the family of the ranges of
the idempotent matrices `pr`; `gr` is its grading, `op` an odd operator with the square `sq ≥ 0`,
and `ht` is a function with `ht² + sq > 0`. -/
structure OddFamily (X : Type*) [TopologicalSpace X] (ι : Type*) [Fintype ι] where
  /-- The idempotent matrices whose ranges are the fibres. -/
  pr : X → Matrix ι ι ℂ
  /-- The grading. -/
  gr : X → Matrix ι ι ℂ
  /-- The odd operator. -/
  op : X → Matrix ι ι ℂ
  /-- The square of the odd operator. -/
  sq : X → ℝ
  /-- The coefficient of the grading. -/
  ht : X → ℝ
  continuous_pr : Continuous pr
  continuous_gr : Continuous gr
  continuous_op : Continuous op
  continuous_sq : Continuous sq
  continuous_ht : Continuous ht
  gr_mul_gr : ∀ x, gr x * gr x = pr x
  pr_mul_gr : ∀ x, pr x * gr x = gr x
  gr_mul_pr : ∀ x, gr x * pr x = gr x
  pr_mul_op : ∀ x, pr x * op x = op x
  op_mul_pr : ∀ x, op x * pr x = op x
  gr_mul_op : ∀ x, gr x * op x = -(op x * gr x)
  op_mul_op : ∀ x, op x * op x = sq x • pr x
  sq_nonneg : ∀ x, 0 ≤ sq x
  pos : ∀ x, 0 < ht x ^ 2 + sq x

namespace OddFamily

section Basic

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] (F : OddFamily X ι)

theorem pr_mul_pr (x : X) : F.pr x * F.pr x = F.pr x := by
  rw [← F.gr_mul_gr, Matrix.mul_assoc, F.gr_mul_gr, F.gr_mul_pr, F.gr_mul_gr]

/-- The length `√(p² + f)` of the operator `p Γ + D`. -/
def len (x : X) : ℝ := √(F.ht x ^ 2 + F.sq x)

theorem len_pos (x : X) : 0 < F.len x := Real.sqrt_pos.2 (F.pos x)

theorem len_sq (x : X) : F.len x ^ 2 = F.ht x ^ 2 + F.sq x := Real.sq_sqrt (F.pos x).le

theorem continuous_len : Continuous F.len :=
  ((F.continuous_ht.pow 2).add F.continuous_sq).sqrt

/-- The involution `R = (p Γ + D) / √(p² + f)`. -/
def inv (x : X) : Matrix ι ι ℂ := (F.len x)⁻¹ • (F.ht x • F.gr x + F.op x)

theorem continuous_inv : Continuous F.inv :=
  (F.continuous_len.inv₀ fun x ↦ (F.len_pos x).ne').smul
    ((F.continuous_ht.smul F.continuous_gr).add F.continuous_op)

theorem pr_mul_inv (x : X) : F.pr x * F.inv x = F.inv x := by
  rw [inv, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, F.pr_mul_gr, F.pr_mul_op]

theorem inv_mul_pr (x : X) : F.inv x * F.pr x = F.inv x := by
  rw [inv, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, F.gr_mul_pr, F.op_mul_pr]

theorem op_eq (x : X) : F.op x = F.len x • F.inv x - F.ht x • F.gr x := by
  rw [inv, smul_smul, mul_inv_cancel₀ (F.len_pos x).ne', one_smul, add_sub_cancel_left]

theorem inv_mul_inv (x : X) : F.inv x * F.inv x = F.pr x := by
  have h : (F.ht x • F.gr x + F.op x) * (F.ht x • F.gr x + F.op x) = (F.len x ^ 2) • F.pr x := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, F.gr_mul_gr, F.gr_mul_op, F.op_mul_op, F.len_sq]
    module
  rw [inv, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  have h' : (F.len x)⁻¹ * (F.len x)⁻¹ * F.len x ^ 2 = 1 := by
    have := (F.len_pos x).ne'
    field_simp
  rw [h', one_smul]

/-- `R Γ + Γ R = 2 p / √(p² + f)`. -/
theorem inv_mul_gr_add (x : X) :
    F.inv x * F.gr x + F.gr x * F.inv x = (2 * (F.ht x / F.len x)) • F.pr x := by
  rw [inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, F.gr_mul_gr, F.gr_mul_op, div_eq_mul_inv]
  module

/-- The pullback of the data. -/
def comp (g : C(Y, X)) : OddFamily Y ι where
  pr y := F.pr (g y)
  gr y := F.gr (g y)
  op y := F.op (g y)
  sq y := F.sq (g y)
  ht y := F.ht (g y)
  continuous_pr := F.continuous_pr.comp g.continuous
  continuous_gr := F.continuous_gr.comp g.continuous
  continuous_op := F.continuous_op.comp g.continuous
  continuous_sq := F.continuous_sq.comp g.continuous
  continuous_ht := F.continuous_ht.comp g.continuous
  gr_mul_gr _ := F.gr_mul_gr _
  pr_mul_gr _ := F.pr_mul_gr _
  gr_mul_pr _ := F.gr_mul_pr _
  pr_mul_op _ := F.pr_mul_op _
  op_mul_pr _ := F.op_mul_pr _
  gr_mul_op _ := F.gr_mul_op _
  op_mul_op _ := F.op_mul_op _
  sq_nonneg _ := F.sq_nonneg _
  pos _ := F.pos _

/-- The data `(E, -Γ, -D, f, p)`. -/
def neg : OddFamily X ι where
  pr := F.pr
  gr x := -F.gr x
  op x := -F.op x
  sq := F.sq
  ht := F.ht
  continuous_pr := F.continuous_pr
  continuous_gr := F.continuous_gr.neg
  continuous_op := F.continuous_op.neg
  continuous_sq := F.continuous_sq
  continuous_ht := F.continuous_ht
  gr_mul_gr x := by rw [neg_mul_neg, F.gr_mul_gr]
  pr_mul_gr x := by rw [Matrix.mul_neg, F.pr_mul_gr]
  gr_mul_pr x := by rw [Matrix.neg_mul, F.gr_mul_pr]
  pr_mul_op x := by rw [Matrix.mul_neg, F.pr_mul_op]
  op_mul_pr x := by rw [Matrix.neg_mul, F.op_mul_pr]
  gr_mul_op x := by rw [neg_mul_neg, neg_mul_neg, F.gr_mul_op]
  op_mul_op x := by rw [neg_mul_neg, F.op_mul_op]
  sq_nonneg := F.sq_nonneg
  pos := F.pos

theorem inv_neg' (x : X) : F.neg.inv x = -F.inv x := by
  change (F.len x)⁻¹ • (F.ht x • -F.gr x + -F.op x) = -((F.len x)⁻¹ • (F.ht x • F.gr x + F.op x))
  module

end Basic

section Class

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (F : OddFamily X ι)

/-- The eigenbundle `R⁺` of the involution `R = (p Γ + D) / √(p² + f)`. -/
def plus : IdemFamily X ι where
  toFun := ⟨fun x ↦ (2⁻¹ : ℝ) • (F.pr x + F.inv x),
    by
    have h₁ := F.continuous_pr
    have h₂ := F.continuous_inv
    fun_prop⟩
  mul_self x := half_mul_half (F.pr_mul_pr x) (F.pr_mul_inv x) (F.inv_mul_pr x) (F.inv_mul_inv x)

/-- The eigenbundle `E⁻` of the grading. -/
def minus : IdemFamily X ι where
  toFun := ⟨fun x ↦ (2⁻¹ : ℝ) • (F.pr x + -F.gr x),
    by
    have h₁ := F.continuous_pr
    have h₂ := F.continuous_gr
    fun_prop⟩
  mul_self x := half_mul_half (F.pr_mul_pr x) (F.neg.pr_mul_gr x) (F.neg.gr_mul_pr x)
    (F.neg.gr_mul_gr x)

/-- The bundle `E`. -/
def bundle : IdemFamily X ι := ⟨⟨F.pr, F.continuous_pr⟩, F.pr_mul_pr⟩

theorem plus_apply (x : X) : F.plus x = (2⁻¹ : ℝ) • (F.pr x + F.inv x) := rfl

theorem minus_apply (x : X) : F.minus x = (2⁻¹ : ℝ) • (F.pr x + -F.gr x) := rfl

/-- **The class of a graded bundle with an odd operator**, `[R⁺] - [E⁻]`. -/
def toK : K X := F.plus.toK - F.minus.toK

theorem toK_comp (g : C(Y, X)) : (F.comp g).toK = pull g F.toK := by
  rw [toK, toK, map_sub, ← IdemFamily.toK_comp, ← IdemFamily.toK_comp]
  rfl

/-- The classes of complementary idempotents add up. -/
theorem _root_.TopComb.KTheory.IdemFamily.toK_add_of_mul_eq_zero [CompactSpace X]
    (e a b : IdemFamily X ι) (h : ∀ x, a x + b x = e x) (h₁ : ∀ x, a x * b x = 0)
    (h₂ : ∀ x, b x * a x = 0) : a.toK + b.toK = e.toK := by
  rw [← IdemFamily.toK_blockDiag]
  refine (IdemFamily.Equivalent.toK_eq
    ⟨⟨fun x ↦ fromRows (a x) (b x), continuous_fromRows a.continuous b.continuous⟩,
      ⟨fun x ↦ fromCols (a x) (b x), continuous_fromCols a.continuous b.continuous⟩,
      fun x ↦ ⟨?_, ?_⟩⟩).symm
  · change fromRows (a x) (b x) * fromCols (a x) (b x) = fromBlocks (a x) 0 0 (b x)
    rw [fromRows_mul_fromCols, a.mul_self, b.mul_self, h₁, h₂]
  · change fromCols (a x) (b x) * fromRows (a x) (b x) = e x
    rw [fromCols_mul_fromRows, a.mul_self, b.mul_self, h]

theorem plus_add (x : X) : F.plus x + F.neg.plus x = F.bundle x := by
  rw [plus_apply, plus_apply, F.inv_neg']
  exact half_add_half _ _

theorem plus_mul (x : X) : F.plus x * F.neg.plus x = 0 := by
  rw [plus_apply, plus_apply, F.inv_neg']
  exact half_mul_half_neg (F.pr_mul_pr x) (F.pr_mul_inv x) (F.inv_mul_pr x) (F.inv_mul_inv x)

theorem mul_plus (x : X) : F.neg.plus x * F.plus x = 0 := by
  rw [plus_apply, plus_apply, F.inv_neg']
  exact half_neg_mul_half (F.pr_mul_pr x) (F.pr_mul_inv x) (F.inv_mul_pr x) (F.inv_mul_inv x)

/-- `[R⁺] + [R⁻] = [E]`. -/
theorem toK_plus_add [CompactSpace X] : F.plus.toK + F.neg.plus.toK = F.bundle.toK :=
  IdemFamily.toK_add_of_mul_eq_zero _ _ _ F.plus_add F.plus_mul F.mul_plus

theorem neg_minus_apply (x : X) : F.neg.minus x = (2⁻¹ : ℝ) • (F.pr x + F.gr x) := by
  rw [minus_apply, show F.neg.gr x = -F.gr x from rfl, neg_neg]
  rfl

theorem minus_add (x : X) : F.neg.minus x + F.minus x = F.bundle x := by
  rw [neg_minus_apply, minus_apply]
  exact half_add_half _ _

theorem minus_mul (x : X) : F.neg.minus x * F.minus x = 0 := by
  rw [neg_minus_apply, minus_apply]
  exact half_mul_half_neg (F.pr_mul_pr x) (F.pr_mul_gr x) (F.gr_mul_pr x) (F.gr_mul_gr x)

theorem mul_minus (x : X) : F.minus x * F.neg.minus x = 0 := by
  rw [neg_minus_apply, minus_apply]
  exact half_neg_mul_half (F.pr_mul_pr x) (F.pr_mul_gr x) (F.gr_mul_pr x) (F.gr_mul_gr x)

/-- `[E⁺] + [E⁻] = [E]`. -/
theorem toK_minus_add [CompactSpace X] : F.neg.minus.toK + F.minus.toK = F.bundle.toK :=
  IdemFamily.toK_add_of_mul_eq_zero _ _ _ F.minus_add F.minus_mul F.mul_minus

/-- **The change of the signs of the grading and the operator** changes the sign of the class. -/
theorem toK_neg [CompactSpace X] : F.neg.toK = -F.toK := by
  rw [toK, toK, neg_sub, sub_eq_sub_iff_add_eq_add, add_comm F.neg.plus.toK, F.toK_plus_add,
    add_comm F.minus.toK, F.toK_minus_add]

/-! ### Direct sums, tensor products, isomorphisms -/

/-- The direct sum of two data with the same functions `f` and `p`. -/
def sum (F' : OddFamily X κ) (hs : ∀ x, F'.sq x = F.sq x) (_hh : ∀ x, F'.ht x = F.ht x) :
    OddFamily X (ι ⊕ κ) where
  pr x := fromBlocks (F.pr x) 0 0 (F'.pr x)
  gr x := fromBlocks (F.gr x) 0 0 (F'.gr x)
  op x := fromBlocks (F.op x) 0 0 (F'.op x)
  sq := F.sq
  ht := F.ht
  continuous_pr := F.continuous_pr.matrix_fromBlocks continuous_const continuous_const
    F'.continuous_pr
  continuous_gr := F.continuous_gr.matrix_fromBlocks continuous_const continuous_const
    F'.continuous_gr
  continuous_op := F.continuous_op.matrix_fromBlocks continuous_const continuous_const
    F'.continuous_op
  continuous_sq := F.continuous_sq
  continuous_ht := F.continuous_ht
  gr_mul_gr x := by rw [diag_mul_diag, F.gr_mul_gr, F'.gr_mul_gr]
  pr_mul_gr x := by rw [diag_mul_diag, F.pr_mul_gr, F'.pr_mul_gr]
  gr_mul_pr x := by rw [diag_mul_diag, F.gr_mul_pr, F'.gr_mul_pr]
  pr_mul_op x := by rw [diag_mul_diag, F.pr_mul_op, F'.pr_mul_op]
  op_mul_pr x := by rw [diag_mul_diag, F.op_mul_pr, F'.op_mul_pr]
  gr_mul_op x := by
    rw [diag_mul_diag, diag_mul_diag, F.gr_mul_op, F'.gr_mul_op, fromBlocks_neg, neg_zero, neg_zero]
  op_mul_op x := by
    rw [diag_mul_diag, F.op_mul_op, F'.op_mul_op, hs, fromBlocks_smul, smul_zero, smul_zero]
  sq_nonneg := F.sq_nonneg
  pos := F.pos

/-- **The class of a direct sum.** -/
theorem toK_sum (F' : OddFamily X κ) (hs : ∀ x, F'.sq x = F.sq x) (hh : ∀ x, F'.ht x = F.ht x) :
    (F.sum F' hs hh).toK = F.toK + F'.toK := by
  have h₁ : (F.sum F' hs hh).plus = F.plus.blockDiag F'.plus := IdemFamily.ext fun x ↦ by
    have hl : F'.len x = F.len x := by rw [len, hs, hh, len]
    rw [IdemFamily.blockDiag_apply, plus_apply, plus_apply, plus_apply, inv, inv, inv, hl, hh]
    change (2⁻¹ : ℝ) • (fromBlocks (F.pr x) 0 0 (F'.pr x) + (F.len x)⁻¹ •
      (F.ht x • fromBlocks (F.gr x) 0 0 (F'.gr x) + fromBlocks (F.op x) 0 0 (F'.op x))) = _
    simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero]
  have h₂ : (F.sum F' hs hh).minus = F.minus.blockDiag F'.minus := IdemFamily.ext fun x ↦ by
    rw [IdemFamily.blockDiag_apply, minus_apply, minus_apply, minus_apply]
    change (2⁻¹ : ℝ) • (fromBlocks (F.pr x) 0 0 (F'.pr x) + -fromBlocks (F.gr x) 0 0 (F'.gr x)) = _
    simp only [fromBlocks_smul, fromBlocks_add, fromBlocks_neg, smul_zero, neg_zero, add_zero]
  rw [toK, h₁, h₂, IdemFamily.toK_blockDiag, IdemFamily.toK_blockDiag, toK, toK]
  abel

/-- The tensor product of the data with a bundle. -/
def twist (e : IdemFamily X κ) : OddFamily X (ι × κ) where
  pr x := F.pr x ⊗ₖ e x
  gr x := F.gr x ⊗ₖ e x
  op x := F.op x ⊗ₖ e x
  sq := F.sq
  ht := F.ht
  continuous_pr := MvNEquiv.continuous_kronecker F.continuous_pr e.continuous
  continuous_gr := MvNEquiv.continuous_kronecker F.continuous_gr e.continuous
  continuous_op := MvNEquiv.continuous_kronecker F.continuous_op e.continuous
  continuous_sq := F.continuous_sq
  continuous_ht := F.continuous_ht
  gr_mul_gr x := by rw [← mul_kronecker_mul, F.gr_mul_gr, e.mul_self]
  pr_mul_gr x := by rw [← mul_kronecker_mul, F.pr_mul_gr, e.mul_self]
  gr_mul_pr x := by rw [← mul_kronecker_mul, F.gr_mul_pr, e.mul_self]
  pr_mul_op x := by rw [← mul_kronecker_mul, F.pr_mul_op, e.mul_self]
  op_mul_pr x := by rw [← mul_kronecker_mul, F.op_mul_pr, e.mul_self]
  gr_mul_op x := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, F.gr_mul_op, e.mul_self, neg_kronecker_eq]
  op_mul_op x := by rw [← mul_kronecker_mul, F.op_mul_op, e.mul_self, smul_kronecker]
  sq_nonneg := F.sq_nonneg
  pos := F.pos

/-- **The class of a tensor product with a bundle.** -/
theorem toK_twist [CompactSpace X] (e : IdemFamily X κ) :
    (F.twist e).toK = F.toK * e.toK := by
  have h₁ : (F.twist e).plus = F.plus.kron e := IdemFamily.ext fun x ↦ by
    rw [IdemFamily.kron_apply, plus_apply, plus_apply, inv, inv]
    change (2⁻¹ : ℝ) • (F.pr x ⊗ₖ e x + (F.len x)⁻¹ • (F.ht x • F.gr x ⊗ₖ e x + F.op x ⊗ₖ e x)) = _
    rw [smul_kronecker, add_kronecker, smul_kronecker, add_kronecker, smul_kronecker]
  have h₂ : (F.twist e).minus = F.minus.kron e := IdemFamily.ext fun x ↦ by
    rw [IdemFamily.kron_apply, minus_apply, minus_apply]
    change (2⁻¹ : ℝ) • (F.pr x ⊗ₖ e x + -F.gr x ⊗ₖ e x) = _
    rw [smul_kronecker, add_kronecker, neg_kronecker_eq]
  rw [toK, h₁, h₂, IdemFamily.toK_kron, IdemFamily.toK_kron, toK, sub_mul]

/-- **Isomorphic data have the same class.** The isomorphism is given by families of matrices `a`,
`b` whose products are the projections onto the two bundles. -/
theorem toK_congr [CompactSpace X] (F' : OddFamily X κ) (a : C(X, Matrix κ ι ℂ))
    (b : C(X, Matrix ι κ ℂ)) (hba : ∀ x, b x * a x = F.pr x) (hab : ∀ x, a x * b x = F'.pr x)
    (hgr : ∀ x, a x * F.gr x = F'.gr x * a x) (hop : ∀ x, a x * F.op x = F'.op x * a x)
    (hs : ∀ x, F'.sq x = F.sq x) (hh : ∀ x, F'.ht x = F.ht x) : F.toK = F'.toK := by
  have hpr (x) : a x * F.pr x = F'.pr x * a x := by rw [← hba, ← hab, Matrix.mul_assoc]
  have key (e : IdemFamily X ι) (e' : IdemFamily X κ) (h : ∀ x, a x * e x = e' x * a x)
      (h₁ : ∀ x, F.pr x * e x = e x) (h₂ : ∀ x, e' x * F'.pr x = e' x) : e.toK = e'.toK := by
    refine IdemFamily.Equivalent.toK_eq ⟨⟨fun x ↦ a x * e x, a.continuous.matrix_mul e.continuous⟩,
      ⟨fun x ↦ b x * e' x, b.continuous.matrix_mul e'.continuous⟩, fun x ↦ ⟨?_, ?_⟩⟩
    · change a x * e x * (b x * e' x) = e' x
      rw [h, Matrix.mul_assoc, ← Matrix.mul_assoc (a x), hab, ← Matrix.mul_assoc, h₂, e'.mul_self]
    · change b x * e' x * (a x * e x) = e x
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e' x), ← h, Matrix.mul_assoc, e.mul_self,
        ← Matrix.mul_assoc, hba, h₁]
  rw [toK, toK, key F.plus F'.plus (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_),
    key F.minus F'.minus (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)]
  · rw [minus_apply, minus_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      hpr, Matrix.mul_neg, Matrix.neg_mul, hgr]
  · rw [minus_apply, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, F.pr_mul_pr, F.pr_mul_gr]
  · rw [minus_apply, Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, F'.pr_mul_pr, F'.gr_mul_pr]
  · have hl : F'.len x = F.len x := by rw [len, hs, hh, len]
    have hinv : a x * F.inv x = F'.inv x * a x := by
      rw [inv, inv, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, hgr, hop, Matrix.smul_mul,
        Matrix.add_mul, Matrix.smul_mul, hl, hh]
    rw [plus_apply, plus_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      hpr, hinv]
  · rw [plus_apply, Matrix.mul_smul, Matrix.mul_add, F.pr_mul_pr, F.pr_mul_inv]
  · rw [plus_apply, Matrix.smul_mul, Matrix.add_mul, F'.pr_mul_pr, F'.inv_mul_pr]

/-! ### Deformations -/

/-- A second odd operator on the bundle `E`, which anticommutes with the operator `D` and whose
square is a function `sq ≥ 0`. -/
structure Extra (F : OddFamily X ι) where
  /-- The second odd operator. -/
  op : X → Matrix ι ι ℂ
  /-- The square of the second operator. -/
  sq : X → ℝ
  continuous_op : Continuous op
  continuous_sq : Continuous sq
  pr_mul_op : ∀ x, F.pr x * op x = op x
  op_mul_pr : ∀ x, op x * F.pr x = op x
  gr_mul_op : ∀ x, F.gr x * op x = -(op x * F.gr x)
  op_mul_op : ∀ x, op x * op x = sq x • F.pr x
  anti : ∀ x, F.op x * op x + op x * F.op x = 0
  sq_nonneg : ∀ x, 0 ≤ sq x

/-- The second operator `0`. -/
def Extra.zero (F : OddFamily X ι) : F.Extra where
  op _ := 0
  sq _ := 0
  continuous_op := continuous_const
  continuous_sq := continuous_const
  pr_mul_op _ := Matrix.mul_zero _
  op_mul_pr _ := Matrix.zero_mul _
  gr_mul_op _ := by rw [Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  op_mul_op _ := by rw [Matrix.mul_zero, zero_smul]
  anti _ := by rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  sq_nonneg _ := le_rfl

/-- The pullback of the second operator. -/
def Extra.comp {F : OddFamily X ι} (J : F.Extra) (g : C(Y, X)) : (F.comp g).Extra where
  op y := J.op (g y)
  sq y := J.sq (g y)
  continuous_op := J.continuous_op.comp g.continuous
  continuous_sq := J.continuous_sq.comp g.continuous
  pr_mul_op _ := J.pr_mul_op _
  op_mul_pr _ := J.op_mul_pr _
  gr_mul_op _ := J.gr_mul_op _
  op_mul_op _ := J.op_mul_op _
  anti _ := J.anti _
  sq_nonneg _ := J.sq_nonneg _

variable {F} (J : F.Extra)

/-- The data `(E, Γ, a D + b J, a² f + b² j, q)` for functions `a`, `b`, `q`, with the second
operator `J` of square `j`. -/
def vary (a b q : C(X, ℝ)) (h : ∀ x, 0 < q x ^ 2 + (a x ^ 2 * F.sq x + b x ^ 2 * J.sq x)) :
    OddFamily X ι where
  pr := F.pr
  gr := F.gr
  op x := a x • F.op x + b x • J.op x
  sq x := a x ^ 2 * F.sq x + b x ^ 2 * J.sq x
  ht := q
  continuous_pr := F.continuous_pr
  continuous_gr := F.continuous_gr
  continuous_op := (a.continuous.smul F.continuous_op).add (b.continuous.smul J.continuous_op)
  continuous_sq := ((a.continuous.pow 2).mul F.continuous_sq).add
    ((b.continuous.pow 2).mul J.continuous_sq)
  continuous_ht := q.continuous
  gr_mul_gr := F.gr_mul_gr
  pr_mul_gr := F.pr_mul_gr
  gr_mul_pr := F.gr_mul_pr
  pr_mul_op x := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, F.pr_mul_op, J.pr_mul_op]
  op_mul_pr x := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, F.op_mul_pr, J.op_mul_pr]
  gr_mul_op x := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, F.gr_mul_op, J.gr_mul_op]
    module
  op_mul_op x := by
    have h' : J.op x * F.op x = -(F.op x * J.op x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, J.anti]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.mul_smul, Matrix.smul_mul, F.op_mul_op, J.op_mul_op, h']
    module
  sq_nonneg x := add_nonneg (mul_nonneg (_root_.sq_nonneg _) (F.sq_nonneg x))
    (mul_nonneg (_root_.sq_nonneg _) (J.sq_nonneg x))
  pos := h

variable [CompactSpace X]

/-- **Invariance under deformations**: the class of the data with the coefficients `a`, `b`, `q`
does not change along a segment on which the condition `p² + f > 0` holds. -/
theorem toK_vary {a₀ b₀ q₀ a₁ b₁ q₁ : C(X, ℝ)}
    (h₀ : ∀ x, 0 < q₀ x ^ 2 + (a₀ x ^ 2 * F.sq x + b₀ x ^ 2 * J.sq x))
    (h₁ : ∀ x, 0 < q₁ x ^ 2 + (a₁ x ^ 2 * F.sq x + b₁ x ^ 2 * J.sq x))
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, 0 < ((1 - t) * q₀ x + t * q₁ x) ^ 2 +
      (((1 - t) * a₀ x + t * a₁ x) ^ 2 * F.sq x + ((1 - t) * b₀ x + t * b₁ x) ^ 2 * J.sq x)) :
    (vary J a₀ b₀ q₀ h₀).toK = (vary J a₁ b₁ q₁ h₁).toK := by
  let seg (u v : C(X, ℝ)) : C(I × X, ℝ) := ⟨fun z ↦ (1 - (z.1 : ℝ)) * u z.2 + z.1 * v z.2,
    by fun_prop⟩
  let s : C(I × X, X) := ⟨Prod.snd, continuous_snd⟩
  let G : OddFamily (I × X) ι := vary (J.comp s) (seg a₀ a₁) (seg b₀ b₁) (seg q₀ q₁)
    fun z ↦ h z.1 z.1.2.1 z.1.2.2 z.2
  let i (t : I) : C(X, I × X) := ⟨fun x ↦ (t, x), by fun_prop⟩
  have hi : (i 0).Homotopic (i 1) := ⟨⟨⟨fun z ↦ z, continuous_id⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  have congr {a b q a' b' q' : C(X, ℝ)}
      (h : ∀ x, 0 < q x ^ 2 + (a x ^ 2 * F.sq x + b x ^ 2 * J.sq x))
      (h' : ∀ x, 0 < q' x ^ 2 + (a' x ^ 2 * F.sq x + b' x ^ 2 * J.sq x)) (ha : a = a')
      (hb : b = b') (hq : q = q') : vary J a b q h = vary J a' b' q' h' := by
    subst ha hb hq
    rfl
  have e₀ : G.comp (i 0) = vary J a₀ b₀ q₀ h₀ := by
    have e (u v : C(X, ℝ)) : (seg u v).comp (i 0) = u := ContinuousMap.ext fun x ↦ by
      change (1 - (0 : ℝ)) * u x + 0 * v x = u x
      ring
    exact congr (fun x ↦ h 0 le_rfl zero_le_one x) h₀ (e _ _) (e _ _) (e _ _)
  have e₁ : G.comp (i 1) = vary J a₁ b₁ q₁ h₁ := by
    have e (u v : C(X, ℝ)) : (seg u v).comp (i 1) = v := ContinuousMap.ext fun x ↦ by
      change (1 - (1 : ℝ)) * u x + 1 * v x = v x
      ring
    exact congr (fun x ↦ h 1 zero_le_one le_rfl x) h₁ (e _ _) (e _ _) (e _ _)
  rw [← e₀, ← e₁, toK_comp, toK_comp, pull_eq_of_homotopic hi]

omit [DecidableEq ι] [CompactSpace X] in
theorem vary_one_zero (h : ∀ x, 0 < (⟨F.ht, F.continuous_ht⟩ : C(X, ℝ)) x ^ 2 +
      ((1 : C(X, ℝ)) x ^ 2 * F.sq x + (0 : C(X, ℝ)) x ^ 2 * J.sq x)) :
    vary J 1 0 ⟨F.ht, F.continuous_ht⟩ h = F := by
  obtain ⟨pr, gr, op, sq, ht⟩ := F
  have h₁ : (fun x ↦ (1 : C(X, ℝ)) x • op x + (0 : C(X, ℝ)) x • J.op x) = op := funext fun x ↦ by
    rw [ContinuousMap.one_apply, ContinuousMap.zero_apply, one_smul, zero_smul, add_zero]
  have h₂ : (fun x ↦ (1 : C(X, ℝ)) x ^ 2 * sq x + (0 : C(X, ℝ)) x ^ 2 * J.sq x) = sq :=
    funext fun x ↦ by
      rw [ContinuousMap.one_apply, ContinuousMap.zero_apply]
      ring
  rw [vary]
  congr

/-- The class does not change if one deforms the coefficients `(1, 0, p)` of `D`, `J` and `Γ` along
a segment on which the condition `p² + f > 0` holds. -/
theorem toK_eq_toK_vary {a b q : C(X, ℝ)}
    (h' : ∀ x, 0 < q x ^ 2 + (a x ^ 2 * F.sq x + b x ^ 2 * J.sq x))
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, 0 < ((1 - t) * F.ht x + t * q x) ^ 2 +
      (((1 - t) + t * a x) ^ 2 * F.sq x + (t * b x) ^ 2 * J.sq x)) :
    F.toK = (vary J a b q h').toK := by
  have h₀ (x) : 0 < (⟨F.ht, F.continuous_ht⟩ : C(X, ℝ)) x ^ 2 +
      ((1 : C(X, ℝ)) x ^ 2 * F.sq x + (0 : C(X, ℝ)) x ^ 2 * J.sq x) := by
    rw [ContinuousMap.one_apply, ContinuousMap.zero_apply]
    have := F.pos x
    change 0 < F.ht x ^ 2 + _
    linarith
  rw [← toK_vary J h₀ h' fun t h₁ h₂ x ↦ ?_, vary_one_zero]
  rw [ContinuousMap.one_apply, ContinuousMap.zero_apply, mul_one, mul_zero, zero_add]
  exact h t h₁ h₂ x

variable (F)

/-! ### Vanishing -/

/-- If `p > 0`, the class is `[E⁺] - [E⁻]`. -/
theorem toK_of_ht_pos (h : ∀ x, 0 < F.ht x) : F.toK = F.neg.minus.toK - F.minus.toK := by
  have h' (x) : 0 < (⟨F.ht, F.continuous_ht⟩ : C(X, ℝ)) x ^ 2 + ((0 : C(X, ℝ)) x ^ 2 * F.sq x +
      (0 : C(X, ℝ)) x ^ 2 * (Extra.zero F).sq x) := by
    rw [ContinuousMap.zero_apply]
    have := pow_pos (h x) 2
    change 0 < F.ht x ^ 2 + _
    linarith
  rw [toK_eq_toK_vary (Extra.zero F) h' fun t _ _ x ↦ ?_]
  · refine congrArg (· - F.minus.toK) (congrArg IdemFamily.toK (IdemFamily.ext fun x ↦ ?_))
    rw [plus_apply, minus_apply]
    have hl : (vary (Extra.zero F) 0 0 ⟨F.ht, F.continuous_ht⟩ h').len x = F.ht x := by
      change √(F.ht x ^ 2 + (0 ^ 2 * F.sq x + 0 ^ 2 * 0)) = F.ht x
      rw [zero_pow two_ne_zero, zero_mul, zero_mul, add_zero, add_zero, Real.sqrt_sq (h x).le]
    rw [inv, hl]
    change (2⁻¹ : ℝ) • (F.pr x + (F.ht x)⁻¹ •
      (F.ht x • F.gr x + ((0 : ℝ) • F.op x + (0 : ℝ) • 0))) = (2⁻¹ : ℝ) • (F.pr x + - -F.gr x)
    rw [zero_smul, zero_smul, add_zero, add_zero, smul_smul, inv_mul_cancel₀ (h x).ne', one_smul,
      neg_neg]
  · have := h x
    have h₂ := F.sq_nonneg x
    have e : (1 - t) * F.ht x + t * F.ht x = F.ht x := by ring
    change 0 < ((1 - t) * F.ht x + t * F.ht x) ^ 2 +
      ((1 - t + t * 0) ^ 2 * F.sq x + (t * 0) ^ 2 * 0)
    rw [e]
    positivity

/-- **The class vanishes if `p < 0`.** -/
theorem toK_eq_zero_of_ht_neg (h : ∀ x, F.ht x < 0) : F.toK = 0 := by
  have h' (x) : 0 < (⟨F.ht, F.continuous_ht⟩ : C(X, ℝ)) x ^ 2 + ((0 : C(X, ℝ)) x ^ 2 * F.sq x +
      (0 : C(X, ℝ)) x ^ 2 * (Extra.zero F).sq x) := by
    rw [ContinuousMap.zero_apply]
    have := pow_pos (neg_pos.2 (h x)) 2
    change 0 < F.ht x ^ 2 + _
    linarith
  rw [toK_eq_toK_vary (Extra.zero F) h' fun t _ _ x ↦ ?_]
  · refine sub_eq_zero.2 (congrArg IdemFamily.toK (IdemFamily.ext fun x ↦ ?_))
    rw [plus_apply, minus_apply]
    have hl : (vary (Extra.zero F) 0 0 ⟨F.ht, F.continuous_ht⟩ h').len x = -F.ht x := by
      change √(F.ht x ^ 2 + (0 ^ 2 * F.sq x + 0 ^ 2 * 0)) = -F.ht x
      rw [zero_pow two_ne_zero, zero_mul, zero_mul, add_zero, add_zero, Real.sqrt_sq_eq_abs,
        abs_of_neg (h x)]
    rw [inv, hl]
    change (2⁻¹ : ℝ) • (F.pr x + (-F.ht x)⁻¹ •
      (F.ht x • F.gr x + ((0 : ℝ) • F.op x + (0 : ℝ) • 0))) = (2⁻¹ : ℝ) • (F.pr x + -F.gr x)
    rw [zero_smul, zero_smul, add_zero, add_zero, smul_smul, inv_neg, neg_mul,
      inv_mul_cancel₀ (h x).ne, neg_smul, one_smul]
  · have h₂ := F.sq_nonneg x
    have e : (1 - t) * F.ht x + t * F.ht x = F.ht x := by ring
    change 0 < ((1 - t) * F.ht x + t * F.ht x) ^ 2 +
      ((1 - t + t * 0) ^ 2 * F.sq x + (t * 0) ^ 2 * 0)
    rw [e]
    have := pow_pos (neg_pos.2 (h x)) 2
    have h₃ : 0 ≤ (1 - t + t * 0) ^ 2 * F.sq x := by positivity
    linarith

/-- **The class vanishes if `f > 0` where `p ≥ 0`.** -/
theorem toK_eq_zero_of_sq_pos (h : ∀ x, 0 ≤ F.ht x → 0 < F.sq x) : F.toK = 0 := by
  have h' (x) : 0 < (-1 : C(X, ℝ)) x ^ 2 + ((1 : C(X, ℝ)) x ^ 2 * F.sq x +
      (0 : C(X, ℝ)) x ^ 2 * (Extra.zero F).sq x) := by
    have := F.sq_nonneg x
    change 0 < (-1 : ℝ) ^ 2 + ((1 : ℝ) ^ 2 * F.sq x + 0 ^ 2 * 0)
    linarith
  rw [toK_eq_toK_vary (Extra.zero F) h' fun t h₀ h₁ x ↦ ?_]
  · exact toK_eq_zero_of_ht_neg _ fun x ↦ neg_one_lt_zero
  · change 0 < ((1 - t) * F.ht x + t * -1) ^ 2 + ((1 - t + t * 1) ^ 2 * F.sq x + (t * 0) ^ 2 * 0)
    have e : ((1 - t) * F.ht x + t * -1) ^ 2 + ((1 - t + t * 1) ^ 2 * F.sq x + (t * 0) ^ 2 * 0) =
        ((1 - t) * F.ht x - t) ^ 2 + F.sq x := by ring
    rw [e]
    rcases le_or_gt 0 (F.ht x) with hx | hx
    · exact add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) (h x hx)
    · refine add_pos_of_pos_of_nonneg (pow_pos (a := -((1 - t) * F.ht x - t)) ?_ 2 |>.trans_eq
        (neg_sq _)) (F.sq_nonneg x)
      rcases h₀.eq_or_lt with rfl | h₀
      · linarith
      · nlinarith

end Class

end OddFamily

end TopComb
