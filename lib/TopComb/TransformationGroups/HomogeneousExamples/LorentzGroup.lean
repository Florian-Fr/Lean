module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Lorentz group `O(n, 1)` and the hyperbolic quadric

T. tom Dieck, *Transformation Groups*, I(2.13). On `ℝⁿ⁺¹`, whose coordinates are indexed by
`Fin n ⊕ Unit` here, let `q(x) = x₁² + ⋯ + xₙ² - xₙ₊₁²` (`TopComb.lorentzSq`). This file contains
the algebra of

* the group `O(n, 1)` of the matrices leaving `q` invariant (`TopComb.lorentzGroup`), its subgroup
  `O(n, 1)⁺` of the matrices with positive last diagonal entry (`TopComb.orthochronousGroup`), the
  group `SO(n, 1)` (`TopComb.specialLorentzGroup`) and the intersection `SO(n, 1)⁺`
  (`TopComb.properLorentzGroup`);
* the quadric `M = {q = -1}` (`TopComb.lorentzQuadric`) and its sheet `Q = {q = -1, xₙ₊₁ ≥ 1}`
  (`TopComb.lorentzSheet`), on which `q` is positive definite in the tangent directions
  (`TopComb.lorentzSq_pos_of_tangent`);
* the transitivity of `O(n, 1)` on `M` and of `SO(n, 1)⁺` on `Q`, by an explicit product of two
  reflections (`TopComb.lorentzBoost`), and the isotropy group `SO(n)` of `(0, …, 0, 1)`.
-/

@[expose] public section

noncomputable section

open Matrix MulAction

namespace TopComb

variable {n : ℕ}

/-- The bilinear form `x₁ y₁ + ⋯ + xₙ yₙ - xₙ₊₁ yₙ₊₁` on `ℝⁿ⁺¹`. -/
def lorentzForm (x y : Fin n ⊕ Unit → ℝ) : ℝ :=
  ∑ i, x (.inl i) * y (.inl i) - x (.inr ()) * y (.inr ())

/-- The quadratic form `q(x) = x₁² + ⋯ + xₙ² - xₙ₊₁²` on `ℝⁿ⁺¹`. -/
def lorentzSq (x : Fin n ⊕ Unit → ℝ) : ℝ :=
  ∑ i, x (.inl i) ^ 2 - x (.inr ()) ^ 2

/-- The value of the bilinear form at `(x, x)` is `q(x)`. -/
theorem lorentzForm_self (x : Fin n ⊕ Unit → ℝ) : lorentzForm x x = lorentzSq x := by
  simp [lorentzForm, lorentzSq, sq]

/-- The form `x₁ y₁ + ⋯ + xₙ yₙ - xₙ₊₁ yₙ₊₁` is symmetric. -/
theorem lorentzForm_comm (x y : Fin n ⊕ Unit → ℝ) : lorentzForm x y = lorentzForm y x := by
  simp [lorentzForm, mul_comm]

/-- The expansion `q(x + c y) = q(x) + 2 c B(x, y) + c² q(y)`. -/
theorem lorentzSq_add_smul (x y : Fin n ⊕ Unit → ℝ) (c : ℝ) :
    lorentzSq (x + c • y) = lorentzSq x + 2 * c * lorentzForm x y + c ^ 2 * lorentzSq y := by
  have h : ∑ i, (x (.inl i) + c * y (.inl i)) ^ 2 =
      ∑ i, x (.inl i) ^ 2 + 2 * c * ∑ i, x (.inl i) * y (.inl i) +
        c ^ 2 * ∑ i, y (.inl i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [lorentzSq, lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
  ring

/-- The derivative of `q` at `x` in the direction `v` is `2 B(x, v)`, so the vectors tangent to a
level set of `q` at `x` are the `v` with `B(x, v) = 0`. -/
theorem hasDerivAt_lorentzSq (x v : Fin n ⊕ Unit → ℝ) :
    HasDerivAt (fun s : ℝ => lorentzSq (x + s • v)) (2 * lorentzForm x v) 0 := by
  simp only [lorentzSq_add_smul]
  have h1 : HasDerivAt (fun s : ℝ => 2 * s * lorentzForm x v) (2 * lorentzForm x v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (lorentzForm x v)
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * lorentzSq v) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (lorentzSq v)
  exact ((h1.const_add (lorentzSq x)).add h2).congr_deriv (add_zero _)

variable (n) in
/-- The quadric `M = {x | q(x) = -1}`. -/
def lorentzQuadric : Set (Fin n ⊕ Unit → ℝ) := {x | lorentzSq x = -1}

variable (n) in
/-- The sheet `Q = {x | q(x) = -1, xₙ₊₁ ≥ 1}` of the quadric, a model of hyperbolic `n`-space. -/
def lorentzSheet : Set (Fin n ⊕ Unit → ℝ) := {x | lorentzSq x = -1 ∧ 1 ≤ x (.inr ())}

/-- On the quadric, `xₙ₊₁² = 1 + x₁² + ⋯ + xₙ²`. -/
theorem time_sq_of_mem_lorentzQuadric {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzQuadric n) :
    x (.inr ()) ^ 2 = 1 + ∑ i, x (.inl i) ^ 2 := by
  have h : ∑ i, x (.inl i) ^ 2 - x (.inr ()) ^ 2 = -1 := hx
  linarith

/-- The last coordinate of a point of the quadric is at least `1` in absolute value. -/
theorem one_le_time_sq {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzQuadric n) :
    1 ≤ x (.inr ()) ^ 2 := by
  rw [time_sq_of_mem_lorentzQuadric hx]
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x (.inl i))
  linarith

/-- The last coordinate of a point of the quadric is not zero. -/
theorem time_ne_zero {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzQuadric n) : x (.inr ()) ≠ 0 := by
  intro h
  have := one_le_time_sq hx
  norm_num [h] at this

/-- A point of the quadric lies on the sheet `Q` exactly if its last coordinate is positive. -/
theorem mem_lorentzSheet_iff {x : Fin n ⊕ Unit → ℝ} :
    x ∈ lorentzSheet n ↔ x ∈ lorentzQuadric n ∧ 0 < x (.inr ()) := by
  constructor
  · exact fun h => ⟨h.1, one_pos.trans_le h.2⟩
  · exact fun h => ⟨h.1, by nlinarith [one_le_time_sq h.1, h.2]⟩

/-- Two points `x`, `y` of the quadric have last coordinates of the same sign exactly if
`B(x, y) < 0`. -/
theorem lorentzForm_neg_iff {x y : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzQuadric n)
    (hy : y ∈ lorentzQuadric n) : lorentzForm x y < 0 ↔ 0 < x (.inr ()) * y (.inr ()) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x (.inl i)) fun i => y (.inl i)
  have h1 := time_sq_of_mem_lorentzQuadric hx
  have h2 := time_sq_of_mem_lorentzQuadric hy
  have h3 := one_le_time_sq hx
  have h4 := one_le_time_sq hy
  have h5 : |∑ i, x (.inl i) * y (.inl i)| < |x (.inr ()) * y (.inr ())| := by
    refine sq_lt_sq.1 (hc.trans_lt ?_)
    rw [mul_pow, h1, h2]
    nlinarith
  have h6 := abs_lt.1 h5
  rw [lorentzForm]
  constructor
  · intro h
    by_contra h0
    rw [abs_of_nonpos (not_lt.1 h0)] at h6
    linarith
  · intro h
    rw [abs_of_pos h] at h6
    linarith

/-- The form `q` is positive definite on the tangent spaces of the quadric `M`, in particular on
those of `Q`. -/
theorem lorentzSq_pos_of_tangent {x v : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzQuadric n)
    (hv : lorentzForm x v = 0) (h0 : v ≠ 0) : 0 < lorentzSq v := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x (.inl i)) fun i => v (.inl i)
  have h1 := time_sq_of_mem_lorentzQuadric hx
  have h2 : ∑ i, x (.inl i) * v (.inl i) = x (.inr ()) * v (.inr ()) := by
    rw [lorentzForm] at hv
    linarith
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x (.inl i))
  have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v (.inl i))
  rw [h2, mul_pow, h1] at hc
  by_contra hq
  rw [lorentzSq, not_lt, sub_nonpos] at hq
  have h5 : v (.inr ()) ^ 2 = 0 := by nlinarith [sq_nonneg (v (.inr ()))]
  have h6 : ∑ i, v (.inl i) ^ 2 = 0 := le_antisymm (hq.trans h5.le) h4
  refine h0 (funext fun k => ?_)
  rcases k with i | ⟨⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h6 i (Finset.mem_univ i))
  · exact pow_eq_zero_iff two_ne_zero |>.1 h5

/-! ### The groups -/

variable (n) in
/-- The group `O(n, 1) ⊆ GL(n + 1, ℝ)` of the matrices leaving the form `q` invariant. -/
def lorentzGroup : Subgroup (GL (Fin n ⊕ Unit) ℝ) where
  carrier := {A | ∀ x, lorentzSq (A.1 *ᵥ x) = lorentzSq x}
  mul_mem' {A B} hA hB x := by
    rw [Units.val_mul, ← mulVec_mulVec, hA, hB]
  one_mem' x := by rw [Units.val_one, one_mulVec]
  inv_mem' {A} hA x := by
    rw [← hA, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

/-- The matrices of `O(n, 1)` leave the bilinear form invariant. -/
theorem lorentzForm_mulVec {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n)
    (x y : Fin n ⊕ Unit → ℝ) : lorentzForm (A.1 *ᵥ x) (A.1 *ᵥ y) = lorentzForm x y := by
  have h := hA (x + (1 : ℝ) • y)
  rw [mulVec_add, mulVec_smul, lorentzSq_add_smul, lorentzSq_add_smul, hA, hA] at h
  linarith

variable (n) in
/-- The point `(0, …, 0, 1)` of `ℝⁿ⁺¹`. -/
def lorentzBasePoint : Fin n ⊕ Unit → ℝ := Pi.single (.inr ()) 1

/-- `q(0, …, 0, 1) = -1`. -/
theorem lorentzBasePoint_mem_quadric : lorentzBasePoint n ∈ lorentzQuadric n := by
  simp [lorentzQuadric, lorentzSq, lorentzBasePoint]

/-- `q(0, …, 0, 1)` is not zero. -/
theorem lorentzSq_basePoint_ne_zero : lorentzSq (lorentzBasePoint n) ≠ 0 := by
  have h2 : lorentzSq (lorentzBasePoint n) = -1 := lorentzBasePoint_mem_quadric
  rw [h2]
  norm_num

/-- The point `(0, …, 0, 1)` lies on the sheet `Q`. -/
theorem lorentzBasePoint_mem_sheet : lorentzBasePoint n ∈ lorentzSheet n :=
  ⟨lorentzBasePoint_mem_quadric, by simp [lorentzBasePoint]⟩

/-- The value of the bilinear form at `x` and `(0, …, 0, 1)` is `-xₙ₊₁`. -/
theorem lorentzForm_basePoint (x : Fin n ⊕ Unit → ℝ) :
    lorentzForm x (lorentzBasePoint n) = -x (.inr ()) := by
  simp [lorentzForm, lorentzBasePoint]

/-- The last column of a matrix is its product with `(0, …, 0, 1)`. -/
theorem mulVec_lorentzBasePoint (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (i : Fin n ⊕ Unit) : (A *ᵥ lorentzBasePoint n) i = A i (.inr ()) := by
  simp [lorentzBasePoint]

/-- The group `O(n, 1)` leaves the quadric `M` invariant. -/
theorem mulVec_mem_lorentzQuadric {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n)
    {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzQuadric n) : A.1 *ᵥ x ∈ lorentzQuadric n :=
  (hA x).trans hx

/-- For `A`, `B ∈ O(n, 1)` the last diagonal entry of `A⁻¹ B` is positive exactly if those of `A`
and `B` have the same sign. -/
theorem inv_mul_time_pos_iff {A B : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n)
    (hB : B ∈ lorentzGroup n) :
    0 < (A⁻¹ * B).1 (.inr ()) (.inr ()) ↔
      0 < B.1 (.inr ()) (.inr ()) * A.1 (.inr ()) (.inr ()) := by
  have he := lorentzBasePoint_mem_quadric (n := n)
  rw [← mulVec_lorentzBasePoint B.1, ← mulVec_lorentzBasePoint A.1,
    ← lorentzForm_neg_iff (mulVec_mem_lorentzQuadric hB he) (mulVec_mem_lorentzQuadric hA he),
    ← lorentzForm_mulVec (inv_mem hA), mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec, lorentzForm_basePoint,
    mulVec_lorentzBasePoint, neg_neg_iff_pos]

variable (n) in
/-- The subgroup `O(n, 1)⁺` of the matrices `(aᵢⱼ) ∈ O(n, 1)` with `aₙ₊₁,ₙ₊₁ > 0`. -/
def orthochronousGroup : Subgroup (GL (Fin n ⊕ Unit) ℝ) where
  carrier := {A | A ∈ lorentzGroup n ∧ 0 < A.1 (.inr ()) (.inr ())}
  one_mem' := ⟨one_mem _, by simp⟩
  inv_mem' {A} hA := by
    refine ⟨inv_mem hA.1, ?_⟩
    have := (inv_mul_time_pos_iff hA.1 (one_mem _)).2 (by simpa using hA.2)
    rwa [mul_one] at this
  mul_mem' {A B} hA hB := by
    refine ⟨mul_mem hA.1 hB.1, ?_⟩
    have h := (inv_mul_time_pos_iff hA.1 (one_mem _)).2 (by simpa using hA.2)
    rw [mul_one] at h
    have := (inv_mul_time_pos_iff (inv_mem hA.1) hB.1).2 (mul_pos hB.2 h)
    rwa [inv_inv] at this

variable (n) in
/-- The group `SO(n, 1)` of the matrices of determinant one in `O(n, 1)`. -/
def specialLorentzGroup : Subgroup (GL (Fin n ⊕ Unit) ℝ) :=
  lorentzGroup n ⊓ GeneralLinearGroup.det.ker

variable (n) in
/-- The group `SO(n, 1)⁺ = SO(n, 1) ∩ O(n, 1)⁺`. -/
def properLorentzGroup : Subgroup (GL (Fin n ⊕ Unit) ℝ) :=
  specialLorentzGroup n ⊓ orthochronousGroup n

/-- A matrix lies in `SO(n, 1)` exactly if it lies in `O(n, 1)` and has determinant one. -/
theorem mem_specialLorentzGroup_iff {A : GL (Fin n ⊕ Unit) ℝ} :
    A ∈ specialLorentzGroup n ↔ A ∈ lorentzGroup n ∧ A.1.det = 1 := by
  rw [specialLorentzGroup, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- A matrix lies in `SO(n, 1)⁺` exactly if it lies in `O(n, 1)`, has determinant one and has
positive last diagonal entry. -/
theorem mem_properLorentzGroup_iff {A : GL (Fin n ⊕ Unit) ℝ} :
    A ∈ properLorentzGroup n ↔
      A ∈ lorentzGroup n ∧ A.1.det = 1 ∧ 0 < A.1 (.inr ()) (.inr ()) := by
  rw [properLorentzGroup, Subgroup.mem_inf, mem_specialLorentzGroup_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩

/-- The group `O(n, 1)⁺` consists of the matrices of `O(n, 1)` which leave the sheet `Q`
invariant. -/
theorem mem_orthochronousGroup_iff {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n) :
    A ∈ orthochronousGroup n ↔ ∀ x ∈ lorentzSheet n, A.1 *ᵥ x ∈ lorentzSheet n := by
  have he := lorentzBasePoint_mem_quadric (n := n)
  constructor
  · intro h x hx
    have hx' := mem_lorentzSheet_iff.1 hx
    refine mem_lorentzSheet_iff.2 ⟨mulVec_mem_lorentzQuadric hA hx'.1, ?_⟩
    have h1 := (lorentzForm_neg_iff (mulVec_mem_lorentzQuadric hA hx'.1)
      (mulVec_mem_lorentzQuadric hA he)).1 (by
        rw [lorentzForm_mulVec hA, lorentzForm_basePoint]
        exact neg_neg_iff_pos.2 hx'.2)
    rw [mulVec_lorentzBasePoint] at h1
    exact pos_of_mul_pos_left h1 h.2.le
  · intro h
    refine ⟨hA, ?_⟩
    rw [← mulVec_lorentzBasePoint A.1]
    exact (mem_lorentzSheet_iff.1 (h _ lorentzBasePoint_mem_sheet)).2

/-! ### Reflections and transitivity -/

/-- The matrix of the reflection `v ↦ v - 2 B(v, w) / q(w) w`. -/
def lorentzReflectionMatrix (w : Fin n ⊕ Unit → ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  1 - replicateCol Unit ((2 / lorentzSq w) • w) *
    replicateRow Unit (Sum.elim (fun i => w (.inl i)) fun _ => -w (.inr ()))

/-- The reflection sends `v` to `v - 2 B(v, w) / q(w) w`. -/
theorem lorentzReflectionMatrix_mulVec (w v : Fin n ⊕ Unit → ℝ) :
    lorentzReflectionMatrix w *ᵥ v = v + (-(2 / lorentzSq w * lorentzForm v w)) • w := by
  have h : (replicateRow Unit (Sum.elim (fun i => w (.inl i)) fun _ => -w (.inr ()))) *ᵥ v =
      fun _ => lorentzForm v w := by
    ext u
    simp [mulVec, dotProduct, lorentzForm, Fintype.sum_sum_type, mul_comm, sub_eq_add_neg]
  ext k
  rw [lorentzReflectionMatrix, sub_mulVec, one_mulVec, ← mulVec_mulVec, h]
  simp [mulVec, dotProduct]
  ring

/-- A reflection has determinant `-1`. -/
theorem det_lorentzReflectionMatrix {w : Fin n ⊕ Unit → ℝ} (hw : lorentzSq w ≠ 0) :
    (lorentzReflectionMatrix w).det = -1 := by
  rw [lorentzReflectionMatrix, det_one_sub_mul_comm, det_unique, Matrix.sub_apply,
    Matrix.one_apply_eq, replicateRow_mul_replicateCol_apply]
  have h : (Sum.elim (fun i => w (.inl i)) fun _ => -w (.inr ())) ⬝ᵥ ((2 / lorentzSq w) • w) =
      2 / lorentzSq w * lorentzSq w := by
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, lorentzSq, Fintype.sum_sum_type, sq, sub_eq_add_neg]
  rw [h, div_mul_cancel₀ _ hw]
  norm_num

/-- The reflection at the hyperplane orthogonal to a vector `w` with `q(w) ≠ 0`, as an element of
`GL(n + 1, ℝ)`. -/
def lorentzReflection (w : Fin n ⊕ Unit → ℝ) (hw : lorentzSq w ≠ 0) : GL (Fin n ⊕ Unit) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (lorentzReflectionMatrix w)
    (by rw [det_lorentzReflectionMatrix hw]; norm_num)

/-- The matrix of a reflection. -/
theorem coe_lorentzReflection (w : Fin n ⊕ Unit → ℝ) (hw : lorentzSq w ≠ 0) :
    (lorentzReflection w hw).1 = lorentzReflectionMatrix w :=
  rfl

/-- Reflections lie in `O(n, 1)`. -/
theorem lorentzReflection_mem (w : Fin n ⊕ Unit → ℝ) (hw : lorentzSq w ≠ 0) :
    lorentzReflection w hw ∈ lorentzGroup n := by
  intro v
  rw [coe_lorentzReflection, lorentzReflectionMatrix_mulVec, lorentzSq_add_smul]
  field_simp
  ring

/-- For `x ∈ Q` and `e = (0, …, 0, 1)` we have `q(x + e) ≠ 0`. -/
theorem lorentzSq_add_basePoint_ne_zero {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzSheet n) :
    lorentzSq (x + (1 : ℝ) • lorentzBasePoint n) ≠ 0 := by
  have h1 : lorentzSq x = -1 := hx.1
  have h2 : lorentzSq (lorentzBasePoint n) = -1 := lorentzBasePoint_mem_quadric
  rw [lorentzSq_add_smul, lorentzForm_basePoint, h1, h2]
  have := hx.2
  intro h
  linarith

/-- For `x ∈ Q` and `e = (0, …, 0, 1)`, the product of the reflections with respect to `x + e` and
`e`. It moves `e` to `x`. -/
def lorentzBoost {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzSheet n) : GL (Fin n ⊕ Unit) ℝ :=
  lorentzReflection _ (lorentzSq_add_basePoint_ne_zero hx) *
    lorentzReflection (lorentzBasePoint n) lorentzSq_basePoint_ne_zero

/-- The matrix `lorentzBoost` moves `(0, …, 0, 1)` to `x`. -/
theorem lorentzBoost_mulVec {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzSheet n) :
    (lorentzBoost hx).1 *ᵥ lorentzBasePoint n = x := by
  have h1 : lorentzSq x = -1 := hx.1
  have h2 : lorentzSq (lorentzBasePoint n) = -1 := lorentzBasePoint_mem_quadric
  have h3 : lorentzReflectionMatrix (lorentzBasePoint n) *ᵥ lorentzBasePoint n =
      (-1 : ℝ) • lorentzBasePoint n := by
    rw [lorentzReflectionMatrix_mulVec, lorentzForm_self, h2]
    ext k
    simp
    ring
  have h4 : lorentzForm (lorentzBasePoint n) (x + (1 : ℝ) • lorentzBasePoint n) =
      lorentzSq (x + (1 : ℝ) • lorentzBasePoint n) / 2 := by
    rw [lorentzSq_add_smul, lorentzForm_basePoint, h1, h2, lorentzForm_comm]
    simp [lorentzForm, lorentzBasePoint]
    ring
  have h5 := lorentzSq_add_basePoint_ne_zero hx
  rw [lorentzBoost, Units.val_mul, ← mulVec_mulVec, coe_lorentzReflection, coe_lorentzReflection,
    h3, mulVec_smul, lorentzReflectionMatrix_mulVec, h4]
  have h6 : -(2 / lorentzSq (x + (1 : ℝ) • lorentzBasePoint n) *
      (lorentzSq (x + (1 : ℝ) • lorentzBasePoint n) / 2)) = -1 := by
    field_simp
  rw [h6]
  ext k
  simp

/-- The matrix `lorentzBoost` lies in `SO(n, 1)⁺`. -/
theorem lorentzBoost_mem {x : Fin n ⊕ Unit → ℝ} (hx : x ∈ lorentzSheet n) :
    lorentzBoost hx ∈ properLorentzGroup n := by
  refine mem_properLorentzGroup_iff.2
    ⟨mul_mem (lorentzReflection_mem _ _) (lorentzReflection_mem _ _), ?_, ?_⟩
  · rw [lorentzBoost, Units.val_mul, det_mul, coe_lorentzReflection, coe_lorentzReflection,
      det_lorentzReflectionMatrix (lorentzSq_add_basePoint_ne_zero hx),
      det_lorentzReflectionMatrix lorentzSq_basePoint_ne_zero]
    norm_num
  · rw [← mulVec_lorentzBasePoint (lorentzBoost hx).1, lorentzBoost_mulVec]
    exact (mem_lorentzSheet_iff.1 hx).2

end TopComb
