module

public import TopComb.StageTangent.OperatorParts
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Equivariant complex vector bundles over circle spaces

Let the circle act on `X` and, with the integral weights `k_1, …, k_n`, on `ℂⁿ`. A complex vector
bundle in `ℂⁿ` over `X` is equivariant if `g` maps its fibre over `x` onto the fibre over `g x`.

For a set `A` of integers let `P_A` be the projection of `ℂⁿ` to the coordinates whose weights are
in `A`. If `P_A` preserves the fibres of `E`, then the part `E_A = P_A(E)` is an equivariant bundle.
This is the case for every `A` if the action on `X` is trivial, and for the set of the `m` with
`wᵐ = λ` if the element `w` of the circle acts trivially on `X`; in the last case `E_A` is the
bundle of the eigenspaces of `w` for the eigenvalue `λ`.

* `TopComb.StageTangent.CircleBundle`: equivariant bundles;
* `TopComb.StageTangent.CircleBundle.part`, `TopComb.StageTangent.CircleBundle.IsSplit`: the part
  given by a set of weights;
* `TopComb.StageTangent.CircleBundle.isSplit_of_trivial`,
  `TopComb.StageTangent.CircleBundle.isSplit_eigen`: the two cases above;
* `TopComb.StageTangent.RealStructure`: conjugations that commute with the action.
-/

@[expose] public section

noncomputable section

open Set Function Module

open scoped InnerProductSpace ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization

variable {n : ℕ}

/-! ### Operators on `ℂⁿ` -/

/-- The operator `diag(g^{k_1}, …, g^{k_n})`. -/
def weightOp (k : Fin n → ℤ) (g : Circle) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  diagonal fun i ↦ ((g ^ k i : Circle) : ℂ)

@[simp] theorem weightOp_apply (k : Fin n → ℤ) (g : Circle) (v : EuclideanSpace ℂ (Fin n))
    (i : Fin n) : weightOp k g v i = ((g ^ k i : Circle) : ℂ) * v i := rfl

theorem weightOp_mul (k : Fin n → ℤ) (g h : Circle) (v : EuclideanSpace ℂ (Fin n)) :
    weightOp k (g * h) v = weightOp k g (weightOp k h v) := by
  ext i
  simp only [weightOp_apply]
  rw [mul_zpow, Circle.coe_mul, mul_assoc]

@[simp] theorem weightOp_one (k : Fin n → ℤ) (v : EuclideanSpace ℂ (Fin n)) :
    weightOp k 1 v = v := by
  ext i
  rw [weightOp_apply, one_zpow, Circle.coe_one, one_mul]

open Classical in
/-- The projection of `ℂⁿ` to the coordinates whose weights are in `A`. -/
def coordProj (k : Fin n → ℤ) (A : Set ℤ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  diagonal fun i ↦ if k i ∈ A then 1 else 0

open Classical in
theorem coordProj_apply (k : Fin n → ℤ) (A : Set ℤ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    coordProj k A v i = if k i ∈ A then v i else 0 := by
  rw [coordProj, diagonal_apply]
  split_ifs
  · exact one_mul _
  · exact zero_mul _

theorem coordProj_apply_mem {k : Fin n → ℤ} {A : Set ℤ} (v : EuclideanSpace ℂ (Fin n)) {i : Fin n}
    (h : k i ∈ A) : coordProj k A v i = v i := by rw [coordProj_apply, ite_eq_left h]

theorem coordProj_apply_notMem {k : Fin n → ℤ} {A : Set ℤ} (v : EuclideanSpace ℂ (Fin n))
    {i : Fin n} (h : k i ∉ A) : coordProj k A v i = 0 := by rw [coordProj_apply, ite_eq_right h]

theorem coordProj_coordProj (k : Fin n → ℤ) (A B : Set ℤ) (v : EuclideanSpace ℂ (Fin n)) :
    coordProj k A (coordProj k B v) = coordProj k (A ∩ B) v := by
  ext i
  by_cases hA : k i ∈ A
  · rw [coordProj_apply_mem _ hA]
    by_cases hB : k i ∈ B
    · rw [coordProj_apply_mem _ hB, coordProj_apply_mem _ (mem_inter hA hB)]
    · rw [coordProj_apply_notMem _ hB, coordProj_apply_notMem _ fun h : k i ∈ A ∩ B ↦ hB h.2]
  · rw [coordProj_apply_notMem _ hA, coordProj_apply_notMem _ fun h : k i ∈ A ∩ B ↦ hA h.1]

theorem coordProj_idem (k : Fin n → ℤ) (A : Set ℤ) (v : EuclideanSpace ℂ (Fin n)) :
    coordProj k A (coordProj k A v) = coordProj k A v := by
  rw [coordProj_coordProj, inter_self]

theorem inner_coordProj_left (k : Fin n → ℤ) (A : Set ℤ) (v w : EuclideanSpace ℂ (Fin n)) :
    ⟪coordProj k A v, w⟫_ℂ = ⟪v, coordProj k A w⟫_ℂ := by
  refine inner_diagonal_left (fun i ↦ ?_) v w
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem coordProj_weightOp (k : Fin n → ℤ) (A : Set ℤ) (g : Circle)
    (v : EuclideanSpace ℂ (Fin n)) :
    coordProj k A (weightOp k g v) = weightOp k g (coordProj k A v) := by
  ext i
  by_cases hA : k i ∈ A
  · rw [weightOp_apply, coordProj_apply_mem _ hA, coordProj_apply_mem _ hA, weightOp_apply]
  · rw [weightOp_apply, coordProj_apply_notMem _ hA, coordProj_apply_notMem _ hA, mul_zero]

/-- A vector is fixed by `P_A` if its coordinates with weights outside `A` are zero. -/
theorem coordProj_eq_self_iff {k : Fin n → ℤ} {A : Set ℤ} {v : EuclideanSpace ℂ (Fin n)} :
    coordProj k A v = v ↔ ∀ i, k i ∉ A → v i = 0 := by
  refine ⟨fun h i hi ↦ by rw [← h, coordProj_apply_notMem _ hi], fun h ↦ ?_⟩
  ext i
  by_cases hA : k i ∈ A
  · exact coordProj_apply_mem _ hA
  · rw [coordProj_apply_notMem _ hA, h i hA]

/-! ### Weights and characters -/

/-- The element `e^i` of the circle has infinite order. -/
theorem zpow_exp_one_injective : Injective fun m : ℤ ↦ Circle.exp 1 ^ m := by
  intro a b h
  by_contra hab
  have h₁ : Circle.exp ((a - b : ℤ) : ℝ) = 1 := by
    have h₂ : Circle.exp 1 ^ (a - b) = 1 := by rw [zpow_sub, mul_inv_eq_one]; exact h
    rw [← h₂, ← Circle.exp_zsmul, zsmul_eq_mul, mul_one]
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h₁
  have hm₀ : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, Int.cast_eq_zero] at hm
    omega
  refine irrational_pi ⟨((a - b : ℤ) : ℚ) / (m * 2), ?_⟩
  have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm₀
  push_cast at hm ⊢
  rw [hm]
  field_simp

/-- A vector on which the circle acts with the weight `m` has only coordinates of the weight `m`. -/
theorem eq_zero_of_weightOp {k : Fin n → ℤ} {m : ℤ} {v : EuclideanSpace ℂ (Fin n)}
    (h : ∀ g : Circle, weightOp k g v = ((g ^ m : Circle) : ℂ) • v) {i : Fin n} (hi : k i ≠ m) :
    v i = 0 := by
  by_contra hv
  have h₁ := congrFun (congrArg WithLp.ofLp (h (Circle.exp 1))) i
  exact hi (zpow_exp_one_injective (Circle.coe_injective (mul_right_cancel₀ hv h₁)))

/-! ### Equivariant bundles -/

section Bundles

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- **An equivariant complex vector bundle** in `ℂⁿ`, where the circle acts on `ℂⁿ` with integral
weights. -/
structure CircleBundle (X : Type) [TopologicalSpace X] [MulAction Circle X] (n : ℕ) where
  /-- The vector bundle. -/
  bundle : ComplexProjectionBundle X (EuclideanSpace ℂ (Fin n))
  /-- The weights of the action on `ℂⁿ`. -/
  weight : Fin n → ℤ
  smul_mem : ∀ (g : Circle) x, ∀ v ∈ bundle.fiber x, weightOp weight g v ∈ bundle.fiber (g • x)

namespace CircleBundle

variable (E : CircleBundle X n)

/-- The pullback along an equivariant map. -/
def pullback {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] (f : C(Y, X))
    (hf : ∀ (g : Circle) y, f (g • y) = g • f y) : CircleBundle Y n where
  bundle := E.bundle.pullback f
  weight := E.weight
  smul_mem g y v hv := by
    rw [fiber_pullback, hf]
    exact E.smul_mem g _ v hv

theorem smul_mem_iff (g : Circle) (x : X) (v : EuclideanSpace ℂ (Fin n)) :
    weightOp E.weight g v ∈ E.bundle.fiber (g • x) ↔ v ∈ E.bundle.fiber x := by
  refine ⟨fun h ↦ ?_, E.smul_mem g x v⟩
  have h₁ := E.smul_mem g⁻¹ _ _ h
  rwa [← weightOp_mul, inv_mul_cancel, weightOp_one, inv_smul_smul] at h₁

/-- The projection to the coordinates with weights in `A` preserves the fibres. -/
def IsSplit (A : Set ℤ) : Prop :=
  ∀ x, ∀ v ∈ E.bundle.fiber x, coordProj E.weight A v ∈ E.bundle.fiber x

variable {E}

theorem IsSplit.isPart {A : Set ℤ} (h : E.IsSplit A) : IsPart E.bundle (coordProj E.weight A) :=
  ⟨coordProj_idem _ _, inner_coordProj_left _ _, h⟩

theorem IsSplit.pullback {A : Set ℤ} (h : E.IsSplit A) {Y : Type} [TopologicalSpace Y]
    [MulAction Circle Y] (f : C(Y, X)) (hf : ∀ (g : Circle) y, f (g • y) = g • f y) :
    (E.pullback f hf).IsSplit A := fun y ↦ h (f y)

/-- **The part of an equivariant bundle** given by the weights in `A`. -/
def part (E : CircleBundle X n) (A : Set ℤ) (h : E.IsSplit A) : CircleBundle X n where
  bundle := compress E.bundle _ h.isPart
  weight := E.weight
  smul_mem g x v hv := by
    rw [mem_fiber_compress] at hv ⊢
    exact ⟨E.smul_mem g x v hv.1, by rw [coordProj_weightOp, hv.2]⟩

theorem mem_fiber_part {A : Set ℤ} {h : E.IsSplit A} {x : X} {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ (E.part A h).bundle.fiber x ↔ v ∈ E.bundle.fiber x ∧ coordProj E.weight A v = v :=
  mem_fiber_compress h.isPart

theorem coordProj_mem_part {A : Set ℤ} (h : E.IsSplit A) {x : X} {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ E.bundle.fiber x) : coordProj E.weight A v ∈ (E.part A h).bundle.fiber x :=
  apply_mem_compress h.isPart hv

/-- The parts of a pullback are the pullbacks of the parts. -/
theorem pullback_part {A : Set ℤ} (h : E.IsSplit A) {Y : Type} [TopologicalSpace Y]
    [MulAction Circle Y] (f : C(Y, X)) (hf : ∀ (g : Circle) y, f (g • y) = g • f y) :
    (E.part A h).pullback f hf = (E.pullback f hf).part A (h.pullback f hf) := rfl

/-- If the element `w` of the circle acts trivially on `X`, and if the condition `m ∈ A` for the
weights `m` depends only on `wᵐ`, then the projection to the weights in `A` is a polynomial in the
operator of `w`, and it preserves the fibres. -/
theorem isSplit_of_zpow {A : Set ℤ} (w : Circle) (hw : ∀ x : X, w • x = x)
    (h : ∀ i j, w ^ E.weight i = w ^ E.weight j → E.weight i ∈ A → E.weight j ∈ A) :
    E.IsSplit A := by
  classical
  intro x v hv
  have key (p : Polynomial ℂ) : diagonal (fun i ↦ p.eval ((w ^ E.weight i : Circle) : ℂ)) v ∈
      E.bundle.fiber x := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      convert Submodule.add_mem _ hp hq using 1
      ext i
      simp only [Polynomial.eval_add, diagonal_apply, PiLp.add_apply, add_mul]
    | monomial m a =>
      have h₁ : ∀ m : ℕ, diagonal (fun i ↦ ((w ^ E.weight i : Circle) : ℂ) ^ m) v ∈
          E.bundle.fiber x := by
        intro m
        induction m with
        | zero =>
          convert hv using 1
          ext i
          simp only [pow_zero, diagonal_apply, one_mul]
        | succ m ih =>
          have h₂ := E.smul_mem w x _ ih
          rw [hw] at h₂
          convert h₂ using 1
          ext i
          simp only [diagonal_apply, weightOp_apply]
          ring
      convert Submodule.smul_mem _ a (h₁ m) using 1
      ext i
      simp only [Polynomial.eval_monomial, diagonal_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  let s : Finset ℂ := Finset.univ.image fun i ↦ ((w ^ E.weight i : Circle) : ℂ)
  let r : ℂ → ℂ := fun c ↦ if ∃ i, E.weight i ∈ A ∧ ((w ^ E.weight i : Circle) : ℂ) = c
    then 1 else 0
  convert key (Lagrange.interpolate s id r) using 1
  ext i
  have h₁ : (Lagrange.interpolate s id r).eval ((w ^ E.weight i : Circle) : ℂ) =
      r ((w ^ E.weight i : Circle) : ℂ) :=
    Lagrange.eval_interpolate_at_node (v := id) r (injOn_id _)
      (Finset.mem_image_of_mem (fun i ↦ ((w ^ E.weight i : Circle) : ℂ)) (Finset.mem_univ i))
  rw [diagonal_apply, h₁]
  by_cases hA : E.weight i ∈ A
  · rw [coordProj_apply_mem _ hA]
    change _ = (if _ then _ else _) * _
    rw [ite_eq_left ⟨i, hA, rfl⟩, one_mul]
  · rw [coordProj_apply_notMem _ hA]
    change _ = (if _ then _ else _) * _
    rw [ite_eq_right, zero_mul]
    rintro ⟨j, hj, hj'⟩
    exact hA (h j i (Circle.coe_injective hj') hj)

/-- If the action on `X` is trivial, then the projections to all sets of weights preserve the
fibres. -/
theorem isSplit_of_trivial (hX : ∀ (g : Circle) (x : X), g • x = x) (A : Set ℤ) : E.IsSplit A :=
  isSplit_of_zpow (Circle.exp 1) (hX _) fun _ _ h hi ↦ zpow_exp_one_injective h ▸ hi

/-- **The eigenspaces.** If the element `w` of the circle acts trivially on `X`, then the fibres are
the direct sums of their intersections with the eigenspaces of `w`. The eigenspace of `λ` belongs to
the weights `m` with `wᵐ = λ`. -/
theorem isSplit_eigen (w : Circle) (hw : ∀ x : X, w • x = x) (c : Circle) :
    E.IsSplit {m | w ^ m = c} :=
  isSplit_of_zpow w hw fun _ _ h hi ↦ h.symm.trans hi

end CircleBundle

/-! ### Real structures -/

/-- **A conjugation** `J` of `ℂⁿ`, that is, a conjugate linear involution, which commutes with the
action and preserves the fibres of the bundle. -/
structure RealStructure (E : CircleBundle X n) where
  /-- The conjugation. -/
  op : EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin n)
  op_op : ∀ v, op (op v) = v
  op_weightOp : ∀ g v, op (weightOp E.weight g v) = weightOp E.weight g (op v)
  op_mem : ∀ x, ∀ v ∈ E.bundle.fiber x, op v ∈ E.bundle.fiber x

namespace RealStructure

variable {E : CircleBundle X n} (J : RealStructure E)

theorem op_real_smul (a : ℝ) (v : EuclideanSpace ℂ (Fin n)) : J.op (a • v) = a • J.op v := by
  rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]

/-- The conjugation as a real linear map. -/
def realOp : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := J.op, map_add' := map_add _, map_smul' := J.op_real_smul }

theorem continuous_op : Continuous J.op := J.realOp.continuous

/-- **The conjugation exchanges the weights** `m` and `-m`: it transforms the operator with the
eigenvalues `f(k_i)` into the operator with the eigenvalues `conj f(-k_i)`. -/
theorem op_diagonal (f : ℤ → ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    J.op (diagonal (fun i ↦ f (E.weight i)) v) =
      diagonal (fun i ↦ conj (f (-E.weight i))) (J.op v) := by
  let e (i : Fin n) : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i 1
  have hv (v : EuclideanSpace ℂ (Fin n)) : v = ∑ i, v i • e i := by
    ext l
    simp [e, Pi.single_apply]
  have he (i : Fin n) : diagonal (fun i ↦ conj (f (-E.weight i))) (J.op (e i)) =
      conj (f (E.weight i)) • J.op (e i) := by
    ext l
    rw [diagonal_apply]
    by_cases hl : E.weight l = -E.weight i
    · rw [hl, neg_neg]
      rfl
    · have h₀ : J.op (e i) l = 0 := by
        refine eq_zero_of_weightOp (m := -E.weight i) (fun g ↦ ?_) hl
        have h₁ : weightOp E.weight g (e i) = ((g ^ E.weight i : Circle) : ℂ) • e i := by
          ext l
          by_cases h : l = i
          · subst h
            rfl
          · simp [e, h]
        rw [← J.op_weightOp, h₁, map_smulₛₗ, zpow_neg, Circle.coe_inv_eq_conj]
      rw [h₀, mul_zero]
      change 0 = _ * J.op (e i) l
      rw [h₀, mul_zero]
  conv_lhs => rw [hv (diagonal _ v)]
  conv_rhs => rw [hv v]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, map_smulₛₗ, map_smul, he, diagonal_apply, map_mul, smul_smul, mul_comm]

/-- The conjugation maps the part of the weights in `A` to the part of the weights in `-A`. -/
theorem op_coordProj (A : Set ℤ) (v : EuclideanSpace ℂ (Fin n)) :
    J.op (coordProj E.weight A v) = coordProj E.weight (Neg.neg ⁻¹' A) (J.op v) := by
  classical
  refine (J.op_diagonal (fun m ↦ if m ∈ A then 1 else 0) v).trans ?_
  congr 2
  funext i
  change conj (if -E.weight i ∈ A then (1 : ℂ) else 0) = if -E.weight i ∈ A then 1 else 0
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- The pullback of a real structure. -/
def pullback {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] (f : C(Y, X))
    (hf : ∀ (g : Circle) y, f (g • y) = g • f y) : RealStructure (E.pullback f hf) where
  op := J.op
  op_op := J.op_op
  op_weightOp := J.op_weightOp
  op_mem y := J.op_mem (f y)

end RealStructure

end Bundles

end TopComb.StageTangent
