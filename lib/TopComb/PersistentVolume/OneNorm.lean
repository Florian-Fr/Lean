module

public import TopComb.Convex.LinearProgrammingDuality
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Minimizing the sum of absolute values subject to linear equations

For `D z = r`, write `z` as the difference of two nonnegative vectors and use both signs of
each equation to form a linear program. Duality supplies a certificate for the minimum over
any linearly ordered field. This applies to the optimization of Section 4.1 of arXiv:1712.05103.
-/

@[expose] public section

noncomputable section

open Matrix Finsupp TopComb.LinearProgram

namespace TopComb.PersistentVolume.OneNorm

variable {F I J : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype I] [Fintype J]

/-- Sum of absolute values of the chain coefficients. -/
def cost (z : I →₀ F) : F := ∑ i, |z i|

/-- Write each coefficient as a difference of nonnegative variables. -/
def split (z : I →₀ F) : I ⊕ I → F := Sum.elim (fun i ↦ (z i)⁺) (fun i ↦ (z i)⁻)

/-- Chain represented by a pair of vectors. -/
def decode : ((I ⊕ I) → F) →ₗ[F] (I →₀ F) :=
  (linearEquivFunOnFinite F F I).symm.toLinearMap.comp
    ((LinearMap.funLeft F F Sum.inl) - (LinearMap.funLeft F F Sum.inr))

/-- Rows of the two inequalities defining each equation. -/
def bothSigns : (J → F) →ₗ[F] (J ⊕ J → F) where
  toFun v := Sum.elim v (-v)
  map_add' x y := by ext j; cases j <;> simp [add_comm]
  map_smul' a x := by ext j; cases j <;> simp

open scoped Classical in
/-- Coefficient matrix of the linear program in the nonnegative variables. -/
def matrix (D : (I →₀ F) →ₗ[F] (J → F)) : Matrix (J ⊕ J) (I ⊕ I) F :=
  LinearMap.toMatrix' (bothSigns.comp (D.comp decode))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem decode_apply (x : I ⊕ I → F) (i : I) :
    decode x i = x (.inl i) - x (.inr i) := by
  simp [decode]

theorem decode_split (z : I →₀ F) : decode (split z) = z := by
  ext i
  rw [decode_apply]
  exact posPart_sub_negPart _

omit [Fintype J] in
theorem bothSigns_le_iff {u v : J → F} : bothSigns u ≤ bothSigns v ↔ v = u := by
  constructor
  · intro h
    ext j
    exact le_antisymm (neg_le_neg_iff.1 (show -u j ≤ -v j from h (.inr j))) (h (.inl j))
  · rintro rfl
    exact le_rfl

variable {D : (I →₀ F) →ₗ[F] (J → F)} {r : J → F}

omit [Fintype J] in
/-- The linear program imposes exactly the equations on the represented chain. -/
theorem mem_primal_iff {x : I ⊕ I → F} :
    x ∈ primal (matrix D) (bothSigns r) ↔ 0 ≤ x ∧ D (decode x) = r := by
  classical
  change (0 ≤ x ∧ bothSigns r ≤ matrix D *ᵥ x) ↔ _
  rw [matrix, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply,
    bothSigns_le_iff]

omit [Fintype J] in
theorem split_mem_primal {z : I →₀ F} (h : D z = r) :
    split z ∈ primal (matrix D) (bothSigns r) := by
  rw [mem_primal_iff, decode_split]
  refine ⟨fun i ↦ ?_, h⟩
  cases i with
  | inl i => exact posPart_nonneg _
  | inr i => exact negPart_nonneg _

theorem dotProduct_split (z : I →₀ F) : (1 : I ⊕ I → F) ⬝ᵥ split z = cost z := by
  simp only [dotProduct, Pi.one_apply, one_mul, Fintype.sum_sum_type, split, Sum.elim_inl,
    Sum.elim_inr, ← Finset.sum_add_distrib, posPart_add_negPart, cost]

theorem cost_decode_le {x : I ⊕ I → F} (hx : 0 ≤ x) :
    cost (decode x) ≤ (1 : I ⊕ I → F) ⬝ᵥ x := by
  simp only [cost, decode_apply, dotProduct, Pi.one_apply, one_mul, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [abs_of_nonneg (show 0 ≤ x (.inl i) from hx _),
    abs_of_nonneg (show 0 ≤ x (.inr i) from hx _)] using abs_sub (x (.inl i)) (x (.inr i))

/-- A dual feasible point whose value equals the cost of the given feasible chain. -/
def Certifies (D : (I →₀ F) →ₗ[F] (J → F)) (r : J → F) (z : I →₀ F) (y : J ⊕ J → F) :
    Prop := D z = r ∧ y ∈ dual (matrix D) 1 ∧ cost z = y ⬝ᵥ bothSigns r

theorem Certifies.minimal {z w : I →₀ F} {y : J ⊕ J → F}
    (h : Certifies D r z y) (hw : D w = r) : cost z ≤ cost w := by
  rw [h.2.2, ← dotProduct_split]
  exact dotProduct_le_dotProduct (split_mem_primal hw) h.2.1

/-- Attainment and a dual certificate for minimizing the sum of absolute values under linear
equations, including the linear program of Section 4.1 of arXiv:1712.05103. -/
theorem exists_certificate (h : ∃ z, D z = r) : ∃ z y, Certifies D r z y := by
  obtain ⟨z₀, hz₀⟩ := h
  have hy₀ : 0 ∈ dual (matrix D) 1 := ⟨le_rfl, by rw [zero_vecMul]; exact zero_le_one⟩
  obtain ⟨x, hx, y, hy, he⟩ := exists_dotProduct_eq ⟨_, split_mem_primal hz₀⟩ ⟨_, hy₀⟩
  have heq := (mem_primal_iff.1 hx).2
  refine ⟨decode x, y, heq, hy, le_antisymm ((cost_decode_le hx.1).trans he.le) ?_⟩
  rw [← dotProduct_split]
  exact dotProduct_le_dotProduct (split_mem_primal heq) hy

end TopComb.PersistentVolume.OneNorm
