module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Real subspaces that are invariant under a circle action with positive weights

Let the circle act on `ℂⁿ` by `g z = (g^{m_i} z_i)_i` with weights `m_i ≥ 1`. A real subspace `U` of
`ℂⁿ` that is invariant under the action is a complex subspace, and it is the direct sum of its
intersections with the coordinate subspaces `{z | z_i = 0 if m_i ≠ k}` of the weights `k`: it is
invariant under the derivative `X = diag(√-1 m_i)` of the action, the projection to the weight `k`
is a real polynomial in `X²`, and the multiplication by `√-1` is a real polynomial in `X`.

* `TopComb.StageLocalization.diagonal`: the operator `diag(c)` on `ℂⁿ`;
* `TopComb.StageLocalization.multipliers`: the real algebra of the `c` with `diag(c) U ⊆ U`;
* `TopComb.StageLocalization.weightIndicator_mem_multipliers`,
  `TopComb.StageLocalization.I_mem_multipliers`: the two statements.
-/

@[expose] public section

noncomputable section

open Function Topology Filter Module

open scoped InnerProductSpace

namespace TopComb.StageLocalization

variable {n : ℕ}

/-- The diagonal operator `z ↦ (c_i z_i)_i` on `ℂⁿ`. -/
def diagonal (c : Fin n → ℂ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ c i * z i
      map_add' := fun z w ↦ by ext i; exact mul_add _ _ _
      map_smul' := fun a z ↦ by ext i; exact mul_left_comm _ _ _ }

@[simp] theorem diagonal_apply (c : Fin n → ℂ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagonal c z i = c i * z i := rfl

/-- Real diagonal operators are symmetric. -/
theorem inner_diagonal_left {c : Fin n → ℂ} (hc : ∀ i, (starRingEnd ℂ) (c i) = c i)
    (z w : EuclideanSpace ℂ (Fin n)) : ⟪diagonal c z, w⟫_ℂ = ⟪z, diagonal c w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagonal_apply, diagonal_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, hc]
  ring

/-- The real algebra of the `c ∈ ℂⁿ` for which `diag(c)` maps `U` into itself. -/
def multipliers (U : Submodule ℝ (EuclideanSpace ℂ (Fin n))) : Subalgebra ℝ (Fin n → ℂ) where
  carrier := {c | ∀ z ∈ U, diagonal c z ∈ U}
  mul_mem' {c d} hc hd z hz := by
    have h : diagonal (c * d) z = diagonal c (diagonal d z) := by
      ext i
      exact mul_assoc _ _ _
    rw [h]
    exact hc _ (hd z hz)
  add_mem' {c d} hc hd z hz := by
    have h : diagonal (c + d) z = diagonal c z + diagonal d z := by
      ext i
      exact add_mul _ _ _
    rw [h]
    exact U.add_mem (hc z hz) (hd z hz)
  algebraMap_mem' r z hz := by
    have h : diagonal (algebraMap ℝ (Fin n → ℂ) r) z = r • z := by
      ext i
      exact (Complex.real_smul (x := r) (z := z i)).symm
    rw [h]
    exact U.smul_mem r hz

/-- The action of the circle on `ℂⁿ` with the weights `m_i`: `g z = (g^{m_i} z_i)_i`. -/
def weightAct (m : Fin n → ℕ) (g : Circle) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  diagonal fun i ↦ ((g ^ m i : Circle) : ℂ)

/-- The function that is `1` at the indices of weight `k` and `0` at the others. -/
def weightIndicator (m : Fin n → ℕ) (k : ℕ) (i : Fin n) : ℂ := if m i = k then 1 else 0

/-- An invariant real subspace is invariant under the derivative of the action. -/
theorem derivative_mem_multipliers {m : Fin n → ℕ} {U : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    (hU : ∀ g : Circle, ∀ z ∈ U, weightAct m g z ∈ U) :
    (fun i ↦ Complex.I * m i) ∈ multipliers U := by
  intro z hz
  have hd : HasDerivAt (fun t : ℝ ↦ weightAct m (Circle.exp t) z)
      (diagonal (fun i ↦ Complex.I * m i) z) 0 := by
    suffices h : HasDerivAt (fun (t : ℝ) (i : Fin n) ↦ weightAct m (Circle.exp t) z i)
        (fun i ↦ diagonal (fun i ↦ Complex.I * m i) z i) 0 from
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    refine hasDerivAt_pi.2 fun i ↦ ?_
    have h₁ : HasDerivAt (fun t : ℝ ↦ Complex.exp ((m i * Complex.I : ℂ) * t) * z i)
        (Complex.exp ((m i * Complex.I : ℂ) * (0 : ℝ)) * (m i * Complex.I * 1) * z i) 0 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul _).cexp).mul_const _
    have h₂ : (fun t : ℝ ↦ weightAct m (Circle.exp t) z i) =
        fun t : ℝ ↦ Complex.exp ((m i * Complex.I : ℂ) * t) * z i := by
      funext t
      change ((Circle.exp t ^ m i : Circle) : ℂ) * z i = _
      rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [h₂]
    convert h₁ using 1
    rw [diagonal_apply]
    simp [mul_comm]
  refine (U.isClosed_of_finiteDimensional).mem_of_tendsto hd.tendsto_slope_zero
    (.of_forall fun t ↦ ?_)
  refine U.smul_mem _ (U.sub_mem ?_ ?_)
  · exact hU _ z hz
  · exact hU _ z hz

/-- **The weight spaces of an invariant real subspace**: the projection to the coordinates of the
weight `k` maps `U` into itself. -/
theorem weightIndicator_mem_multipliers {m : Fin n → ℕ}
    {U : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    (hU : ∀ g : Circle, ∀ z ∈ U, weightAct m g z ∈ U) (k : ℕ) :
    weightIndicator m k ∈ multipliers U := by
  have hX := derivative_mem_multipliers hU
  let s := (Finset.univ.image m).erase k
  -- the interpolation polynomial of the squares of the weights
  have hp : (∏ l ∈ s, (((l : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ •
      ((fun i ↦ Complex.I * m i) ^ 2 + algebraMap ℝ (Fin n → ℂ) ((l : ℝ) ^ 2)))) ∈ multipliers U :=
    Subalgebra.prod_mem _ fun l _ ↦ Subalgebra.smul_mem _
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ hX 2) (Subalgebra.algebraMap_mem _ _)) _
  have hf (l : ℕ) (i : Fin n) : (((l : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ •
      ((fun i ↦ Complex.I * m i) ^ 2 + algebraMap ℝ (Fin n → ℂ) ((l : ℝ) ^ 2))) i =
        ((l : ℂ) ^ 2 - (k : ℂ) ^ 2)⁻¹ * ((l : ℂ) ^ 2 - (m i : ℂ) ^ 2) := by
    change (((l : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ : ℝ) •
      ((Complex.I * m i) ^ 2 + (((l : ℝ) ^ 2 : ℝ) : ℂ)) = _
    rw [Complex.real_smul, mul_pow, Complex.I_sq]
    push_cast
    ring
  convert hp using 1
  funext i
  rw [Finset.prod_apply]
  simp_rw [hf]
  by_cases hi : m i = k
  · refine (ite_eq_left hi).trans (Finset.prod_eq_one fun l hl ↦ ?_).symm
    rw [hi]
    refine inv_mul_cancel₀ (sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hl).1 ?_)
    exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast h)
  · refine (ite_eq_right hi).trans (Finset.prod_eq_zero (i := m i) ?_ ?_).symm
    · exact Finset.mem_erase.2 ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    · rw [sub_self, mul_zero]

/-- **An invariant real subspace is a complex subspace**, if all weights are positive. -/
theorem I_mem_multipliers {m : Fin n → ℕ} (hm : ∀ i, m i ≠ 0)
    {U : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    (hU : ∀ g : Circle, ∀ z ∈ U, weightAct m g z ∈ U) : (fun _ ↦ Complex.I) ∈ multipliers U := by
  have hX := derivative_mem_multipliers hU
  have hp : (∑ k ∈ Finset.univ.image m, ((k : ℝ)⁻¹ • weightIndicator m k) *
      fun i ↦ Complex.I * m i) ∈ multipliers U :=
    Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _
      (Subalgebra.smul_mem _ (weightIndicator_mem_multipliers hU k) _) hX
  convert hp using 1
  funext i
  have h (k : ℕ) : (((k : ℝ)⁻¹ • weightIndicator m k) * fun i ↦ Complex.I * m i) i =
      if m i = k then Complex.I else 0 := by
    change ((k : ℝ)⁻¹ • weightIndicator m k i) * (Complex.I * m i) = _
    rw [weightIndicator]
    split_ifs with hi
    · have h₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hi ▸ hm i)
      rw [Complex.real_smul, hi]
      push_cast
      field_simp
    · rw [smul_zero, zero_mul]
  rw [Finset.sum_apply]
  simp_rw [h]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

/-- The complex subspace given by an invariant real subspace. -/
def complexSubspace {m : Fin n → ℕ} (hm : ∀ i, m i ≠ 0)
    (U : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
    (hU : ∀ g : Circle, ∀ z ∈ U, weightAct m g z ∈ U) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) where
  __ := U.toAddSubmonoid
  smul_mem' a z hz := by
    have h : a • z = a.re • z + a.im • diagonal (fun _ ↦ Complex.I) z := by
      ext i
      change a * z i = (a.re : ℝ) • z i + (a.im : ℝ) • (Complex.I * z i)
      rw [Complex.real_smul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im a]
      ring
    rw [h]
    exact U.add_mem (U.smul_mem _ hz) (U.smul_mem _ (I_mem_multipliers hm hU z hz))

theorem mem_complexSubspace {m : Fin n → ℕ} (hm : ∀ i, m i ≠ 0)
    {U : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    (hU : ∀ g : Circle, ∀ z ∈ U, weightAct m g z ∈ U) {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ complexSubspace hm U hU ↔ z ∈ U := Iff.rfl

end TopComb.StageLocalization
