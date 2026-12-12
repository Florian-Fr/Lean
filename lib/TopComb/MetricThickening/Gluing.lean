module

public import TopComb.MetricThickening.Transport
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Gluing finite transport plans

Two couplings with a common marginal compose by summing over that marginal,
with each summand divided by its positive mass.
-/

noncomputable section

open Finsupp Finset

namespace TopComb.FiniteProbability.Coupling

variable {X Y Z : Type*} {μ : FiniteProbability X} {ν : FiniteProbability Y}
  {ξ : FiniteProbability Z}

/-- A coupling specified by a nonnegative matrix with the given finite marginals. -/
def ofMatrix (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y ≠ 0 → x ∈ μ.weights.support ∧ y ∈ ν.weights.support)
    (hr : ∀ x, ∑ y ∈ ν.weights.support, w x y = μ.weights x)
    (hc : ∀ y, ∑ x ∈ μ.weights.support, w x y = ν.weights y) : Coupling μ ν where
  weights := Finsupp.onFinset (μ.weights.support ×ˢ ν.weights.support)
    (fun p => w p.1 p.2) (fun p hp => Finset.mem_product.mpr (hs p.1 p.2 hp))
  nonneg p := hw p.1 p.2
  fst_eq := by
    classical
    ext x
    rw [Finsupp.mapDomain_apply, Finsupp.sum_onFinset _ _ _ _ (by simp)]
    simp only [Finset.sum_product, Finsupp.single_apply]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hx
    · exact hr x
    · exact (Finsupp.notMem_support_iff.mp hx).symm
  snd_eq := by
    classical
    ext y
    rw [Finsupp.mapDomain_apply, Finsupp.sum_onFinset _ _ _ _ (by simp)]
    simp only [Finset.sum_product, Finsupp.single_apply]
    simp_rw [Finset.sum_ite_eq']
    split_ifs with hy
    · exact hc y
    · simp [Finsupp.notMem_support_iff.mp hy]

@[simp] theorem ofMatrix_weights (w : X → Y → ℝ) (hw hs hr hc) (x : X) (y : Y) :
    (ofMatrix (μ := μ) (ν := ν) w hw hs hr hc).weights (x, y) = w x y := rfl

/-- The matrix obtained by gluing over the common marginal. -/
def glueWeight (π : Coupling μ ν) (σ : Coupling ν ξ) (x : X) (z : Z) : ℝ :=
  ∑ y ∈ ν.weights.support, π.weights (x, y) * σ.weights (y, z) / ν.weights y

theorem glueWeight_nonneg (π : Coupling μ ν) (σ : Coupling ν ξ) (x : X) (z : Z) :
    0 ≤ glueWeight π σ x z := by
  exact Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (π.nonneg _) (σ.nonneg _)) (ν.nonneg y)

theorem glueWeight_support (π : Coupling μ ν) (σ : Coupling ν ξ) (x : X) (z : Z)
    (h : glueWeight π σ x z ≠ 0) : x ∈ μ.weights.support ∧ z ∈ ξ.weights.support := by
  constructor
  · by_contra hx
    have hμ := Finsupp.notMem_support_iff.mp hx
    apply h
    apply Finset.sum_eq_zero
    intro y _
    have hz : π.weights (x, y) = 0 := le_antisymm
      ((π.weight_le_fst x y).trans_eq hμ) (π.nonneg _)
    simp [hz]
  · by_contra hz
    have hξ := Finsupp.notMem_support_iff.mp hz
    apply h
    apply Finset.sum_eq_zero
    intro y _
    have hw : σ.weights (y, z) = 0 := le_antisymm
      ((σ.weight_le_snd y z).trans_eq hξ) (σ.nonneg _)
    simp [hw]

theorem glueWeight_row (π : Coupling μ ν) (σ : Coupling ν ξ) (x : X) :
    ∑ z ∈ ξ.weights.support, glueWeight π σ x z = μ.weights x := by
  unfold glueWeight
  simp only [div_eq_mul_inv]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ ν.weights.support, π.weights (x, y) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Finset.sum_mul, ← Finset.mul_sum, σ.row_sum]
      have hν := Finsupp.mem_support_iff.mp hy
      field_simp
    _ = μ.weights x := π.row_sum x

theorem glueWeight_col (π : Coupling μ ν) (σ : Coupling ν ξ) (z : Z) :
    ∑ x ∈ μ.weights.support, glueWeight π σ x z = ξ.weights z := by
  unfold glueWeight
  simp only [div_eq_mul_inv]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ ν.weights.support, σ.weights (y, z) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Finset.sum_mul, ← Finset.sum_mul, π.col_sum]
      have hν := Finsupp.mem_support_iff.mp hy
      field_simp
    _ = ξ.weights z := σ.col_sum z

/-- The outer coupling resulting from finite gluing. -/
def glue (π : Coupling μ ν) (σ : Coupling ν ξ) : Coupling μ ξ :=
  ofMatrix (glueWeight π σ) (glueWeight_nonneg π σ) (glueWeight_support π σ)
    (glueWeight_row π σ) (glueWeight_col π σ)

@[simp] theorem weights_glue (π : Coupling μ ν) (σ : Coupling ν ξ) (x : X) (z : Z) :
    (glue π σ).weights (x, z) =
      ∑ y ∈ ν.weights.support, π.weights (x, y) * σ.weights (y, z) / ν.weights y := rfl

end TopComb.FiniteProbability.Coupling
