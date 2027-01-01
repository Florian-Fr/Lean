module

public import TopComb.RealChains.Model
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The dimension of the parameter space

Adjacent rank products cancel after summation over the arrows.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}

theorem entry_count (b c : ℕ) : finrank ℝ (Vec b →L[ℝ] Vec c) = b*c := by
  let f : (Vec b →ₗ[ℝ] Vec c) ≃ₗ[ℝ] (Vec b →L[ℝ] Vec c) := LinearMap.toContinuousLinearMap
  rw [← f.finrank_eq,Module.finrank_linearMap ℝ ℝ]
  simp [Vec]

theorem telescope (h : Feasible n a r) (i : Fin n) :
    r (i.val+1) * (a i.val + a (i.val+1) - r i.val - r (i.val+1)) +
      r i.val * r (i.val+1) =
    r (i.val+1) * (a i.val - r (i.val+1)) +
      (a (i.val+1) - r (i.val+2)) * r (i.val+1) + r (i.val+1) * r (i.val+2) := by
  have hl := h.2.2 i.val i.isLt.le
  have hr : r (i.val+1) + r (i.val+2) ≤ a (i.val+1) := h.2.2 (i.val+1) i.isLt
  rw [mul_comm (a _ - _),← mul_add,← mul_add,mul_comm (r i.val),← mul_add]
  congr 1
  omega

theorem count (h : Feasible n a r) :
    finrank ℝ (Param n a r) = TopComb.ChainOpt.dim n a r := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => telescope h i)
  have H : ∑ i : Fin n, r i.val * r (i.val+1) =
      ∑ i : Fin n, r (i.val+1) * r (i.val+2) := by
    let g := fun i : Fin (n+1) => r i.val * r (i.val+1)
    have he := (Fin.sum_univ_castSucc g).symm.trans (Fin.sum_univ_succ g)
    simpa [g,h.1,h.2.1] using he
  simp only [Finset.sum_add_distrib,H] at hh
  unfold Param Slopes Blocks I W TopComb.ChainOpt.dim
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype,Fin.sum_univ_castSucc,
    ← Fin.sum_univ_eq_sum_range]
  simp only [entry_count,Fin.val_castSucc,Fin.val_last,h.2.1,zero_mul,add_zero]
  exact (Nat.add_right_cancel hh).symm

end TopComb.RealChains
