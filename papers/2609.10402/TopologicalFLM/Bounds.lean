module

public import TopologicalFLM.Matrix
public import TopComb.Index.Basic

@[expose] public section

/-!
# Index inequalities in the notation of the paper

The values lie in the reals with a top element, so there is a direct
comparison with a logarithmic upper bound. Finite values are integral.
-/

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

variable {X : Type*} [TopologicalSpace X]

/-- Theorem 2 with the numerical index and the real upper bound. -/
theorem topologicalFLM_index [T2Space X] [Nonempty X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
    (h : CW.StrongRegular X) (τ : C(X, X)) (hi : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (hperm : CW.PermutesCells τ) :
    index τ ≤ ↑(4 * Real.log (Nat.card (CW.Vertex X)) * Real.log (Nat.card (CW.Facet X))) := by
  apply (topologicalFLM h τ hi hf hperm).index_le
  exact Nat.floor_le (by positivity)

/-- Theorem 12 with the numerical index, including the empty region. -/
theorem matrixBound_index {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (B : Fin m → Fin n → ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    index (matrixNeg B ρ) ≤ ↑(min ((m : ℝ) - 1) (min ((n : ℝ) - 1)
      (4 * Real.log (2 * (m : ℝ)) * Real.log (2 * (n : ℝ)) / ρ^2))) := by
  apply (matrixBound hm hn B hB hρ hρ').index_le
  have h1 : (1 : ℕ) ≤ m := hm
  have h2 : (1 : ℕ) ≤ n := hn
  rw [Nat.cast_min, Nat.cast_min, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
  refine min_le_min le_rfl (min_le_min le_rfl ?_)
  unfold targetDim
  have hp : 0 ≤ 4 * Real.log (↑(2*n) : ℝ) * Real.log (↑(2*m) : ℝ) / ρ^2 := by positivity
  refine (Nat.floor_le hp).trans_eq ?_
  push_cast
  ring

end TopologicalFLM
