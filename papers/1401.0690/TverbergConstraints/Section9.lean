module

public import TopComb.Tverberg.Constraints.BMZDimensions
public import TopComb.ColoredTverberg.Main

@[expose] public section

/-!
# Section 9: optimal colored Tverberg and the colored dimension theorem

The optimal colored Tverberg theorem is proved in the shared library
(`exists_colored_tverberg_partition`). It discharges the BMZ input in the dimension-constrained
conclusion.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

/-- **Theorem 9.1**, the optimal colored Tverberg theorem of
Blagojević, Matschke, and Ziegler. -/
theorem theorem_9_1 {r d N c : ℕ} (hr : Nat.Prime r)
    (hN : (r - 1) * (d + 1) ≤ N) (col : Fin (N + 1) → Fin c)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1))) :=
  exists_colored_tverberg_partition hr d N c hN col hcol f hf

/-- **Theorem 9.3**, from the optimal colored Tverberg theorem
in target dimension `d+1`. -/
theorem theorem_9_3 {r d k N c : ℕ} (hr : Nat.Prime r)
    (hk : (r - 1) * d ≤ r * k)
    (hN : (r - 1) * (d + 2) ≤ N) (col : Fin (N + 1) → Fin c)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      (∀ i, Set.InjOn col (σ i : Set _)) ∧ ∀ i, (σ i).card ≤ k + 1 :=
  exists_bmz_dimension_bound hr.two_le (exists_colored_tverberg_partition hr (d + 1)) hk hN col hcol
    f hf

end TverbergConstraints
