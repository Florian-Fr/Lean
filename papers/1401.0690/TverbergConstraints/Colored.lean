module

public import TopComb.Tverberg.Constraints.Colored

@[expose] public section

/-! # Section 5: weak colored versions of Tverberg -/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

variable {r d N c : ℕ}

/-- **Lemma 5.1.** At most `2r-1` vertices can be constrained to occur
at most once in every face of a Tverberg partition. -/
theorem lemma_5_1 (hpp : IsPrimePow r) (hN : (r - 1) * (d + 2) ≤ N)
    (S : Finset (Fin (N + 1))) (hS : S.card ≤ 2 * r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, (σ i ∩ S).card ≤ 1 :=
  exists_tvPartition_one_color hpp hN S (by have := hpp.two_le; omega) f hf

/-- **Corollary 5.2.** Colored Radon with one class of three vertices. -/
theorem corollary_5_2 (S : Finset (Fin (d + 2 + 1))) (hS : S.card = 3)
    (f : (Fin (d + 2 + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex (d + 2))) :
    ∃ σ : Fin 2 → Finset (Fin (d + 2 + 1)), IsTvPartition f σ ∧
      ∀ i, (σ i ∩ S).card ≤ 1 :=
  lemma_5_1 Nat.prime_two.isPrimePow (by omega) S (by omega) f hf

/-- **Theorem 5.3.** Weak colored Tverberg with `d+1` color classes. -/
theorem theorem_5_3 (hpp : IsPrimePow r) (hN : (r - 1) * (2 * d + 2) ≤ N)
    (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ 2 * r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set _) :=
  exists_rainbow_tvPartition hpp (by
    rw [show d + 1 + (d + 1) = 2 * d + 2 by omega]
    exact hN) col (fun t => by have := hpp.two_le; have := hcol t; omega) f hf

/-- **Theorem 5.4.** The weak colored theorem with fewer colors.
The lower bound on `c` is the paper's feasibility condition; the shared
theorem proves the conclusion without needing it as a separate assumption. -/
theorem theorem_5_4 (hpp : IsPrimePow r) (_hc : (r - 1) * d ≤ r * (c - 1))
    (hN : (r - 1) * (d + 1 + c) ≤ N) (col : Fin (N + 1) → Fin c)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ 2 * r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set _) :=
  exists_rainbow_tvPartition hpp hN col
    (fun t => by have := hpp.two_le; have := hcol t; omega) f hf

end TverbergConstraints
