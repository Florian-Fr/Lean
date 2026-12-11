module

public import TopComb.Tverberg.Constraints.Method

@[expose] public section

/-!
# Section 4: Tverberg unavoidable subcomplexes

Paper-facing forms of Lemma 4.1, Lemma 4.2, and Theorem 4.3. Their reusable
proofs and definitions are in `TopComb.Tverberg.Constraints`.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

variable {r N d c : ℕ}

export TopComb (IsTvPartition TvUnavoidable cxAtMost cxInduced cxNonuniform)

/-- General form following Lemma 4.1. -/
theorem lemma_4_1 (S : Finset (Fin (N + 1))) (s : ℕ)
    (hS : S.card + 1 ≤ (s + 1) * r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxAtMost S s) :=
  tvUnavoidable_cxAtMost S s hS f

/-- Lemma 4.1(i): an induced simplex missing at most `r-1` vertices. -/
theorem lemma_4_1_i (S : Finset (Fin (N + 1))) (hS : (univ \ S).card < r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxInduced S) :=
  tvUnavoidable_cxInduced S hS f

/-- Lemma 4.1(ii): at most one vertex in a class of size at most `2r-1`. -/
theorem lemma_4_1_ii (S : Finset (Fin (N + 1))) (hS : S.card < 2 * r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxAtMost S 1) :=
  tvUnavoidable_cxAtMost_one S hS f

/-- Lemma 4.1(iii): the uniform skeleton. -/
theorem lemma_4_1_iii (k : ℕ) (hN : N + 1 < r * (k + 2))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    TvUnavoidable r f ((Cx.full N).skel k) := tvUnavoidable_skeleton k hN f

/-- Lemma 4.1(iv): the nonuniform skeleton. -/
theorem lemma_4_1_iv (S : Finset (Fin (N + 1))) (k s : ℕ)
    (hs : s ≤ r) (hS : (univ \ S).card ≤ r - s)
    (hN : N + 1 < r * (k + 1) + s)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f (cxNonuniform S k) :=
  tvUnavoidable_cxNonuniform S k s hs hS hN f

/-- Lemma 4.2, the second key constraint lemma. -/
theorem lemma_4_2 (hpp : IsPrimePow r) (hN : (r - 1) * (d + 2) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N))
    (K : Cx N) (hK : TvUnavoidable r f K) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧ ∀ i, σ i ∈ K.faces :=
  exists_tvPartition_mem_unavoidable_one hpp hN f hf K hK

/-- Theorem 4.3, simultaneous unavoidable constraints. -/
theorem theorem_4_3 (hpp : IsPrimePow r) (hN : (r - 1) * (d + 1 + c) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N))
    (K : Fin c → Cx N) (hK : ∀ t, TvUnavoidable r f (K t)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      IsTvPartition f σ ∧ ∀ i t, σ i ∈ (K t).faces :=
  exists_tvPartition_mem_unavoidable hpp hN f hf K hK

end TverbergConstraints
