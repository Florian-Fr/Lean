module

public import TverbergConstraints.TypeBRainbow
public import TopComb.Tverberg.Constraints.Ambient
public import TopComb.Tverberg.Constraints.RainbowComplex

@[expose] public section

/-!
# Tverberg partitions on the rainbow subcomplex

The join of the color classes is the complex of rainbow faces. Its realization
is closed, so a map to Euclidean space continuous on this join extends to the
whole simplex. The intersection points on rainbow faces belong to the original
domain.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

variable {r d k ℓ N : ℕ}

private theorem rainbow_subcomplex_of_simplex (col : Fin (N + 1) → Fin k)
    (htv : ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) →
      ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
        ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1)))) :
    TverbergCx r d (rainbowComplex col) := by
  intro f hf
  obtain ⟨g, hg, hgf⟩ := exists_continuous_extension (Cx.isClosed_space _) hf
  obtain ⟨σ, ⟨hne, hdisj, y, hy⟩, hrain⟩ := htv g hg.continuousOn
  have hσ (i) : σ i ∈ (rainbowComplex col).faces := ⟨hne i, hrain i⟩
  refine ⟨σ, hσ, hdisj, y, fun i => ?_⟩
  obtain ⟨x, hx, he⟩ := hy i
  exact ⟨x, hx, (hgf ((rainbowComplex col).face_subset_space (hσ i) hx)).symm.trans he⟩

/-- Theorem 9.2 of arXiv:1401.0690 for maps continuous on the join of the color classes. -/
theorem mixed_rainbow_subcomplex (hr : Nat.Prime r) (col : Fin (N + 1) → Fin (ℓ + k))
    (hsmall : ∀ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card ≤ r - 1)
    (hlarge : ∀ t : Fin k, 2 * r - 1 ≤ (univ.filter fun v => col v = Fin.natAdd ℓ t).card)
    (hmass : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) - k <
      (∑ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card : ℕ)) :
    TverbergCx r d (rainbowComplex col) :=
  rainbow_subcomplex_of_simplex col (theorem_9_2 hr col hsmall hlarge hmass)

/-- Type B for the join of the color classes. Here `k` counts the colors directly; some
references write the number of colors as `k + 1`. -/
theorem typeB_rainbow_subcomplex (hpp : IsPrimePow r) (col : Fin (N + 1) → Fin k)
    (hlarge : ∀ t, 2 * r - 1 ≤ (univ.filter fun v => col v = t).card)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k) :
    TverbergCx r d (rainbowComplex col) :=
  rainbow_subcomplex_of_simplex col (typeB_rainbow_simplex hpp col hlarge hbound)

/-- Each coincident face in the type B theorem on the join extends to a
transversal of the colors, preserving disjointness and the common image. -/
theorem typeB_subcomplex_transversals (hpp : IsPrimePow r) (col : Fin (N + 1) → Fin k)
    (hlarge : ∀ t, 2 * r - 1 ≤ (univ.filter fun v => col v = t).card)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) < k)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (rainbowComplex col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i t, ((σ i).filter fun v => col v = t).card = 1 := by
  obtain ⟨σ, hσ, hd, y, hy⟩ := typeB_rainbow_subcomplex hpp col hlarge hbound f hf
  have hcard (t : Fin k) : r ≤ (univ.filter fun v => col v = t).card :=
    le_trans (by have := hpp.two_le; omega) (hlarge t)
  obtain ⟨τ, hsub, hdisj, hτ⟩ :=
    exists_rainbow_completion col hcard σ (fun i => (hσ i).2) hd
  refine ⟨τ, ⟨fun i => (hσ i).1.mono (hsub i), hdisj, y, fun i => ?_⟩, hτ⟩
  obtain ⟨x, hx, he⟩ := hy i
  exact ⟨x, ⟨hx.1, Subset.trans hx.2 (hsub i)⟩, he⟩

end TverbergConstraints
