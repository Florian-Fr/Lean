module

public import TopComb.Kneser.Sarkaria

/-!
# Sarkaria's theorem for two disjoint faces

Theorem 1.8 of arXiv:2210.15423 is the two-fold case of the library's generalized
Sarkaria theorem. Its nonfaces may be covered by intersecting families.
-/

@[expose] public section

namespace TransversalEquipartitions

open TopComb

/-- Theorem 1.8 of arXiv:2210.15423 (Sarkaria): a cover of the nonfaces by `n`
intersecting families forces a Radon pair for every continuous map into `ℝᵈ`. -/
theorem theorem_1_8 {d n : ℕ} (K : Cx (d + n + 1))
    (C : Fin n → Set (Finset (Fin (d + n + 2))))
    (hC : ∀ i, (C i).Intersecting) (hcov : K.nonfaces ⊆ ⋃ i, C i)
    (f : (Fin (d + n + 2) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ σ ∈ K.faces, ∃ τ ∈ K.faces,
      Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty := by
  have hf' : ContinuousOn f (Cx.ofMissing K.nonfaces).space := by
    simpa only [Cx.ofMissing_nonfaces] using hf
  obtain ⟨σ, hσ, hd, z, hz⟩ := sarkaria (r := 2) (N := d + n + 1)
    Nat.prime_two.isPrimePow (by simp) K.nonfaces C
    (fun i => noDisjointFamily_two_iff.mpr (hC i)) hcov f hf'
  simp only [Cx.ofMissing_nonfaces] at hσ
  exact ⟨σ 0, hσ 0, σ 1, hσ 1, hd 0 1 (by decide), z, hz 0, hz 1⟩

end TransversalEquipartitions
