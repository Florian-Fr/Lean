module

public import TopComb.TopologicalPach.FaceCount
public import TopComb.TopologicalPach.Logarithm
import TopComb.Expansion.PureOverlap

/-! # The logarithmic lower bound for the topological Pach number, arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset Expansion Real

/-- A point in the images of a positive proportion of all transversals.
The constant is uniform in the cardinality of the parts. -/
theorem transversal_overlap {d : ℕ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n]
      (f : (complex d n).Realization → Fin d → ℝ), Continuous f →
      ∃ p, δ * (n:ℝ)^(d+1) ≤ #(hit f p) := by
  obtain ⟨c, hc, he⟩ := uniform_expansion d
  obtain ⟨δ, hδ, h⟩ := overlap_of_isExpanding.{0} hd hc
  refine ⟨δ, hδ, ?_⟩
  intro n _ f hf
  have hexp := he n (facets_nonempty d n)
  obtain ⟨p, hp⟩ := h (Vert d n) (complex d n) pure (by rw [aug_eq]; exact hexp) f hf
  refine ⟨p, ?_⟩
  rwa [card_facets, card_hit, Nat.cast_pow] at hp

/-- **Theorem 1.3** of arXiv:1610.05053. -/
theorem lower {d : ℕ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (log n) ^ (d:ℝ)⁻¹ ≤ number d n := by
  obtain ⟨δ, hδ, h⟩ := transversal_overlap hd
  obtain ⟨c, hc, hl⟩ := logarithmic_bound hd hδ
  refine ⟨c, hc, fun n hn => ?_⟩
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_contra! hlt
  have hg : Guaranteed d n (number d n + 1) := by
    intro f hf
    obtain ⟨p,hp⟩ := h n f hf
    exact ⟨p, Classical.byContradiction fun hneg =>
      hlt.not_ge (hl n _ _ (guaranteed_one d).le_number hp hneg)⟩
  exact (Nat.not_succ_le_self _) hg.le_number

end TopComb.TopologicalPach
