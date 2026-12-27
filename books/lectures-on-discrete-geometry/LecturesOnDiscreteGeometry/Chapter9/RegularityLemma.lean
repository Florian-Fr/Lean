module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Chapter 9: The regularity lemma for graphs

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.4, bibliography, p. 226.
-/

public section

open Finset

namespace LecturesOnDiscreteGeometry

/-- **Szemerédi's regularity lemma** (p. 226). For all `ε > 0` and `k₀` there is a number `K` such
that the vertex set of every graph with `n ≥ k₀` vertices has a partition into `k` classes, `k₀ ≤ k
≤ K`, whose sizes are `⌊n / k⌋` or `⌊n / k⌋ + 1`, such that at most `ε k²` ordered pairs `(V, W)` of
different classes are not `ε`-regular. A pair is `ε`-regular if `|ρ(A, B) - ρ(V, W)| < ε` for all `A
⊆ V`, `B ⊆ W` with `|A| ≥ ε |V|`, `|B| ≥ ε |W|`, where `ρ` is the density. An exceptional class is
not needed, as the sizes of the classes may differ by one. -/
theorem page_226_regularity {ε : ℝ} (hε : 0 < ε) (k₀ : ℕ) :
    ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k₀ ≤ n →
      ∃ P : Finpartition (univ : Finset (Fin n)), k₀ ≤ #P.parts ∧ #P.parts ≤ K ∧
        (∀ V ∈ P.parts, #V = n / #P.parts ∨ #V = n / #P.parts + 1) ∧
        ({p | p ∈ P.parts ×ˢ P.parts ∧ p.1 ≠ p.2 ∧ ¬ ∀ A ⊆ p.1, ∀ B ⊆ p.2,
          ε * #p.1 ≤ #A → ε * #p.2 ≤ #B →
            |(G.edgeDensity A B : ℝ) - G.edgeDensity p.1 p.2| < ε}.ncard : ℝ) ≤
          ε * (#P.parts : ℝ) ^ 2 := by
  classical
  refine ⟨SzemerediRegularity.bound ε k₀, fun n G _ hn => ?_⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := szemeredi_regularity G hε (l := k₀) (by simpa using hn)
  refine ⟨P, h2, h3, fun V hV => by simpa using h1.card_parts_eq_average hV, ?_⟩
  have h5 : {p | p ∈ P.parts ×ˢ P.parts ∧ p.1 ≠ p.2 ∧ ¬ ∀ A ⊆ p.1, ∀ B ⊆ p.2,
      ε * #p.1 ≤ #A → ε * #p.2 ≤ #B →
        |(G.edgeDensity A B : ℝ) - G.edgeDensity p.1 p.2| < ε} = ↑(P.nonUniforms G ε) := by
    ext p
    rw [mem_coe, Finpartition.nonUniforms, mem_filter, mem_offDiag]
    simp only [Set.mem_ofPred_eq, mem_product, and_assoc, SimpleGraph.IsUniform, mul_comm ε]
  rw [h5, Set.ncard_coe_finset]
  refine h4.trans ?_
  rw [mul_comm ε, sq]
  refine mul_le_mul_of_nonneg_right ?_ hε.le
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)

end LecturesOnDiscreteGeometry
