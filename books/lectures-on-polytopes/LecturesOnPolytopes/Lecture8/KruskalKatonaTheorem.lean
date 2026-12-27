module

public import TopComb.AlgebraicShifting.CompressedComplexes

/-!
# Lecture 8: the theorem of Kruskal and Katona

G. M. Ziegler, *Lectures on Polytopes*, Section 8.5, p. 263.

A sequence `(f_(-1), f_0, …, f_(d-1))` is given by a function `f : ℕ → ℕ`, so that `f k` is
`f_(k-1)`; only the values `f 0, …, f d` occur. The set `colexSegment k m` consists of the first `m`
sets with `k` elements in the reverse lexicographic order, and `lowerShadowBound k m` is `∂_k(m)`,
see `LecturesOnPolytopes.page_262_shadow`.
-/

public section

open Finset PreAbstractSimplicialComplex TopComb.AlgebraicShifting

namespace LecturesOnPolytopes

/-- **Theorem 8.32** (p. 263), the theorem of Kruskal and Katona. For a sequence
`(f_(-1), …, f_(d-1))` of natural numbers the following conditions are equivalent.

* It is the f-vector of a finite simplicial complex of dimension at most `d - 1`.
* The first `f_(k-1)` sets with `k` elements in the reverse lexicographic order, for `0 ≤ k ≤ d`,
  form a simplicial complex: with every set they contain all its subsets. As there is only one set
  with `0` elements, `f_(-1) = 1` is part of the condition.
* One has `f_(-1) = 1` and `f_(k-1) ≥ ∂_(k+1)(f_k)` for `0 ≤ k ≤ d - 1`. -/
theorem theorem_8_32 (d : ℕ) (f : ℕ → ℕ) : List.TFAE [
    ∃ (ι : Type) (K : PreAbstractSimplicialComplex ι), K.faces.Finite ∧ (∀ σ ∈ K, σ.card ≤ d) ∧
      ∀ k ≤ d, K.augFaceCount k = f k,
    f 0 = 1 ∧ ∀ k ≤ d, ∀ G ∈ colexSegment k (f k), ∀ H ⊆ G, H ∈ colexSegment H.card (f H.card),
    f 0 = 1 ∧ ∀ k < d, lowerShadowBound (k + 1) (f (k + 1)) ≤ f k] := by
  have h1 : (∀ k ≤ d, ∀ G ∈ colexSegment k (f k), ∀ H ⊆ G, H ∈ colexSegment H.card (f H.card)) ↔
      ∀ G ∈ colexSegments d f, ∀ H ⊆ G, H ∈ colexSegments d f := by
    constructor
    · intro h G hG H hH
      obtain ⟨h1, h2⟩ := mem_colexSegments.1 hG
      exact mem_colexSegments.2 ⟨(card_le_card hH).trans h1, h _ h1 G h2 H hH⟩
    · intro h k hk G hG H hH
      obtain rfl := card_eq_of_mem_colexSegment hG
      exact (mem_colexSegments.1 (h G (mem_colexSegments.2 ⟨hk, hG⟩) H hH)).2
  rw [h1]
  exact kruskalKatona_tfae d f

/-- **The necessity in Theorem 8.32** for complexes with vertices in an arbitrary set (p. 263): a
finite simplicial complex satisfies `f_(k-1) ≥ ∂_(k+1)(f_k)` for all `k ≥ 0`. -/
theorem page_263_necessity {ι : Type*} {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (k : ℕ) : lowerShadowBound (k + 1) (K.faceCount k) ≤ K.augFaceCount k := by
  rw [← augFaceCount_succ]
  exact lowerShadowBound_augFaceCount_le hK k

end LecturesOnPolytopes
