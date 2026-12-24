module

public import CombinatorialAlgebraicTopology.Chapter19.Section3
public import TopComb.Hom.HomologyTestBound

/-!
# Chapter 19, Section 3: the bound given by a homology test

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.3, pp. 341–346.

The examples of Section 19.3.4 and Proposition 19.19 speak of the bound that the homology test with
a test graph `T` gives for a graph `G`. This is the number `d + 1 + χ(T)` of Theorem 19.18 for the
best, that is the largest, value of `d ≥ -1`. In the library it is `HomComplex.homologyTestBound`,
with values in `ℕ∞`. It is `0` if `Hom(T, G)` is empty, and `⊤` if all reduced homology groups of
`Hom(T, G)` vanish; the second case does not occur for Stiefel–Whitney test graphs `T`.
-/

@[expose] public section

open TopComb TopComb.HomComplex CategoryTheory.Limits

namespace CombinatorialAlgebraicTopology

variable {V W : Type} [Fintype W] {T : SimpleGraph V} {G : SimpleGraph W}

/-- **The bound of a homology test** (Section 19.3.4, p. 341). If `d ≥ -1` is the largest number
such that `H̃_i(Hom(T, G); ℤ₂) = 0` for all `i ≤ d`, and `Hom(T, G)` is nonempty, then the bound of
the homology test with `T` for `G` is `d + 1 + χ(T)`. -/
theorem homologyTestBound_eq_of_largest (hne : Nonempty (HomSp T.Adj G.Adj)) {d : ℤ} (hd : -1 ≤ d)
    (h : ∀ i : ℕ, (i : ℤ) ≤ d → IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R i).obj
      (TopCat.of (HomSp T.Adj G.Adj))))
    (hmax : ∀ d' : ℤ, (∀ i : ℕ, (i : ℤ) ≤ d' →
      IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R i).obj
        (TopCat.of (HomSp T.Adj G.Adj)))) → d' ≤ d) :
    homologyTestBound T G = ((d + 1).toNat : ℕ∞) + T.chromaticNumber := by
  refine homologyTestBound_eq ⟨hne, fun i hi => h i (by omega)⟩ fun hz => ?_
  have := hmax (d + 1) fun i hi => ?_
  · omega
  · rcases hi.lt_or_eq with hi | hi
    · exact h i (by omega)
    · obtain rfl : i = (d + 1).toNat := by omega
      exact hz

/-- **The bound of a homology test, the lower bound** (Theorem 19.18 and Section 19.3.4,
pp. 340–341). For a Stiefel–Whitney test graph `T` the bound given by the homology test with `T` is
at most `χ(G)`. -/
theorem homologyTestBound_le_chromaticNumber {γ : RelInvolution T.Adj} [γ.FlipsEdge]
    (hT : IsStiefelWhitneyTestGraph γ) (G : SimpleGraph W) :
    homologyTestBound T G ≤ G.chromaticNumber := hT.homologyTestBound_le G

/-- **The best value of `d` exists** (Section 19.3.4, p. 341). For a Stiefel–Whitney test graph `T`
and a finite graph `G` such that `Hom(T, G)` is nonempty there is a largest `d ≥ -1` with
`H̃_i(Hom(T, G); ℤ₂) = 0` for all `i ≤ d`. -/
theorem exists_largest_degree {γ : RelInvolution T.Adj} [γ.FlipsEdge]
    (hT : IsStiefelWhitneyTestGraph γ) (G : SimpleGraph W) (hne : Nonempty (HomSp T.Adj G.Adj)) :
    ∃ d : ℤ, -1 ≤ d ∧
      (∀ i : ℕ, (i : ℤ) ≤ d → IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R i).obj
        (TopCat.of (HomSp T.Adj G.Adj)))) ∧
      ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R (d + 1).toNat).obj
        (TopCat.of (HomSp T.Adj G.Adj))) ∧
      homologyTestBound T G = ((d + 1).toNat : ℕ∞) + T.chromaticNumber := by
  obtain ⟨n, h, h', hb⟩ := hT.exists_homologyTestBound_eq G hne
  refine ⟨(n : ℤ) - 1, by omega, fun i hi => h.2 i (by omega), ?_, ?_⟩ <;>
    rw [show ((n : ℤ) - 1 + 1).toNat = n by omega]
  exacts [h', hb]

end CombinatorialAlgebraicTopology
