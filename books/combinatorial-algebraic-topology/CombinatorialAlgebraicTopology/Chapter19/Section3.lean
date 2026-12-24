module

public import TopComb.Index.HomTestGraphs

/-!
# Chapter 19, Section 3: homology tests for graph colourings

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.3, pp. 338–341.

A `ℤ₂`-space is a Hausdorff space with a free continuous involution; no cell structure is assumed.
Reduced cohomology is `Z2.ReducedCohomology`, the quotient of `Hⁿ(X; ℤ₂)` by the classes that come
from a point, and reduced homology is the kernel of the map to the homology of a point.
-/

@[expose] public section

open TopComb TopComb.HomComplex CategoryTheory.Limits

namespace CombinatorialAlgebraicTopology

section Space

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X]

omit [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] in
/-- A nonempty `ℤ₂`-space of finite height has a natural number as its height. -/
private theorem exists_ht_eq [Nonempty X] (h : Z2.ht X ≠ ⊤) : ∃ d : ℕ, Z2.ht X = d := by
  have hb : Z2.ht X ≠ ⊥ := fun hc => (Z2.ht_eq_bot_iff.mp hc).false (Classical.arbitrary X)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp (show a ≠ ⊤ by rintro rfl; exact h ha.symm)
  exact ⟨d, ha.symm⟩

/-- **Theorem 19.16** (p. 338). A nonempty `ℤ₂`-space `X` of finite height `d = h(X)` has
`H̃^d(X; ℤ₂) ≠ 0`. -/
theorem theorem_19_16 [Nonempty X] (h : Z2.ht X ≠ ⊤) :
    ∃ d : ℕ, Z2.ht X = d ∧ Nontrivial (Z2.ReducedCohomology X d) :=
  let ⟨d, hd⟩ := exists_ht_eq h
  ⟨d, hd, Z2.nontrivial_reducedCohomology_of_ht_eq hd⟩

/-- **Corollary 19.17** (p. 340). A nonempty `ℤ₂`-space `X` of finite height `d = h(X)` has
`H̃_d(X; ℤ₂) ≠ 0`. -/
theorem corollary_19_17 [Nonempty X] (h : Z2.ht X ≠ ⊤) :
    ∃ d : ℕ, Z2.ht X = d ∧
      ¬ IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R d).obj (TopCat.of X)) :=
  let ⟨d, hd⟩ := exists_ht_eq h
  ⟨d, hd, Z2.not_isZero_reducedHomology_of_ht_eq hd⟩

end Space

/-- **Theorem 19.18** (pp. 340–341). Let `T` be a Stiefel–Whitney test graph and `d ≥ -1`. If
`Hom(T, G)` is nonempty and `H̃_i(Hom(T, G); ℤ₂) = 0` for all `i ≤ d`, then
`χ(G) ≥ d + 1 + χ(T)`. -/
theorem theorem_19_18 {V W : Type} [Fintype W] {T : SimpleGraph V} {γ : RelInvolution T.Adj}
    [γ.FlipsEdge] (hT : IsStiefelWhitneyTestGraph γ) {G : SimpleGraph W}
    (hne : Nonempty (HomSp T.Adj G.Adj)) {d : ℤ} (hd : -1 ≤ d)
    (h : ∀ i : ℕ, (i : ℤ) ≤ d → IsZero ((TauCeti.reducedSingularHomologyFunctor Height.R i).obj
      (TopCat.of (HomSp T.Adj G.Adj)))) :
    (((d + 1).toNat : ℕ) : ℕ∞) + T.chromaticNumber ≤ G.chromaticNumber :=
  hT.add_le_chromaticNumber_of_isZero hne fun i hi => h i (by omega)

end CombinatorialAlgebraicTopology
