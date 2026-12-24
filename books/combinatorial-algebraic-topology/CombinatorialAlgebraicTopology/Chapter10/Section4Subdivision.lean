module

public import TopComb.AcyclicCat.Subdivision

/-!
# Chapter 10, Section 4: The nerve of the category of intervals

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.4.3, pp. 167–168.

This file contains Theorem 10.19 for all acyclic categories. The regular trisp `Δ(C)` of an acyclic
category `C` is the nerve of `C`, and `|nerve C|` is its realization. The category of intervals of
`C` is `IntervalCat C` (Definition 10.16). A homeomorphism `e : |X| ≃ₜ |Y|` makes `X` a
**subdivision** of `Y`, in symbols `X ⇝ Y`, if every closed simplex of `X` is mapped into a closed
simplex of `Y` by a linear map (`TopComb.IsSubdivision e`). The case of posets, in terms of order
complexes, is in `Section4Topology.lean`.
-/

@[expose] public section

open CategoryTheory TopComb TopComb.AcyclicCat Convexity
open scoped Simplicial

universe v u

namespace CombinatorialAlgebraicTopology

variable (C : Type u) [Category.{v} C] [IsAcyclicCat C]

/-- **Theorem 10.19** with display (10.12) (pp. 167–168). For every acyclic category `C` the regular
trisp `Δ(I(C))` is a subdivision of the regular trisp `Δ(C)`: there is a homeomorphism of the
realizations that maps every closed simplex of `Δ(I(C))` linearly into a closed simplex of `Δ(C)`.
It is the map `g` of the book. A chain `F` of intervals `γᵢ : aᵢ ⟶ bᵢ`, `i = 0, …, k`, gives the
chain `aₖ ⟶ ⋯ ⟶ a₀ ⟶ b₀ ⟶ ⋯ ⟶ bₖ` of `C` (`unfoldIntervals F`), and the vertex `γᵢ` goes to the
midpoint of `aᵢ` and `bᵢ`. Every closed simplex of `Δ(C)` is the union of the images of finitely
many closed simplices of `Δ(I(C))`. -/
theorem theorem_10_19 :
    ∃ e : |nerve (IntervalCat C)| ≃ₜ |nerve C|, IsSubdivision e ∧
      (∀ (k : ℕ) (F : Fin (k + 1) ⥤ IntervalCat C) (t : StdSimplex ℝ (Fin (k + 1))),
        e (SSet.toTopObjMk (X := nerve (IntervalCat C)) (n := k) F t) =
          nervePoint (unfoldIntervals F) (StdSimplex.affineMapMk
            (fun i => edgeMidpoint (Sum.inlₗ (OrderDual.toDual i)) (Sum.inrₗ i)) t)) ∧
      ∀ (m : ℕ) (y : Fin (m + 1) ⥤ C),
        ∃ S : Set (Σ n, (nerve (IntervalCat C)).nonDegenerate n), S.Finite ∧
          Set.range (SSet.toTopObjMk (X := nerve C) (n := m) y) =
            ⋃ s ∈ S, e '' Set.range (SSet.toTopObjMk s.2.1) :=
  ⟨intervalNerveHomeomorph C, isSubdivision_intervalNerveHomeomorph,
    fun _ => intervalNerveHomeomorph_mk,
    fun _ y => isSubdivision_intervalNerveHomeomorph.exists_finite_iUnion_eq y⟩

end CombinatorialAlgebraicTopology
