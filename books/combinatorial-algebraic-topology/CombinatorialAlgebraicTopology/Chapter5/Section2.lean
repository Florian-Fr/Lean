module

public import TopComb.Homology.SuspensionCone
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Chapter 5, Section 2: two applications of the long exact sequence of a pair

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 5.2, pp. 84–85.

Homology is singular homology with coefficients in an object `R` of an abelian category with
coproducts, for example an abelian group. A CW complex is a Hausdorff space `X` with a structure
`CWComplex (Set.univ : Set X)` of Mathlib, and `A` is a subcomplex. The space `Q`, that is `X` with
a cone added over `A`, is `TopComb.coneOnSubspace A`. The cone over the empty subcomplex is a point,
so that `Q` is then the disjoint union of `X` and a point.
-/

@[expose] public section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TopComb TauCeti AlgebraicTopology

universe w v u

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : Type w} [TopologicalSpace X]

/-- **Proposition 5.15** (p. 85). Let `A` be a subcomplex of a CW complex `X` and let `Q` be the
space obtained from `X` by adding a cone over `A`. Then `H̃ₙ(Q) ≅ Hₙ(X, A)` for all `n`. The
isomorphism is compatible with the inclusion of `X` in `Q`: on classes from `X` it is the canonical
map `H̃ₙ(X) ⟶ Hₙ(X, A)`. -/
theorem proposition_5_15 [T2Space X] [CWComplex (univ : Set X)] (A : Subcomplex (univ : Set X))
    (n : ℕ) :
    ∃ e : (reducedSingularHomologyFunctor R n).obj (TopCat.of (coneOnSubspace (A : Set X))) ≅
        (TopPair.ofSubset (X := TopCat.of X) (A : Set X)).singularHomology R n,
      (reducedSingularHomologyFunctor R n).map
          (TopCat.ofHom (MappingCone.mkBase (ContinuousMap.subtypeVal (A : Set X)))) ≫ e.hom =
        reducedToRelative R (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) n :=
  ⟨reducedHomologyConeIso _ R A.closed n, reducedHomologyConeIso_mkBase _ R A.closed n⟩

/-- **Theorem 5.16** (p. 85): for every space `X` and all `n` there is an isomorphism
`H̃ₙ₊₁(susp X) ≅ H̃ₙ(X)`. The indices in the display (5.9) are interchanged in print (a misprint); the
proof in the book gives the present form. The suspension is the union of two cones over `X`; for the
empty space it consists of two points. -/
theorem theorem_5_16 (X : Type w) [TopologicalSpace X] (n : ℕ) :
    Nonempty ((reducedSingularHomologyFunctor R (n + 1)).obj (TopCat.of (UnreducedSuspension X)) ≅
      (reducedSingularHomologyFunctor R n).obj (TopCat.of X)) :=
  nonempty_reducedHomologySuspensionIso R X n

end CombinatorialAlgebraicTopology
