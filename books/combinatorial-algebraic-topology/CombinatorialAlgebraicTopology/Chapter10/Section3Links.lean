module

public import TopComb.Trisp.NerveLink

/-!
# Chapter 10, Section 3: The link and the star of an object as trisps

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 10.3, p. 158: displays (10.2) and (10.3).
The equations for joins alone are in `Section3CWComplexes.lean`, and the corresponding statements
for the posets of simplices are in `Section3.lean`.

The trisp `Δ(C)` of an acyclic category `C` is the nerve of `C`. Its gluing data is `nerveGluing C`:
the `n`-simplices are the functors `Fin (n + 1) ⥤ C` with different objects. An object `x` of `C`,
as a vertex, is `nerveVertex x`. The link and the star of a simplex of a trisp are defined as in
Section 2.3 of the book (p. 31): the star is the cone over the link.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet TopComb TopComb.AcyclicCat TopComb.GluingData
open scoped CategoryTheory.Join

universe v u

namespace CombinatorialAlgebraicTopology

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C]

/-- **Display (10.2)** (p. 158), first equation. The link of an object `x` in `Δ(C)` is the trisp
`Δ(C_{< x} ⋆ C_{> x})`. The isomorphism sends a simplex of the link, that is, a simplex `τ` of
`Δ(C)` with the vertex `x`, to a simplex whose image under the functor `C_{< x} ⋆ C_{> x} ⥤ C` is
the face of `τ` opposite to `x`. -/
theorem display_10_2_link (x : C) :
    ∃ e : link (nerveVertex x) ≅ nerveGluing (Below x ⋆ Above x),
      ∀ (n : ℕ) (c : (link (nerveVertex x)).Simplex n),
        simplexFunctorOf (e.hom.app (op ⦋n⦌ₛ) c) ⋙ linkFunctor x =
          simplexFunctorOf ((GluingData.linkMap (nerveVertex x)).app (op ⦋n⦌ₛ) c) :=
  ⟨nerveLinkIso x, fun n c => congrArg (fun φ : link (nerveVertex x) ⟶ nerveGluing C =>
    simplexFunctorOf (φ.app (op ⦋n⦌ₛ) c)) (nerveLinkIso_hom_comp x)⟩

/-- **Display (10.2)** (p. 158) for simplicial sets: the link of `x` is the nerve of
`C_{< x} ⋆ C_{> x}` and the join of the nerves of `C_{< x}` and `C_{> x}`. -/
theorem display_10_2_link_join (x : C) :
    Nonempty ((link (nerveVertex x)).toSSet ≅ nerve (Below x ⋆ Above x)) ∧
    Nonempty ((link (nerveVertex x)).toSSet ≅ join (nerve (Below x)) (nerve (Above x))) :=
  ⟨⟨linkSSetIso x⟩, ⟨linkJoinIso x⟩⟩

/-- **Display (10.3)** (p. 158), first and second equation. The star of an object `x` in `Δ(C)` is
the cone over the link of `x`, and it is the trisp `Δ(C_{< x} ⋆ 1 ⋆ C_{> x})`. The isomorphism sends
the apex to the object `pt` of `1`, and on the link it is the isomorphism of display (10.2). The
star is contractible. -/
theorem display_10_3_star (x : C) :
    GluingData.star (nerveVertex x) =
      (link (nerveVertex x)).cone (afterVertices (nerveVertex x)) ∧
    (∃ (e : link (nerveVertex x) ≅ nerveGluing (Below x ⋆ Above x))
      (e' : GluingData.star (nerveVertex x) ≅
        nerveGluing (Below x ⋆ (Discrete PUnit.{v + 1} ⋆ Above x))),
      e'.hom.app (op ⦋0⦌ₛ) (starApex (nerveVertex x)) = nerveVertex (StarCat.pt x) ∧
      ∀ (n : ℕ) (c : (link (nerveVertex x)).Simplex n),
        simplexFunctorOf (e'.hom.app (op ⦋n⦌ₛ) ((starBase (nerveVertex x)).app (op ⦋n⦌ₛ) c)) =
          simplexFunctorOf (e.hom.app (op ⦋n⦌ₛ) c) ⋙ linkInclusion x) ∧
    ContractibleSpace (GluingData.star (nerveVertex x)).Space :=
  ⟨rfl, ⟨nerveLinkIso x, nerveStarIso x, nerveStarIso_hom_starApex x, fun n c =>
    congrArg (fun φ : link (nerveVertex x) ⟶ nerveGluing (StarCat x) =>
      simplexFunctorOf (φ.app (op ⦋n⦌ₛ) c)) (starBase_nerveStarIso_hom x)⟩,
    contractibleSpace_star _⟩

/-- **Display (10.3)** (p. 158) for simplicial sets: the star of `x` is the nerve of
`C_{< x} ⋆ 1 ⋆ C_{> x}` and the join of the nerve of `C_{< x}`, a point and the nerve of
`C_{> x}`. -/
theorem display_10_3_star_join {C : Type u} [SmallCategory C] [IsAcyclicCat C] (x : C) :
    Nonempty ((GluingData.star (nerveVertex x)).toSSet ≅
      nerve (Below x ⋆ (Discrete PUnit.{u + 1} ⋆ Above x))) ∧
    Nonempty ((GluingData.star (nerveVertex x)).toSSet ≅
      join (nerve (Below x)) (join Δ[0] (nerve (Above x)))) :=
  ⟨⟨starSSetIso x⟩, ⟨starJoinIso x⟩⟩

end CombinatorialAlgebraicTopology
