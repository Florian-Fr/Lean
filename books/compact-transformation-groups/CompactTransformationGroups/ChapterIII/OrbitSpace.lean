module

public import TopComb.Cech.OrbitCohomology

/-!
# Chapter III, Section 6: Theorem III.6.7

Bredon, *Introduction to Compact Transformation Groups*, p. 140. The orbit space `X*` is
`MulAction.orbitRel.Quotient G X` with the orbit map `π`, and `A* ∪ X^G` is `π(A ∪ X^G)`. The
Čech cohomology `Ȟⁿ(X*, B; M)` is `TopComb.Cech.cohomology PUnit.{1} X* B M n`, the colimit over
the open coverings of `X*`, for coefficients in a module `M` over a commutative ring. The
orbit complex `K(𝒰)/G` is the quotient complex `AbstractSimplicialComplex.quotient` (faces: the
images of faces), the image `L/G` of a subcomplex is `TopComb.Smith.preQuotient G L`, and
`K(𝒰|A) ∪ K(𝒰)^G` is `TopComb.Smith.fixedSupSubcomplex G K(𝒰) K(𝒰|A)`, the subcomplex of (3.10).
The limit over the `G`-coverings of `X` is the colimit of the diagram
`TopComb.Cech.orbitFixedCohomologyDiagram G X A M n`, whose maps are induced by equivariant
refinement projections.

The isomorphism is `TopComb.Cech.orbitFixedCohomologyIso`. The statement records how it is
built from the nerves: on the image of `Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)` it is the
inclusion of pairs into `(K(𝒰)/G, K(𝒰|A ∪ X^G)/G)`, the inverse of the isomorphism of
Proposition III.6.2 with `K(𝒰*)` (`𝒰*` the covering `{π(U)}` of `X*`) and the map of `𝒰*` to
the colimit. Naturality is stated for the isomorphism `TopComb.Cech.orbitFixedCohomologyIso`:
an equivariant map `f : (X, A) → (Y, B)` induces a map of the limits
(`TopComb.Cech.orbitFixedCohomologyMap`, by the projections `f⁻¹𝒰 → 𝒰` along `f`), carried to
the map of `f* : X* → Y*` on Čech cohomology. The cohomology half of the theorem is formalized;
the homology half (inverse limits) is not, Čech homology not being defined in the library.

* Theorem III.6.7 (cohomology): `theorem_III_6_7`, with naturality `theorem_III_6_7_natural`.
* The remark on p. 141 for Theorem III.6.7 (cofinal systems, e.g. regular `G`-coverings):
  `remark_III_6_7_cofinal`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {R : Type v} [CommRing R]

/-- **Theorem III.6.7** (p. 140), cohomology. Let `X` be a paracompact `G`-space and `A ⊆ X` a
closed invariant subspace. Then there are natural isomorphisms
`Ȟ*(X*, A* ∪ X^G) ≈ lim→ H*(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G)`, where `𝒰` ranges over the
`G`-coverings of `X`. -/
theorem theorem_III_6_7 {A : Set X} (_hA : IsClosed A) (_hAinv : ∀ g : G, g • A = A)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    ∃ e : colimit (orbitFixedCohomologyDiagram G X A M n) ≅
        cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
          (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n,
      ∀ 𝒰 : GCovering G X,
        colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫ e.hom =
          (orbitFixedInclusion G X A M n).app 𝒰 ≫
            (𝒰.orbitNerveCohomologyIso (A ∪ MulAction.fixedPoints G X) M n).inv ≫
              toCohomology .rel _ M n 𝒰.orbitCovering :=
  ⟨orbitFixedCohomologyIso A M n, ι_orbitFixedCohomologyIso_hom A M n⟩

/-- **Theorem III.6.7** (p. 140), cohomology: the isomorphisms are natural. For an equivariant
map `f : X → Y` of paracompact `G`-spaces with `f(A) ⊆ B`, `A ⊆ X` and `B ⊆ Y` closed invariant
subspaces, the isomorphisms of `theorem_III_6_7` (`TopComb.Cech.orbitFixedCohomologyIso`) carry
the map induced by `f` on the limits to the map `f*^* : Ȟ*(Y*, B* ∪ Y^G) → Ȟ*(X*, A* ∪ X^G)` of
the induced map `f* : X* → Y*`. -/
theorem theorem_III_6_7_natural {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] [ParacompactSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) {A : Set X} {B : Set Y} (_hA : IsClosed A)
    (_hAinv : ∀ g : G, g • A = A) (_hB : IsClosed B) (_hBinv : ∀ g : G, g • B = B)
    (hAB : A ⊆ f ⁻¹' B) (M : ModuleCat.{max u v} R) (n : ℕ) :
    orbitFixedCohomologyMap M n hf hfe hAB ≫ (orbitFixedCohomologyIso A M n).hom =
      (orbitFixedCohomologyIso B M n).hom ≫
        cohomologyMap .rel M n (GCovering.continuous_orbitMap hf hfe) (fun _ _ => rfl)
          (GCovering.image_union_fixedPoints_subset hfe hAB) :=
  orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom M n hf hfe hAB

/-- **Remark on p. 141, for Theorem III.6.7.** The limit in 6.7 may be taken over any cofinal
system `S` of `G`-coverings, for instance over the regular `G`-coverings (Theorem III.6.1). -/
theorem remark_III_6_7_cofinal {A : Set X} (_hA : IsClosed A) (_hAinv : ∀ g : G, g • A = A)
    (M : ModuleCat.{max u v} R) (n : ℕ) {S : Set (GCovering G X)} (hS : IsCofinal S) :
    ∃ e : colimit ((Subtype.mono_coe (· ∈ S)).functor ⋙ orbitFixedCohomologyDiagram G X A M n) ≅
        cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
          (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n,
      ∀ 𝒰 : S,
        colimit.ι ((Subtype.mono_coe (· ∈ S)).functor ⋙ orbitFixedCohomologyDiagram G X A M n)
            𝒰 ≫ e.hom =
          (orbitFixedInclusion G X A M n).app 𝒰.1 ≫
            (𝒰.1.orbitNerveCohomologyIso (A ∪ MulAction.fixedPoints G X) M n).inv ≫
              toCohomology .rel _ M n 𝒰.1.orbitCovering :=
  ⟨orbitFixedCohomologyIsoOfIsCofinal A M n hS, ι_orbitFixedCohomologyIsoOfIsCofinal_hom A M n hS⟩

end CompactTransformationGroups
