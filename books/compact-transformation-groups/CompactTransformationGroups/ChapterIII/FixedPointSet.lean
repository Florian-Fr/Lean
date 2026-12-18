module

public import TopComb.Cech.FixedCohomology

/-!
# Chapter III, Section 6: the Čech cohomology of the fixed point set

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.6.6 (p. 140). `G` is a
finite group acting on `X` by homeomorphisms (`ContinuousConstSMul G X`); a paracompact space is
a paracompact Hausdorff space (`ParacompactSpace X`, `T2Space X`). Coefficients are a module
`M : ModuleCat.{max u v} R` over a commutative ring `R`, for `X : Type u`.

`H^*(K(𝒰)^G, K(𝒰|A)^G; M)` is `TopComb.Smith.relCohomology (TopComb.Smith.fixedComplex G 𝒰.nerve)
(TopComb.Smith.preFixedComplex G (𝒰.subnerve .rel A))`, the fixed complex of the nerve on the
fixed vertices relative to the fixed part of `K(𝒰|A)`, as in the sequence (3.9); the direct
system over the `G`-coverings `𝒰` of `X`, with the maps of equivariant refinement projections,
is `TopComb.Cech.fixedCohomologyDiagram G X .rel A M n`, and `lim→` is its colimit in
`ModuleCat`. `X^G` is the subspace `fixedPoints G X`, `A^G = A ∩ X^G` is the subset
`Subtype.val ⁻¹' A` of it, and `Ȟ*(X^G, A^G; M)` is the Čech cohomology of this pair of the
subspace, built on its open coverings (`TopComb.Cech.cohomology PUnit.{1} ↥(fixedPoints G X)`).

"Canonical" is stated as: on the cohomology of the fixed complexes of the nerve of each
`G`-covering `𝒰`, the isomorphism is the map `s^*` induced by any projection `s` from an open
covering `𝒲` of `X^G` to `𝒰` along the inclusion `X^G → X` (for instance from the trace
`𝒰 ∩ X^G`; such a projection takes values in the fixed vertices), followed by the map from the
cohomology of the nerve of `𝒲` to `Ȟ*(X^G, A^G; M)`.

* Theorem III.6.6, the statement in cohomology: `theorem_III_6_6`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

/-- **Theorem III.6.6** (p. 140), the statement in cohomology. If `X` is a paracompact `G`-space
and if `A ⊂ X` is a closed invariant subspace, then there are canonical isomorphisms
`Ȟ*(X^G, A^G) ≅ lim→ H*(K(𝒰)^G, K(𝒰|A)^G)`, where `𝒰` ranges over the `G`-coverings of `X`.
Canonical: on the cohomology of the fixed complexes of the nerve of `𝒰`, the isomorphism is the
map `s^*` of a projection `s` along the inclusion `X^G → X` from any open covering `𝒲` of `X^G`
to `𝒰`, followed by the map to `Ȟ*(X^G, A^G)`. -/
theorem theorem_III_6_6 {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) (_hA_inv : ∀ g : G, g • A ⊆ A) {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    ∃ e : colimit (fixedCohomologyDiagram G X .rel A M n) ≅
        cohomology PUnit.{1} ↥(fixedPoints G X) (Subtype.val ⁻¹' A) M n,
      ∀ (𝒰 : GCovering G X) (𝒲 : Covering ↥(fixedPoints G X)) (s : 𝒲.Vertex → 𝒰.Vertex)
        (hs : GCovering.IsProjectionAlong Subtype.val 𝒲 𝒰 s),
        colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰 ≫ e.hom =
          hs.fixedPointsCohomologyMap A M n ≫ toCohomology .rel (Subtype.val ⁻¹' A) M n 𝒲 :=
  ⟨fixedPointsCohomologyIso A M n hA, fun 𝒰 _ _ hs => ι_fixedPointsCohomologyIso_hom hA 𝒰 hs⟩

end CompactTransformationGroups
