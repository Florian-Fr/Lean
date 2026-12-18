module

public import TopComb.Smith.FixedQuotient

@[expose] public section

/-!
# Independence of the vertex order

The chains of a pair `(K, L)` (`Smith.relChainComplex`) are TauCeti's ordered simplicial chains,
oriented by a linear order on the vertices. Bredon, *Introduction to Compact Transformation
Groups*, Chapter III (p. 118), uses the oriented chain complex of `K` (after Spanier), which needs
no order. Here: two linear orders on the vertices give isomorphic chain complexes of the pair
(`Smith.relChainComplexOrderIso`), hence isomorphic homology groups `H_n(K, L; R)`
(`Smith.relHomologyOrderIso`), for every coefficient ring `R`. The isomorphism is the chain map
of the identity of the vertices, which changes the sign of a cell by the sign of the permutation
relating the two orders on its vertices.
-/

noncomputable section

open CategoryTheory

namespace TopComb.Smith

universe u v

variable {ι : Type u}

/-- **The chain complex of a pair does not depend on the vertex order**: for two linear orders
`o₁, o₂` on the vertices, the chain complexes `C(K, L; R)` oriented by `o₁` and by `o₂` are
isomorphic, by the chain map of the identity of the vertices. -/
def relChainComplexOrderIso (R : Type v) [Ring R] (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (o₁ o₂ : LinearOrder ι) :
    @relChainComplex ι K L o₁ R _ ≅ @relChainComplex ι K L o₂ R _ :=
  @relChainComplexIsoOfEquiv ι ι o₁ o₂ R _ K L K L (Equiv.refl ι)
    (fun s => by rw [Equiv.refl_toEmbedding, Finset.map_refl])
    (fun s => by rw [Equiv.refl_toEmbedding, Finset.map_refl])

/-- **The homology of a pair does not depend on the vertex order**: for two linear orders
`o₁, o₂` on the vertices, `H_n(K, L; R)` computed with the chains oriented by `o₁` is isomorphic
to `H_n(K, L; R)` computed with the chains oriented by `o₂`. -/
def relHomologyOrderIso (R : Type v) [Ring R] (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (o₁ o₂ : LinearOrder ι) (n : ℕ) :
    (@relChainComplex ι K L o₁ R _).homology n ≅ (@relChainComplex ι K L o₂ R _).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (relChainComplexOrderIso R K L o₁ o₂)

/-- The isomorphism of `Smith.relHomologyOrderIso` is the map induced by the chain map of the
identity of the vertices. -/
theorem relHomologyOrderIso_hom (R : Type v) [Ring R] (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (o₁ o₂ : LinearOrder ι) (n : ℕ) :
    (relHomologyOrderIso R K L o₁ o₂ n).hom =
      HomologicalComplex.homologyMap (relChainComplexOrderIso R K L o₁ o₂).hom n :=
  rfl

/-- **The homology groups for two vertex orders are isomorphic as modules**:
`H_n(K, L; R)` does not depend on the vertex order, up to a linear isomorphism. -/
theorem nonempty_relHomology_linearEquiv_of_order (R : Type v) [Ring R]
    (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (o₁ o₂ : LinearOrder ι) (n : ℕ) :
    Nonempty ((@relChainComplex ι K L o₁ R _).homology n ≃ₗ[R]
      (@relChainComplex ι K L o₂ R _).homology n) :=
  ⟨(relHomologyOrderIso R K L o₁ o₂ n).toLinearEquiv⟩

end TopComb.Smith
