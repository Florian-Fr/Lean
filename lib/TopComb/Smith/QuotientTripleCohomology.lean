module

public import TopComb.Smith.SigmaNaturality

@[expose] public section

/-!
# The cohomology sequence of the bottom row of (3.5)

Bredon, *Introduction to Compact Transformation Groups*, Section III.3, (3.5) (p. 124), dualized as
on p. 125, and Section III.7, (7.7) and (7.8) (p. 143). Let `G` act regularly on `K`, `L ⊆ K`
invariant, `K* = K/G`. The bottom row of (3.5),
`0 → C(K^G, L^G) → C(K*, L*) → C(K*, K^G ∪ L*) → 0`, the sequence of the triple
`(K*, K^G ∪ L*, L*)` with `C(K^G ∪ L*, L*)` identified with `C(K^G, L^G)`, is split in each degree
(`Smith.isSplitMono_quotientTripleShortComplex_f`), so `Hom(-, A)` keeps it short exact
(`Smith.quotientTripleCochainShortExact`) for any coefficient module `A`. Hence the exact sequence
`→ Hⁿ(K*, K^G ∪ L*; A) → Hⁿ(K*, L*; A) → Hⁿ(K^G, L^G; A) → Hⁿ⁺¹(K*, K^G ∪ L*; A) →`
(`Smith.exact_quotientTripleCohomology₁`, `₂`, `₃`, with connecting map
`Smith.quotientTripleCohomologyConnecting`). It is natural in equivariant simplicial maps
(`Smith.quotientTripleShortComplexMap`, `Smith.quotientTripleProjCohomology_naturality`,
`Smith.quotientFixedInclusionCohomology_naturality`,
`Smith.quotientTripleCohomologyConnecting_naturality`).
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Split

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι]
  (hLK : L ≤ K.toPreAbstractSimplicialComplex)

/-- **The bottom row of (3.5) is split in each degree**: the inclusion
`C(K^G, L^G) → C(K*, L*)` is the map of chains of an injective map of cells, which has a
retraction. -/
instance isSplitMono_quotientTripleShortComplex_f (R : Type v) [Ring R] (n : ℕ) :
    IsSplitMono ((quotientTripleShortComplex (K := K) (L := L) (G := G) hLK R).f.f n) := by
  have hinj := quotientRelCell_fixedCellMap_injective (G := G) (K := K) (L := L) (n := n) hLK
  refine IsSplitMono.mk' ⟨ModuleCat.ofHom (Finsupp.lcomapDomain _ hinj), ?_⟩
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : RelChain (fixedComplex G K) (preFixedComplex G L) R n) => ?_
  change Finsupp.comapDomain _ (quotientChainMap (G := G) R n (fixedChainMap G R n x))
    hinj.injOn = x
  rw [quotientChainMap_fixedChainMap_apply hLK]
  exact Finsupp.comapDomain_mapDomain _ hinj x

variable {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R)

/-- **The bottom row of (3.5), dualized** (Bredon, p. 125): the sequence
`0 → Hom(C(K*, K^G ∪ L*), A) → Hom(C(K*, L*), A) → Hom(C(K^G, L^G), A) → 0` is a short exact
sequence of cochain complexes. -/
theorem quotientTripleCochainShortExact :
    ((quotientTripleShortComplex (K := K) (L := L) (G := G) hLK R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor R A)).ShortExact :=
  TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor _ _
    (quotientTripleShortComplex_shortExact hLK R)

include hLK in
/-- The connecting map `Hⁿ(K^G, L^G; A) → Hⁿ⁺¹(K*, K^G ∪ L*; A)` of the cohomology sequence of
the triple `(K*, K^G ∪ L*, L*)`, of degree `+1`. -/
def quotientTripleCohomologyConnecting (n : ℕ) :
    relCohomology (fixedComplex G K) (preFixedComplex G L) R A n ⟶
      relCohomology (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) R A (n + 1) :=
  (quotientTripleCochainShortExact hLK A).δ n (n + 1) rfl

include hLK in
/-- **The cohomology sequence of the bottom row of (3.5)**, exactness at `Hⁿ(K*, L*; A)`: the
kernel of the restriction to `Hⁿ(K^G, L^G; A)` is the image of `Hⁿ(K*, K^G ∪ L*; A)`. -/
theorem exact_quotientTripleCohomology₂ (n : ℕ) :
    Function.Exact (cohomologyMap (quotientTripleProj K L G R) A n).hom
      (cohomologyMap (quotientFixedInclusion (K := K) (L := L) (G := G) R) A n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((quotientTripleCochainShortExact hLK A).homology_exact₂ n)

/-- **The cohomology sequence of the bottom row of (3.5)**, exactness at `Hⁿ(K^G, L^G; A)`. -/
theorem exact_quotientTripleCohomology₃ (n : ℕ) :
    Function.Exact (cohomologyMap (quotientFixedInclusion (K := K) (L := L) (G := G) R) A n).hom
      (quotientTripleCohomologyConnecting hLK A n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((quotientTripleCochainShortExact hLK A).homology_exact₃ n (n + 1) rfl)

/-- **The cohomology sequence of the bottom row of (3.5)**, exactness at
`Hⁿ⁺¹(K*, K^G ∪ L*; A)`. -/
theorem exact_quotientTripleCohomology₁ (n : ℕ) :
    Function.Exact (quotientTripleCohomologyConnecting hLK A n).hom
      (cohomologyMap (quotientTripleProj K L G R) A (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((quotientTripleCochainShortExact hLK A).homology_exact₁ n (n + 1) rfl)

end Split

section Naturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  [IsRegularAction K G] [IsRegularAction K' G] [IsInvariant L G] [IsInvariant L' G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  [IsOrbitOrder G ι] [IsOrbitOrder G κ]
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v)
  (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hLK' : L' ≤ K'.toPreAbstractSimplicialComplex)

omit [LinearOrder ι] [IsRegularAction K G] [IsRegularAction K' G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  [IsOrbitOrder G ι] [IsOrbitOrder G κ] in
include hfG in
/-- An equivariant map sends fixed vertices to fixed vertices. -/
theorem map_mem_fixedPoints_of_equivariant :
    ∀ v : ι, v ∈ MulAction.fixedPoints G ι → f v ∈ MulAction.fixedPoints G κ :=
  fun v hv g => by rw [← hfG, hv g]

omit [IsRegularAction K G] [IsRegularAction K' G] [IsInvariant L G] [IsInvariant L' G]
  [IsOrbitOrder G ι] [IsOrbitOrder G κ] in
/-- The orbit maps commute with the maps induced by an equivariant simplicial map. -/
theorem quotientChainComplexMap_naturality (R : Type v) [CommRing R] :
    quotientChainComplexMap (K := K) (L := L) (G := G) R ≫
        relChainComplexMap R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf) =
      relChainComplexMap R f hf ≫ quotientChainComplexMap (K := K') (L := L') (G := G) R := by
  ext n : 1
  apply ModuleCat.hom_ext
  exact quotientChainMap_naturality f hfG R hf

/-- **The morphism of the bottom rows of (3.5)** induced by an equivariant simplicial map
`f : (K, L) → (K', L')`: `C(K^G, L^G) → C(K*, L*) → C(K*, K^G ∪ L*)` maps to the same sequence
for `(K', L')` by `f^G`, `f̄` and `f̄`. -/
def quotientTripleShortComplexMap (R : Type v) [CommRing R] :
    quotientTripleShortComplex (K := K) (L := L) (G := G) hLK R ⟶
      quotientTripleShortComplex (K := K') (L := L') (G := G) hLK' R where
  τ₁ := fixedRelChainComplexMap (G' := G) hf (map_mem_fixedPoints_of_equivariant hfG) R
  τ₂ := relChainComplexMap R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf)
  τ₃ := quotientFixedSupChainMap hf hfG R
  comm₁₂ := by
    change _ ≫ fixedChainComplexMap G R ≫ quotientChainComplexMap R =
      (fixedChainComplexMap G R ≫ quotientChainComplexMap R) ≫ _
    rw [Category.assoc, quotientChainComplexMap_naturality hf hfG,
      ← Category.assoc (fixedChainComplexMap G R),
      fixedChainComplexMap_naturality hf (map_mem_fixedPoints_of_equivariant hfG), Category.assoc]
  comm₂₃ := by
    change _ ≫ quotientTripleProj K' L' G R =
      quotientTripleProj K L G R ≫ quotientFixedSupChainMap hf hfG R
    have h1 : ∀ ⦃s⦄, s ∈ preQuotient G L → s.image
        ((PreAbstractSimplicialComplex.SimplicialMap.id _).comp (quotientSimplicialMap f hfG)) ∈
          preQuotient G (fixedSupSubcomplex G K' L') := fun s hs => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.id_comp]
      exact quotientSimplicialMap_mapsTo_fixedSup hf hfG (preQuotient_mono le_fixedSupSubcomplex hs)
    have h2 : ∀ ⦃s⦄, s ∈ preQuotient G L → s.image
        ((quotientSimplicialMap f hfG).comp (PreAbstractSimplicialComplex.SimplicialMap.id _)) ∈
          preQuotient G (fixedSupSubcomplex G K' L') := fun s hs => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_id]
      exact quotientSimplicialMap_mapsTo_fixedSup hf hfG (preQuotient_mono le_fixedSupSubcomplex hs)
    rw [quotientTripleProj, quotientTripleProj, quotientFixedSupChainMap,
      ← relChainComplexMap_comp R _ _ _ _ h1, ← relChainComplexMap_comp R _ _ _ _ h2]
    exact relChainComplexMap_congr R (by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_id,
        PreAbstractSimplicialComplex.SimplicialMap.id_comp]) _ _

variable {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R)

/-- **`Hⁿ(K*, K^G ∪ L*) → Hⁿ(K*, L*)` is natural** in equivariant simplicial maps. -/
theorem quotientTripleProjCohomology_naturality (n : ℕ) :
    cohomologyMap (quotientTripleProj K' L' G R) A n ≫
        cohomologyMap (quotientTripleShortComplexMap hf hfG hLK hLK' R).τ₂ A n =
      cohomologyMap (quotientTripleShortComplexMap hf hfG hLK hLK' R).τ₃ A n ≫
        cohomologyMap (quotientTripleProj K L G R) A n :=
  (cohomologyMap_comp A _ _ n).symm.trans ((congrArg (cohomologyMap · A n)
    (quotientTripleShortComplexMap hf hfG hLK hLK' R).comm₂₃).trans (cohomologyMap_comp A _ _ n))

/-- **`Hⁿ(K*, L*) → Hⁿ(K^G, L^G)` is natural** in equivariant simplicial maps. -/
theorem quotientFixedInclusionCohomology_naturality (n : ℕ) :
    cohomologyMap (quotientFixedInclusion (K := K') (L := L') (G := G) R) A n ≫
        cohomologyMap (quotientTripleShortComplexMap hf hfG hLK hLK' R).τ₁ A n =
      cohomologyMap (quotientTripleShortComplexMap hf hfG hLK hLK' R).τ₂ A n ≫
        cohomologyMap (quotientFixedInclusion (K := K) (L := L) (G := G) R) A n :=
  (cohomologyMap_comp A _ _ n).symm.trans ((congrArg (cohomologyMap · A n)
    (quotientTripleShortComplexMap hf hfG hLK hLK' R).comm₁₂).trans (cohomologyMap_comp A _ _ n))

/-- **The connecting map `Hⁿ(K^G, L^G) → Hⁿ⁺¹(K*, K^G ∪ L*)` is natural** in equivariant
simplicial maps. -/
theorem quotientTripleCohomologyConnecting_naturality (n : ℕ) :
    quotientTripleCohomologyConnecting hLK' A n ≫
        cohomologyMap (quotientTripleShortComplexMap hf hfG hLK hLK' R).τ₃ A (n + 1) =
      cohomologyMap (quotientTripleShortComplexMap hf hfG hLK hLK' R).τ₁ A n ≫
        quotientTripleCohomologyConnecting hLK A n :=
  cohomology_δ_naturality A (quotientTripleShortComplexMap hf hfG hLK hLK' R)
    (quotientTripleCochainShortExact hLK A) (quotientTripleCochainShortExact hLK' A) n

end Naturality

end TopComb.Smith
