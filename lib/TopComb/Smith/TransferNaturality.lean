module

public import TopComb.Smith.Cochains
public import TopComb.Smith.ContiguitySmith

@[expose] public section

/-!
# Naturality of the transfers in cohomology

Bredon, *Introduction to Compact Transformation Groups*, Section III.2 (pp. 119–121) and
Section III.7 (p. 141). For an equivariant simplicial map `f : (K, L) → (K', L')` of pairs with
regular actions of a finite group `G`, and `f̄ : (K/G, L/G) → (K'/G, L'/G)` the induced map:

* `Smith.transferCohomology_naturality`: `f^* ≫ μ^* = μ'^* ≫ f̄^*` on `H^n(K', L'; A)`, the
  cohomology form of the naturality of the transfer used on p. 141;
* `Smith.transferCohomology_naturality_of_areContiguous`: the right side does not depend on the
  choice of `f` among contiguous equivariant maps (p. 141: contiguous equivariant maps induce
  contiguous maps of the orbit complexes);
* `Smith.subgroupTransferChainMap_naturality`, `Smith.subgroupTransferCohomology_naturality`:
  the same for the transfer `μ_{G/H}` of a subgroup `H` (2.5), on chains and in cohomology.
-/

noncomputable section

open Finset CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Transfer

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [MulAction G κ] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v)
  {R : Type v} [CommRing R] (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  [IsRegularAction K G] [IsRegularAction K' G] [IsInvariant L G] [IsInvariant L' G]
  [IsOrbitOrder G ι] [IsOrbitOrder G κ] (hLK : L ≤ K.toPreAbstractSimplicialComplex)
  (hLK' : L' ≤ K'.toPreAbstractSimplicialComplex) (A : ModuleCat.{max u v} R)

/-- **Naturality of the transfer on chains**, as chain maps: `f̄ ≫ μ' = μ ≫ f`. -/
theorem transferChainComplexMap_naturality :
    relChainComplexMap R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf) ≫
        transferChainComplexMap G hLK' R =
      transferChainComplexMap G hLK R ≫ relChainComplexMap R f hf := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact transferChainMap_naturality f hfG R hf hLK hLK'

/-- **Naturality of the transfer in cohomology** (Bredon, p. 141, in the dual form of p. 121):
for an equivariant simplicial map `f : (K, L) → (K', L')` with induced
`f̄ : (K/G, L/G) → (K'/G, L'/G)`, `f^* ≫ μ^* = μ'^* ≫ f̄^*` on `H^n(K', L'; A)`. -/
theorem transferCohomology_naturality (n : ℕ) :
    cohomologyMap (relChainComplexMap R f hf) A n ≫ transferCohomology G A hLK n =
      transferCohomology G A hLK' n ≫
        cohomologyMap (relChainComplexMap R (quotientSimplicialMap f hfG)
          (quotientSimplicialMap_mapsTo f hfG hf)) A n := by
  rw [transferCohomology, transferCohomology, ← cohomologyMap_comp, ← cohomologyMap_comp,
    transferChainComplexMap_naturality f hfG hf hLK hLK']

/-- **The square of the transfer does not depend on the equivariant map within a contiguity
class** (Bredon, p. 141): for contiguous equivariant maps `f, g : (K, L) → (K', L')`, the maps
`f̄^*` and `ḡ^*` of the orbit complexes agree, so `g^* ≫ μ^* = μ'^* ≫ f̄^*`. -/
theorem transferCohomology_naturality_of_areContiguous
    {g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex} (hgG : ∀ (c : G) (v : ι), g (c • v) = c • g v)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') (n : ℕ) :
    cohomologyMap (relChainComplexMap R g (RelChain.mapsTo_right hfgL)) A n ≫
        transferCohomology G A hLK n =
      transferCohomology G A hLK' n ≫
        cohomologyMap (relChainComplexMap R (quotientSimplicialMap f hfG)
          (quotientSimplicialMap_mapsTo f hfG (RelChain.mapsTo_left hfgL))) A n := by
  rw [transferCohomology_naturality g hgG (RelChain.mapsTo_right hfgL) hLK hLK' A n,
    quotientCohomologyMap_eq_of_areContiguous hfG hgG hfg hfgL A n]

end Transfer

section SumComp

variable {R : Type*} [Semiring R] {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid P] [Module R M] [Module R N] [Module R P] {J : Type*} (s : Finset J)

private theorem comp_finsetSum' (f : N →ₗ[R] P) (g : J → M →ₗ[R] N) :
    f ∘ₗ ∑ j ∈ s, g j = ∑ j ∈ s, f ∘ₗ g j :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

private theorem finsetSum_comp' (f : J → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ j ∈ s, f j) ∘ₗ g = ∑ j ∈ s, f j ∘ₗ g :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

end SumComp

section Subgroup

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  (H : Subgroup G) [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)] [LinearOrder (MulAction.orbitRel.Quotient H ι)]
  [LinearOrder (MulAction.orbitRel.Quotient H κ)]
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v)
  (R : Type v) [CommRing R] (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

omit [LinearOrder ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)] [LinearOrder (MulAction.orbitRel.Quotient H ι)]
  [LinearOrder (MulAction.orbitRel.Quotient H κ)] in
include hfG in
/-- An equivariant map is equivariant for every subgroup. -/
theorem subgroup_equivariant : ∀ (h : H) (v : ι), f (h • v) = h • f v :=
  fun h v => hfG (h : G) v

section Sum

variable [K.IsSimplicialAction G] [K'.IsSimplicialAction G] [IsInvariant L G] [IsInvariant L' G]
  [Finite G] {n : ℕ}

omit [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [LinearOrder (MulAction.orbitRel.Quotient G κ)] in
/-- `∑ᵢ π_H gᵢ` commutes with an equivariant map: `f̄_H ∘ (∑ᵢ π_H gᵢ) = (∑ᵢ π_H gᵢ) ∘ f`. -/
theorem rightCosetSumMap_naturality :
    RelChain.map R (quotientSimplicialMap (G := H) f (subgroup_equivariant H f hfG))
        (quotientSimplicialMap_mapsTo f (subgroup_equivariant H f hfG) hf) n ∘ₗ
        rightCosetSumMap K L H R n =
      rightCosetSumMap K' L' H R n ∘ₗ RelChain.map R f hf n := by
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [rightCosetSumMap, rightCosetSumMap, comp_finsetSum', finsetSum_comp']
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    rw [rightCosetQuotientMap_mk, rightCosetQuotientMap_mk, ← LinearMap.comp_assoc,
      quotientChainMap_naturality f (subgroup_equivariant H f hfG) R hf, LinearMap.comp_assoc,
      LinearMap.comp_assoc, relChainMap_comp_chainRep f hfG R hf g]

end Sum

variable [IsInvariant L G] [IsInvariant L' G] {n : ℕ} [Fintype G] [IsRegularAction K G]
  [IsRegularAction K' G] [IsOrbitOrder G ι] [IsOrbitOrder G κ]
  (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hLK' : L' ≤ K'.toPreAbstractSimplicialComplex)

/-- **Naturality of the transfer `μ_{G/H}` on chains** (Bredon, (2.5), p. 120, and p. 121):
`μ'_{G/H} ∘ f̄_G = f̄_H ∘ μ_{G/H}`. -/
theorem subgroupTransferChainMap_naturality :
    subgroupTransferChainMap hLK' H R n ∘ₗ
        RelChain.map R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf) n =
      RelChain.map R (quotientSimplicialMap (G := H) f (subgroup_equivariant H f hfG))
          (quotientSimplicialMap_mapsTo f (subgroup_equivariant H f hfG) hf) n ∘ₗ
        subgroupTransferChainMap hLK H R n := by
  rw [← LinearMap.cancel_right (quotientChainMap_surjective hLK R n), LinearMap.comp_assoc,
    quotientChainMap_naturality f hfG R hf, ← LinearMap.comp_assoc,
    subgroupTransferChainMap_comp_quotientChainMap, LinearMap.comp_assoc,
    subgroupTransferChainMap_comp_quotientChainMap, rightCosetSumMap_naturality H f hfG R hf]

/-- **Naturality of `μ_{G/H}`** as chain maps: `f̄_G ≫ μ'_{G/H} = μ_{G/H} ≫ f̄_H`. -/
theorem subgroupTransferChainComplexMap_naturality :
    relChainComplexMap R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo f hfG hf) ≫
        subgroupTransferChainComplexMap hLK' H R =
      subgroupTransferChainComplexMap hLK H R ≫
        relChainComplexMap R (quotientSimplicialMap (G := H) f (subgroup_equivariant H f hfG))
          (quotientSimplicialMap_mapsTo f (subgroup_equivariant H f hfG) hf) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact subgroupTransferChainMap_naturality H f hfG R hf hLK hLK'

variable (A : ModuleCat.{max u v} R)

/-- **Naturality of the transfer `(μ_{G/H})^*` in cohomology** (Bredon, p. 121, "the
generalization `μ_{G/H}` of `μ` dualizes"): `f̄_H^* ≫ (μ_{G/H})^* = (μ'_{G/H})^* ≫ f̄_G^*` on
`H^n(K'/H, L'/H; A)`. -/
theorem subgroupTransferCohomology_naturality (n : ℕ) :
    cohomologyMap (relChainComplexMap R (quotientSimplicialMap (G := H) f
        (subgroup_equivariant H f hfG))
        (quotientSimplicialMap_mapsTo f (subgroup_equivariant H f hfG) hf)) A n ≫
        cohomologyMap (subgroupTransferChainComplexMap hLK H R) A n =
      cohomologyMap (subgroupTransferChainComplexMap hLK' H R) A n ≫
        cohomologyMap (relChainComplexMap R (quotientSimplicialMap f hfG)
          (quotientSimplicialMap_mapsTo f hfG hf)) A n := by
  rw [← cohomologyMap_comp, ← cohomologyMap_comp,
    subgroupTransferChainComplexMap_naturality H f hfG R hf hLK hLK']

end Subgroup

end TopComb.Smith
