module

public import TopComb.Smith.CochainNaturality

@[expose] public section

/-!
# Naturality of `σ C(K, L) ≅ C(K*, K^G ∪ L*)` and of (3.10)

Bredon, *Introduction to Compact Transformation Groups*, Section III.3, (3.4) and (3.10)
(pp. 124–125), and Section III.7, (7.6) (p. 142). Let `G` of prime order `p` act regularly on
`K` and `K'`, and let `f : (K, L) → (K', L')` be an equivariant simplicial map of invariant
pairs. Then `f` sends `K^G ∪ L` into `K'^G ∪ L'` (`Smith.image_mem_fixedSupSubcomplex`), so the
induced map `f̄ : K* → K'*` of the orbit complexes is a map of pairs
`(K*, K^G ∪ L*) → (K'*, K'^G ∪ L'*)` (`Smith.quotientFixedSupChainMap`), and:

* the chain isomorphisms `σ C(K, L; 𝔽_p) ≅ C(K*, K^G ∪ L*; 𝔽_p)` commute with the maps induced
  by `f` (`Smith.sigmaChainIso_inv_naturality`, `Smith.sigmaChainIso_hom_naturality`);
* hence so do the isomorphisms (3.4) in homology (`Smith.smithHomologySigmaIso_naturality`) and
  (3.10) in cohomology (`Smith.smithCohomologySigmaIso_naturality`).
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Subcomplex

variable {ι κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}

/-- **An equivariant simplicial map sends `K^G ∪ L` into `K'^G ∪ L'`.** -/
theorem image_mem_fixedSupSubcomplex
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v) :
    ∀ ⦃s : Finset ι⦄, s ∈ fixedSupSubcomplex G K L → s.image f ∈ fixedSupSubcomplex G K' L' := by
  rintro s (⟨hsK, hfix⟩ | hsL)
  · refine Or.inl ⟨f.map_face hsK, fun w hw g => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [← hfG, hfix v hv g]
  · exact Or.inr (hf hsL)

end Subcomplex

section Maps

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {G : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (hfG : ∀ (g : G) (v : ι), f (g • v) = g • f v)

omit [LinearOrder ι] in
include hf in
/-- `f̄` sends `K^G ∪ L*` into `K'^G ∪ L'*`. -/
theorem quotientSimplicialMap_mapsTo_fixedSup :
    ∀ ⦃s : Finset (MulAction.orbitRel.Quotient G ι)⦄,
      s ∈ preQuotient G (fixedSupSubcomplex G K L) →
        s.image (quotientSimplicialMap f hfG) ∈ preQuotient G (fixedSupSubcomplex G K' L') :=
  quotientSimplicialMap_mapsTo f hfG (image_mem_fixedSupSubcomplex hf hfG)

/-- **The chain map `f̄ : C(K*, K^G ∪ L*) → C(K'*, K'^G ∪ L'*)`** induced by an equivariant
simplicial map. -/
def quotientFixedSupChainMap (R : Type v) [Ring R] :
    relChainComplex (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) R ⟶
      relChainComplex (K'.quotient G) (preQuotient G (fixedSupSubcomplex G K' L')) R :=
  relChainComplexMap R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo_fixedSup hf hfG)

/-- `f̄ ∘ π' = π' ∘ f` for the maps `π' : C(K, L) → C(K*, K^G ∪ L*)` of p. 124. -/
theorem quotientFixedChainMap_naturality (R : Type v) [Ring R] (n : ℕ) :
    RelChain.map R (quotientSimplicialMap f hfG) (quotientSimplicialMap_mapsTo_fixedSup hf hfG) n
        ∘ₗ quotientFixedChainMap (K := K) (L := L) (G := G) R n =
      quotientFixedChainMap (K := K') (L := L') (G := G) R n ∘ₗ RelChain.map R f hf n := by
  have h : (quotientSimplicialMap f hfG).comp (K.quotientProjSimplicialMap G) =
      (K'.quotientProjSimplicialMap G).comp f := DFunLike.ext _ _ fun _ => by
    simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, Function.comp_apply,
      quotientProjSimplicialMap_apply]
    rfl
  have h1 : ∀ ⦃s : Finset ι⦄, s ∈ L →
      s.image ((quotientSimplicialMap f hfG).comp (K.quotientProjSimplicialMap G)) ∈
        preQuotient G (fixedSupSubcomplex G K' L') := fun s hs => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
    exact quotientSimplicialMap_mapsTo_fixedSup hf hfG (quotientFixed_mapsTo L hs)
  have h2 : ∀ ⦃s : Finset ι⦄, s ∈ L →
      s.image ((K'.quotientProjSimplicialMap G).comp f) ∈
        preQuotient G (fixedSupSubcomplex G K' L') := fun s hs => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
    exact quotientFixed_mapsTo L' (hf hs)
  rw [quotientFixedChainMap, quotientFixedChainMap, ← RelChain.map_comp _ _ _ _ h1,
    ← RelChain.map_comp _ _ _ _ h2]
  exact RelChain.map_congr R h h1 h2 n

end Maps

section Sigma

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
  {p : ℕ} [Fact p.Prime] {g : G} (hLK : L ≤ K.toPreAbstractSimplicialComplex)
  (hLK' : L' ≤ K'.toPreAbstractSimplicialComplex) (hS : SmithHypotheses K p g)
  (hS' : SmithHypotheses K' p g)

/-- **Naturality of `σ C(K, L) ≅ C(K*, K^G ∪ L*)`, inverse form** (Bredon, p. 124): the
isomorphism `σ c ↦ π j(c)` commutes with the maps induced by an equivariant simplicial map. -/
theorem sigmaChainIso_inv_naturality :
    smithChainMap (φ := MonoidHom.id G) hf hfG g (p - 1) ≫ (sigmaChainIso hLK' hS').inv =
      (sigmaChainIso hLK hS).inv ≫ quotientFixedSupChainMap hf hfG (ZMod p) := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ⟨_, x, rfl⟩ => ?_
  have hx : ((smithChainMap (φ := MonoidHom.id G) hf hfG g (p - 1)).f n).hom
      ⟨(tauChain p g n ^ (p - 1)) x, x, rfl⟩ =
        ⟨(tauChain (K := K') (L := L') p g n ^ (p - 1)) (RelChain.map (ZMod p) f hf n x),
          RelChain.map (ZMod p) f hf n x, rfl⟩ :=
    Subtype.ext (map_tauChain_pow (φ := MonoidHom.id G) hf hfG g n (p - 1) x)
  change (sigmaChainEquiv hLK' hS' n).symm
      (((smithChainMap (φ := MonoidHom.id G) hf hfG g (p - 1)).f n).hom
        ⟨(tauChain p g n ^ (p - 1)) x, x, rfl⟩) =
    RelChain.map (ZMod p) (quotientSimplicialMap f hfG)
      (quotientSimplicialMap_mapsTo_fixedSup hf hfG) n
      ((sigmaChainEquiv hLK hS n).symm ⟨(tauChain p g n ^ (p - 1)) x, x, rfl⟩)
  rw [hx, sigmaChainEquiv_symm_sigma, sigmaChainEquiv_symm_sigma]
  exact (LinearMap.congr_fun (quotientFixedChainMap_naturality hf hfG (ZMod p) n) x).symm

/-- **Naturality of `σ C(K, L) ≅ C(K*, K^G ∪ L*)`** (Bredon, p. 124): `f ∘ (σ ℓ) = (σ ℓ) ∘ f̄`
from `C(K*, K^G ∪ L*)` to `σ C(K', L')`. -/
theorem sigmaChainIso_hom_naturality :
    (sigmaChainIso hLK hS).hom ≫ smithChainMap (φ := MonoidHom.id G) hf hfG g (p - 1) =
      quotientFixedSupChainMap hf hfG (ZMod p) ≫ (sigmaChainIso hLK' hS').hom := by
  rw [← Iso.comp_inv_eq, Category.assoc, sigmaChainIso_inv_naturality hf hfG hLK hLK' hS hS',
    Iso.hom_inv_id_assoc]

/-- **Naturality of (3.4)** (Bredon, p. 124): `H^σ_n(K, L) ≅ H_n(K*, K^G ∪ L*)` commutes with
the maps induced by an equivariant simplicial map. -/
theorem smithHomologySigmaIso_naturality (n : ℕ) :
    (smithHomologySigmaIso hLK hS n).hom ≫
        HomologicalComplex.homologyMap (quotientFixedSupChainMap hf hfG (ZMod p)) n =
      HomologicalComplex.homologyMap (smithChainMap (φ := MonoidHom.id G) hf hfG g (p - 1)) n ≫
        (smithHomologySigmaIso hLK' hS' n).hom := by
  change HomologicalComplex.homologyMap (sigmaChainIso hLK hS).inv n ≫ _ =
    _ ≫ HomologicalComplex.homologyMap (sigmaChainIso hLK' hS').inv n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    sigmaChainIso_inv_naturality hf hfG hLK hLK' hS hS']

/-- **Naturality of (3.10)** (Bredon, p. 125, used for (7.6) on p. 142):
`H^n_σ(K, L; A) ≅ H^n(K*, K^G ∪ L*; A)` commutes with the maps `f^*` induced by an equivariant
simplicial map `f : (K, L) → (K', L')`. -/
theorem smithCohomologySigmaIso_naturality (A : ModuleCat.{u} (ZMod p)) (n : ℕ) :
    (smithCohomologySigmaIso hLK' hS' A n).hom ≫
        cohomologyMap (quotientFixedSupChainMap hf hfG (ZMod p)) A n =
      cohomologyMap (smithChainMap (φ := MonoidHom.id G) hf hfG g (p - 1)) A n ≫
        (smithCohomologySigmaIso hLK hS A n).hom := by
  change cohomologyMap (sigmaChainIso hLK' hS').hom A n ≫ _ =
    _ ≫ cohomologyMap (sigmaChainIso hLK hS).hom A n
  rw [← cohomologyMap_comp, ← cohomologyMap_comp,
    sigmaChainIso_hom_naturality hf hfG hLK hLK' hS hS']

end Sigma

end TopComb.Smith
