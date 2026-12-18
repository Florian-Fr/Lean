module

public import TopComb.Cech.SmithFixed
public import TopComb.Cech.SmithTau
public import TopComb.Cech.OrbitCohomology
public import TopComb.Smith.QuotientTripleCohomology

@[expose] public section

/-!
# The isomorphism (7.6), the sequence of the triple `(X*, A* ∪ X^G, A*)` and the ladder (7.8)

Bredon, *Introduction to Compact Transformation Groups*, Section III.7, (7.6)–(7.8) (p. 143),
in Čech cohomology. Let `G` be a finite group acting on a paracompact Hausdorff space `X`, let
`X* = X/G` be the orbit space (`MulAction.orbitRel.Quotient G X`), `π : X → X*` the orbit map,
and `A ⊆ X` closed and invariant, `A* = π(A)`. The constructions use the regular `G`-coverings,
which are cofinal (Theorem III.6.1), and on whose nerves (3.4), (3.5) and (3.10) hold.

* `Cech.smithSigmaOrbitCohomologyIso`: **(7.6)**, `Ȟⁿ_σ(X, A; M) ≅ Ȟⁿ(X*, A* ∪ X^G; M)` for `G`
  cyclic of prime order `p`, `σ = τ^{p-1}`: the colimit of the natural isomorphisms (3.10)
  (`Cech.smithSigmaOrbitNatIso`), followed by Theorem III.6.7. It is canonical on the nerves
  (`Cech.toSmithCohomology_smithSigmaOrbitCohomologyIso_hom`).
* `Cech.orbitTripleProjection`, `Cech.orbitTripleRestriction`, `Cech.orbitTripleConnecting`: the
  Čech cohomology sequence of the triple `(X*, A* ∪ X^G, A*)` with `Ȟ(A* ∪ X^G, A*)` replaced by
  `Ȟ(X^G, A^G)`, `⋯ → Ȟⁿ(X*, A* ∪ X^G) → Ȟⁿ(X*, A*) → Ȟⁿ(X^G, A^G) → Ȟⁿ⁺¹(X*, A* ∪ X^G) → ⋯`,
  the colimit of the cohomology sequences of the bottom rows of (3.5) on the nerves, identified
  through Theorem III.6.7, the comparison of the orbit complexes with the nerves of the coverings
  of `X*` (`Cech.orbitCohomologyIso`) and Theorem III.6.6. It is exact
  (`Cech.exact_orbitTripleProjection_restriction`, `Cech.exact_orbitTripleRestriction_connecting`,
  `Cech.exact_orbitTripleConnecting_projection`) and starts with `0 →`
  (`Cech.injective_orbitTripleProjection_zero`); here `G` is any finite group.
* `Cech.orbitProjectionCohomology`: `π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)`, the colimit of the maps
  of the orbit maps `K(𝒰) → K(𝒰)/G`.
* **(7.8)**: the ladder from this sequence to the Smith sequence (7.5) for `ρ = σ`, `ρ̄ = τ`,
  with vertical maps the inverse of (7.6), `π^*` and `(0, 1)`, commutes
  (`Cech.orbitTripleProjection_comp_orbitProjectionCohomology`,
  `Cech.orbitTripleRestriction_comp_smithFixedInr`,
  `Cech.orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv`).

On each nerve the ladder is the cohomology ladder of (3.5) (`Smith.smithQuotientShortComplexMap`,
`Smith.smithCohomologySigmaIso_inv_comp_projection`, `Smith.smithCohomologyInclusion_quotient`,
`Smith.smithCohomologyConnecting_zero_fixed`).
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb

/-- **Exactness is preserved by conjugation with isomorphisms**: if `A → B → C` is exact, so is
`A' → B' → C'` obtained by composing with isomorphisms `A ≅ A'`, `B ≅ B'`, `C ≅ C'`. -/
theorem exact_iso_conj {R : Type*} [Ring R] {A₁ B₁ C₁ A₂ B₂ C₂ : ModuleCat R} {f : A₁ ⟶ B₁}
    {g : B₁ ⟶ C₁} (h : Function.Exact f.hom g.hom) (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂)
    (eC : C₁ ≅ C₂) : Function.Exact (eA.inv ≫ f ≫ eB.hom).hom (eB.inv ≫ g ≫ eC.hom).hom := by
  have h₁ := (LinearEquiv.conj_exact_iff_exact f.hom g.hom eB.toLinearEquiv).mpr h
  have h₂ := (LinearEquiv.postcomp_exact_iff_exact (f := eB.hom.hom ∘ₗ f.hom)
    (g := g.hom ∘ₗ eB.inv.hom) (e := eC.toLinearEquiv)).mpr h₁
  exact (LinearEquiv.precomp_exact_iff_exact (f := eB.hom.hom ∘ₗ f.hom)
    (g := eC.hom.hom ∘ₗ g.hom ∘ₗ eB.inv.hom) (e := eA.symm.toLinearEquiv)).mpr h₂

namespace Smith

universe u

/-- `1 ≤ p − 1` for a prime `p`. -/
theorem one_le_prime_sub_one (p : ℕ) [Fact p.Prime] : 1 ≤ p - 1 := by
  have := (Fact.out : p.Prime).two_le
  omega

section Ladder

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]
  {g : G} (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hS : SmithHypotheses K p g)
  (A : ModuleCat.{u} (ZMod p))

/-- **The ladder (3.5) as a morphism of short exact sequences** (Bredon, p. 124): from the Smith
sequence `0 → τ C(K, L) ⊕ C(K^G, L^G) → C(K, L) → σ C(K, L) → 0` of `ρ = σ` to the sequence
`0 → C(K^G, L^G) → C(K*, L*) → C(K*, K^G ∪ L*) → 0` of the triple, with vertical maps `(0, 1)`,
`π` and the isomorphism of (3.4). -/
def smithQuotientShortComplexMap :
    smithShortComplex K L p hS (one_le_prime_sub_one p) (Nat.sub_le p 1) ⟶
      quotientTripleShortComplex (K := K) (L := L) (G := G) hLK (ZMod p) where
  τ₁ := prodChainComplex.snd _ _
  τ₂ := quotientChainComplexMap (ZMod p)
  τ₃ := (sigmaChainIso hLK hS).inv
  comm₁₂ := smithSquare_3_5_left.symm
  comm₂₃ := (smithSquare_3_5_right hLK hS).symm

/-- **(3.5) in cohomology, first square** (Bredon, pp. 124–125): `σ^* ∘ (3.10)⁻¹ = π^* ∘ j^*`
from `Hⁿ(K*, K^G ∪ L*)` to `Hⁿ(K, L)`. -/
theorem smithCohomologySigmaIso_inv_comp_projection (n : ℕ) :
    (smithCohomologySigmaIso hLK hS A n).inv ≫
        cohomologyMap (smithProjection (K := K) (L := L) (p := p) g (p - 1)) A n =
      cohomologyMap (quotientTripleProj K L G (ZMod p)) A n ≫
        cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) (ZMod p)) A n := by
  rw [Iso.inv_comp_eq, ← cohomologyMap_comp]
  change _ = cohomologyMap (sigmaChainIso hLK hS).hom A n ≫ _
  rw [← cohomologyMap_comp, ← smithSquare_3_5_right hLK hS, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- `Hom(-, A)` of the zero chain map is zero in cohomology. -/
theorem cohomologyMap_zero {X Y : ChainComplex (ModuleCat.{u} (ZMod p)) ℕ} (n : ℕ) :
    cohomologyMap (0 : X ⟶ Y) A n = 0 := by
  rw [cohomologyMap, cochainMap_zero, HomologicalComplex.homologyMap_zero]

omit [IsOrbitOrder G ι] in
/-- **(3.5) in cohomology, second square** (Bredon, pp. 124–125): `i^* ∘ π^* = (0, 1) ∘ incl^*`
from `Hⁿ(K*, L*)` to `Hⁿ_τ(K, L) ⊕ Hⁿ(K^G, L^G)`. -/
theorem smithCohomologyInclusion_quotient (n : ℕ)
    (x : relCohomology (K.quotient G) (preQuotient G L) (ZMod p) A n) :
    smithCohomologyInclusion A g (p - (p - 1)) n
        ((cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) (ZMod p)) A n).hom
          x) =
      (0, (cohomologyMap (quotientFixedInclusion (K := K) (L := L) (G := G) (ZMod p)) A n).hom
        x) := by
  have h0 : smithInclusion (K := K) (L := L) (p := p) g (p - (p - 1)) ≫
      quotientChainComplexMap (G := G) (ZMod p) = 0 := by
    rw [← inl_comp_smithSumInclusion, Category.assoc, smithSquare_3_5_left, ← Category.assoc,
      prodChainComplex.inl_snd, zero_comp]
  refine Prod.ext ?_ ?_
  · change (cohomologyMap (smithInclusion g (p - (p - 1))) A n).hom
      ((cohomologyMap (quotientChainComplexMap (G := G) (ZMod p)) A n).hom x) = 0
    rw [cohomologyMap_comp_apply, h0, cohomologyMap_zero]
    rfl
  · change (cohomologyMap (fixedChainComplexMap G (ZMod p)) A n).hom
      ((cohomologyMap (quotientChainComplexMap (G := G) (ZMod p)) A n).hom x) = _
    rw [cohomologyMap_comp_apply]
    rfl

/-- **(3.5) in cohomology, third square** (Bredon, pp. 124–125): `δ^*(0, y) = (3.10)⁻¹ (δ^* y)`
for `y ∈ Hⁿ(K^G, L^G)`, the connecting maps of the Smith sequence of `ρ = σ` and of the sequence
of the triple. -/
theorem smithCohomologyConnecting_zero_fixed (n : ℕ)
    (y : relCohomology (fixedComplex G K) (preFixedComplex G L) (ZMod p) A n) :
    smithCohomologyConnecting A hS (one_le_prime_sub_one p) le_rfl n (0, y) =
      (smithCohomologySigmaIso hLK hS A (n + 1)).inv.hom
        ((quotientTripleCohomologyConnecting hLK A n).hom y) := by
  have E := cohomology_δ_naturality A (smithQuotientShortComplexMap hLK hS)
    (smithCochainShortExact A hS (one_le_prime_sub_one p) le_rfl)
    (quotientTripleCochainShortExact hLK A) n
  have hsum : (smithSumCohomologyEquiv A g (p - (p - 1)) n).symm (0, y) =
      (cohomologyMap (prodChainComplex.snd _ _) A n).hom y := by
    change (cohomologyMap (prodChainComplex.fst _ _) A n).hom 0 +
      (cohomologyMap (prodChainComplex.snd _ _) A n).hom y = _
    rw [map_zero, zero_add]
  exact (congrArg ((smithCochainShortExact A hS (one_le_prime_sub_one p) le_rfl).δ n (n + 1)
    rfl).hom hsum).trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E) y).symm

end Ladder

end Smith

namespace Cech

universe u v

open GCovering

/-- `K(𝒰|A)` is a subcomplex of `K(𝒰)`. -/
theorem GCovering.subnerve_rel_le {G : Type*} [Group G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] (𝒰 : GCovering G X) (A : Set X) :
    𝒰.subnerve .rel A ≤ 𝒰.nerve.toPreAbstractSimplicialComplex :=
  𝒰.nerveRel_le A

section Sigma

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {p : ℕ} [Fact p.Prime] {g : G}
  (M : ModuleCat.{u} (ZMod p)) (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

variable (G X g) in
/-- **The isomorphisms (3.10) as a natural isomorphism** (Bredon, p. 143: the isomorphism (3.10)
is natural): over the regular `G`-coverings `𝒰`,
`Hⁿ_σ(K(𝒰), K(𝒰|A); M) ≅ Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)`, `σ = τ^{p-1}`. -/
def smithSigmaOrbitNatIso (n : ℕ) :
    regularFunctor G X ⋙ smithCohomologyDiagram G X hA .rel p g (p - 1) M n ≅
      regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M n :=
  NatIso.ofComponents
    (fun 𝒰 =>
      haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
      haveI := 𝒰.1.isInvariant_subnerve .rel hA
      Smith.smithCohomologySigmaIso (𝒰.1.subnerve_rel_le A) (𝒰.1.smithHypotheses_nerve hG hg) M n)
    fun {𝒰 𝒱} h => by
      have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒰).nerve G := 𝒰.2
      have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒱).nerve G := 𝒱.2
      have := ((regularFunctor G X).obj 𝒰).isInvariant_subnerve .rel hA
      have := ((regularFunctor G X).obj 𝒱).isInvariant_subnerve .rel hA
      have hp := (leOfHom ((regularFunctor G X).map h)).isProjection_projection
      exact (Smith.smithCohomologySigmaIso_naturality
        (f := IsProjectionAlong.simplicialMap (f := id) hp)
        (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (A := A) (B := A) (k := .rel)
          hp subset_rfl hs) (leOfHom ((regularFunctor G X).map h)).projection_smul
        (𝒱.1.subnerve_rel_le A) (𝒰.1.subnerve_rel_le A) (𝒱.1.smithHypotheses_nerve hG hg)
        (𝒰.1.smithHypotheses_nerve hG hg) M n).symm

variable [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **(7.6)** (Bredon, *Introduction to Compact Transformation Groups*, (7.6), p. 143): for `G`
cyclic of prime order `p` acting on a paracompact Hausdorff space `X` and `A ⊆ X` invariant,
`Ȟⁿ_σ(X, A; M) ≅ Ȟⁿ(X*, A* ∪ X^G; M)`, `σ = τ^{p-1}`, `A* ∪ X^G = π(A ∪ X^G)`. It is the colimit
over the regular `G`-coverings of the natural isomorphisms (3.10), followed by Theorem III.6.7. -/
def smithSigmaOrbitCohomologyIso (n : ℕ) :
    smithCohomology G X hA .rel p g (p - 1) M n ≅
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n :=
  (smithCohomologyIsoOfIsCofinal hA .rel p g (p - 1) M n isCofinal_isRegular).symm ≪≫
    HasColimit.isoOfNatIso (smithSigmaOrbitNatIso G X hA g M hG hg n) ≪≫
      orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular

/-- **(7.6) is canonical** (Bredon, p. 143): on the image of the Smith special cohomology of the
nerve of a regular `G`-covering `𝒰`, the isomorphism (7.6) is the isomorphism (3.10) of `𝒰`
followed by the map to the limit of Theorem III.6.7 and its isomorphism. -/
theorem toSmithCohomology_smithSigmaOrbitCohomologyIso_hom (n : ℕ) (𝒰 : GCovering G X)
    (h𝒰 : 𝒰.IsRegular) :
    haveI : Smith.IsRegularAction 𝒰.nerve G := h𝒰
    haveI := 𝒰.isInvariant_subnerve .rel hA
    toSmithCohomology hA .rel p g (p - 1) M n 𝒰 ≫ (smithSigmaOrbitCohomologyIso hA M hG hg n).hom =
      (Smith.smithCohomologySigmaIso (𝒰.subnerve_rel_le A) (𝒰.smithHypotheses_nerve hG hg) M
          n).hom ≫
        colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫
          (orbitFixedCohomologyIso A M n).hom := by
  have e₁ := ι_smithCohomologyIsoOfIsCofinal_hom hA .rel p g (p - 1) M n isCofinal_isRegular
    ⟨𝒰, h𝒰⟩
  have e₂ := (Iso.comp_inv_eq _).mpr e₁.symm
  have e₃ := HasColimit.ι_isoOfNatIso_hom (smithSigmaOrbitNatIso G X hA g M hG hg n) ⟨𝒰, h𝒰⟩
  have e₄ : colimit.ι (regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M n) ⟨𝒰, h𝒰⟩ ≫
      (orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular).hom =
        colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫
          (orbitFixedCohomologyIso A M n).hom := by
    rw [orbitFixedCohomologyIsoOfIsCofinal, Iso.trans_hom,
      ι_quotientDiagramIsoOfIsCofinal_hom_assoc]
  rw [smithSigmaOrbitCohomologyIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₃)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₄)

end Sigma

section Triple

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

variable (G X) in
/-- **`Hⁿ(K*, K^G ∪ L*) → Hⁿ(K*, L*)` as a natural transformation** over the regular
`G`-coverings (Bredon, (3.5) dualized, p. 143), `K = K(𝒰)`, `L = K(𝒰|A)`. -/
def orbitTripleProjectionDiagram (n : ℕ) :
    regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M n ⟶
      regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n where
  app 𝒰 := Smith.cohomologyMap (Smith.quotientTripleProj 𝒰.1.nerve (𝒰.1.subnerve .rel A) G R) M n
  naturality 𝒰 𝒱 h := by
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒰).nerve G := 𝒰.2
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒱).nerve G := 𝒱.2
    have := ((regularFunctor G X).obj 𝒰).isInvariant_subnerve .rel hA
    have := ((regularFunctor G X).obj 𝒱).isInvariant_subnerve .rel hA
    have hp := (leOfHom ((regularFunctor G X).map h)).isProjection_projection
    exact (Smith.quotientTripleProjCohomology_naturality
      (f := IsProjectionAlong.simplicialMap (f := id) hp)
      (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (A := A) (B := A) (k := .rel)
        hp subset_rfl hs) (leOfHom ((regularFunctor G X).map h)).projection_smul
      (𝒱.1.subnerve_rel_le A) (𝒰.1.subnerve_rel_le A) M n).symm

variable (G X) in
/-- **`Hⁿ(K*, L*) → Hⁿ(K^G, L^G)` as a natural transformation** over the regular `G`-coverings
(Bredon, (3.5) dualized, p. 143): the restriction along `C(K^G, L^G) → C(K*, L*)`, which
identifies `C(K^G, L^G)` with `C(K^G ∪ L*, L*)`. -/
def orbitTripleRestrictionDiagram (n : ℕ) :
    regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n ⟶
      regularFunctor G X ⋙ fixedCohomologyDiagram G X .rel A M n where
  app 𝒰 :=
    haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
    haveI := 𝒰.1.isInvariant_subnerve .rel hA
    Smith.cohomologyMap (Smith.quotientFixedInclusion (K := 𝒰.1.nerve) (L := 𝒰.1.subnerve .rel A)
      (G := G) R) M n
  naturality 𝒰 𝒱 h := by
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒰).nerve G := 𝒰.2
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒱).nerve G := 𝒱.2
    have := ((regularFunctor G X).obj 𝒰).isInvariant_subnerve .rel hA
    have := ((regularFunctor G X).obj 𝒱).isInvariant_subnerve .rel hA
    have hp := (leOfHom ((regularFunctor G X).map h)).isProjection_projection
    exact (Smith.quotientFixedInclusionCohomology_naturality
      (f := IsProjectionAlong.simplicialMap (f := id) hp)
      (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (A := A) (B := A) (k := .rel)
        hp subset_rfl hs) (leOfHom ((regularFunctor G X).map h)).projection_smul
      (𝒱.1.subnerve_rel_le A) (𝒰.1.subnerve_rel_le A) M n).symm

variable (G X) in
/-- **The connecting map `Hⁿ(K^G, L^G) → Hⁿ⁺¹(K*, K^G ∪ L*)` as a natural transformation** over
the regular `G`-coverings (Bredon, (3.5) dualized, p. 143). -/
def orbitTripleConnectingDiagram (n : ℕ) :
    regularFunctor G X ⋙ fixedCohomologyDiagram G X .rel A M n ⟶
      regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M (n + 1) where
  app 𝒰 :=
    haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
    haveI := 𝒰.1.isInvariant_subnerve .rel hA
    Smith.quotientTripleCohomologyConnecting (𝒰.1.subnerve_rel_le A) M n
  naturality 𝒰 𝒱 h := by
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒰).nerve G := 𝒰.2
    have : Smith.IsRegularAction ((regularFunctor G X).obj 𝒱).nerve G := 𝒱.2
    have := ((regularFunctor G X).obj 𝒰).isInvariant_subnerve .rel hA
    have := ((regularFunctor G X).obj 𝒱).isInvariant_subnerve .rel hA
    have hp := (leOfHom ((regularFunctor G X).map h)).isProjection_projection
    exact (Smith.quotientTripleCohomologyConnecting_naturality
      (f := IsProjectionAlong.simplicialMap (f := id) hp)
      (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (A := A) (B := A) (k := .rel)
        hp subset_rfl hs) (leOfHom ((regularFunctor G X).map h)).projection_smul
      (𝒱.1.subnerve_rel_le A) (𝒰.1.subnerve_rel_le A) M n).symm

variable (G X) in
/-- **`π^*` on the nerves as a natural transformation**: `Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M) →
Hⁿ(K(𝒰), K(𝒰|A); M)`, induced by the orbit maps `K(𝒰) → K(𝒰)/G`, natural in the `G`-covering
`𝒰`. -/
def orbitProjectionDiagram (n : ℕ) :
    orbitCohomologyDiagram G X A M n ⟶ cohomologyDiagram G X .rel A M n where
  app 𝒰 := Smith.cohomologyMap (Smith.quotientChainComplexMap (K := 𝒰.nerve)
    (L := 𝒰.subnerve .rel A) (G := G) R) M n
  naturality 𝒰 𝒱 h := by
    have hp := (leOfHom h).isProjection_projection
    refine (Smith.cohomologyMap_comp M _ _ n).symm.trans (Eq.trans ?_
      (Smith.cohomologyMap_comp M _ _ n))
    exact congrArg (Smith.cohomologyMap · M n) (Smith.quotientChainComplexMap_naturality
      (f := IsProjectionAlong.simplicialMap (f := id) hp)
      (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) (A := A) (B := A) (k := .rel)
        hp subset_rfl hs) (leOfHom h).projection_smul R)

variable [ContinuousConstSMul G X]

/-- **`π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)`** (Bredon, (7.8), p. 143), `A* = π(A)`: the inverse of
the comparison `lim→ Hⁿ(K(𝒰)/G, K(𝒰|A)/G) ≅ Ȟⁿ(X*, A*)` (`Cech.orbitCohomologyIso`) followed by
the colimit of the maps of the orbit maps `K(𝒰) → K(𝒰)/G`. -/
def orbitProjectionCohomology (n : ℕ) :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n ⟶ cohomology G X A M n .rel :=
  (orbitCohomologyIso A M n).inv ≫ colimMap (orbitProjectionDiagram G X M n)

/-- **`π^*` on the orbit complexes**: on the image of `Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)` it is the
map of the orbit map `K(𝒰) → K(𝒰)/G` followed by the map of `𝒰` to `Ȟⁿ(X, A; M)`. -/
@[reassoc]
theorem ι_orbitProjectionCohomology (n : ℕ) (𝒰 : GCovering G X) :
    colimit.ι (orbitCohomologyDiagram G X A M n) 𝒰 ≫ (orbitCohomologyIso A M n).hom ≫
        orbitProjectionCohomology M n =
      (orbitProjectionDiagram G X M n).app 𝒰 ≫ toCohomology .rel A M n 𝒰 :=
  (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (ι_colimMap _ _)

variable [Finite G] [ParacompactSpace X] [T2Space X]

/-- The isomorphism of Theorem III.6.7 over the regular `G`-coverings on the orbit complexes. -/
@[reassoc]
theorem ι_orbitFixedCohomologyIsoRegular_hom (n : ℕ)
    (𝒰 : {𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫
        (orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular).hom =
      colimit.ι (orbitFixedCohomologyDiagram G X A M n) 𝒰.1 ≫
        (orbitFixedCohomologyIso A M n).hom := by
  rw [orbitFixedCohomologyIsoOfIsCofinal, Iso.trans_hom,
    ι_quotientDiagramIsoOfIsCofinal_hom_assoc]

variable (A) in
/-- `lim→ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) ≅ Ȟⁿ(X^G, A^G; M)`, the limit over the regular `G`-coverings
(Theorem III.6.6, `Cech.fixedPointsCohomologyIso`). -/
def fixedPointsCohomologyIsoRegular (hAc : IsClosed A) (n : ℕ) :
    colimit (regularFunctor G X ⋙ fixedCohomologyDiagram G X .rel A M n) ≅
      cohomology PUnit.{1} ↥(MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) M n :=
  haveI := final_of_isCofinal (isCofinal_isRegular (G := G) (X := X))
  Functor.Final.colimitIso (regularFunctor G X) (fixedCohomologyDiagram G X .rel A M n) ≪≫
    fixedPointsCohomologyIso A M n hAc

/-- `Cech.fixedPointsCohomologyIsoRegular` on the fixed complexes. -/
@[reassoc]
theorem ι_fixedPointsCohomologyIsoRegular_hom (hAc : IsClosed A) (n : ℕ)
    (𝒰 : {𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ fixedCohomologyDiagram G X .rel A M n) 𝒰 ≫
        (fixedPointsCohomologyIsoRegular A M hAc n).hom =
      colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰.1 ≫
        (fixedPointsCohomologyIso A M n hAc).hom := by
  have := final_of_isCofinal (isCofinal_isRegular (G := G) (X := X))
  rw [fixedPointsCohomologyIsoRegular, Iso.trans_hom, Functor.Final.ι_colimitIso_hom_assoc]
  rfl

variable (hAc : IsClosed A)

/-- **`Ȟⁿ(X*, A* ∪ X^G; M) → Ȟⁿ(X*, A*; M)`** (Bredon, (7.8), p. 143): the map of the Čech
cohomology sequence of the triple `(X*, A* ∪ X^G, A*)`, the colimit over the regular
`G`-coverings of the maps `Hⁿ(K*, K^G ∪ L*) → Hⁿ(K*, L*)`, read through Theorem III.6.7 and
`Cech.orbitCohomologyIso`. -/
def orbitTripleProjection (n : ℕ) :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M n ⟶
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n :=
  (orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular).inv ≫
    colimMap (orbitTripleProjectionDiagram G X hA M n) ≫ (regularOrbitCohomologyIso G A M n).hom

/-- **`Ȟⁿ(X*, A*; M) → Ȟⁿ(X^G, A^G; M)`** (Bredon, (7.8), p. 143): the map of the Čech
cohomology sequence of the triple `(X*, A* ∪ X^G, A*)` to `Ȟⁿ(A* ∪ X^G, A*)`, replaced by
`Ȟⁿ(X^G, A^G)`; the colimit over the regular `G`-coverings of the restrictions
`Hⁿ(K*, L*) → Hⁿ(K^G, L^G)`, read through `Cech.orbitCohomologyIso` and Theorem III.6.6. -/
def orbitTripleRestriction (n : ℕ) :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n ⟶
      cohomology PUnit.{1} ↥(MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) M n :=
  (regularOrbitCohomologyIso G A M n).inv ≫ colimMap (orbitTripleRestrictionDiagram G X hA M n) ≫
    (fixedPointsCohomologyIsoRegular A M hAc n).hom

/-- **`Ȟⁿ(X^G, A^G; M) → Ȟⁿ⁺¹(X*, A* ∪ X^G; M)`** (Bredon, (7.8), p. 143): the connecting map of
the Čech cohomology sequence of the triple `(X*, A* ∪ X^G, A*)`, the colimit over the regular
`G`-coverings of the connecting maps `Hⁿ(K^G, L^G) → Hⁿ⁺¹(K*, K^G ∪ L*)`. -/
def orbitTripleConnecting (n : ℕ) :
    cohomology PUnit.{1} ↥(MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) M n ⟶
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' (A ∪ MulAction.fixedPoints G X)) M (n + 1) :=
  (fixedPointsCohomologyIsoRegular A M hAc n).inv ≫
    colimMap (orbitTripleConnectingDiagram G X hA M n) ≫
      (orbitFixedCohomologyIsoOfIsCofinal A M (n + 1) isCofinal_isRegular).hom

/-- **`Ȟⁿ(X*, A* ∪ X^G) → Ȟⁿ(X*, A*)` on the orbit complexes**: on the image of
`Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)`, `𝒰` regular, it is the map of the pairs followed by the
map of `𝒰` to `Ȟⁿ(X*, A*; M)`. -/
@[reassoc]
theorem ι_orbitTripleProjection (n : ℕ) (𝒰 : {𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫
        (orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular).hom ≫
          orbitTripleProjection hA M n =
      (orbitTripleProjectionDiagram G X hA M n).app 𝒰 ≫
        colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
          (regularOrbitCohomologyIso G A M n).hom :=
  (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (ι_colimMap_assoc _ _ _)

/-- **`Ȟⁿ(X*, A*) → Ȟⁿ(X^G, A^G)` on the orbit complexes**: on the image of
`Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)`, `𝒰` regular, it is the restriction to `Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)`
followed by the map to `Ȟⁿ(X^G, A^G; M)`. -/
@[reassoc]
theorem ι_orbitTripleRestriction (n : ℕ) (𝒰 : {𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
        (regularOrbitCohomologyIso G A M n).hom ≫ orbitTripleRestriction hA M hAc n =
      (orbitTripleRestrictionDiagram G X hA M n).app 𝒰 ≫
        colimit.ι (regularFunctor G X ⋙ fixedCohomologyDiagram G X .rel A M n) 𝒰 ≫
          (fixedPointsCohomologyIsoRegular A M hAc n).hom :=
  (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (ι_colimMap_assoc _ _ _)

/-- **`Ȟⁿ(X^G, A^G) → Ȟⁿ⁺¹(X*, A* ∪ X^G)` on the fixed complexes**: on the image of
`Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)`, `𝒰` regular, it is the connecting map of the sequence of the triple
of `𝒰` followed by the map to `Ȟⁿ⁺¹(X*, A* ∪ X^G; M)`. -/
@[reassoc]
theorem ι_orbitTripleConnecting (n : ℕ) (𝒰 : {𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ fixedCohomologyDiagram G X .rel A M n) 𝒰 ≫
        (fixedPointsCohomologyIsoRegular A M hAc n).hom ≫ orbitTripleConnecting hA M hAc n =
      (orbitTripleConnectingDiagram G X hA M n).app 𝒰 ≫
        colimit.ι (regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M (n + 1)) 𝒰 ≫
          (orbitFixedCohomologyIsoOfIsCofinal A M (n + 1) isCofinal_isRegular).hom :=
  (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (ι_colimMap_assoc _ _ _)

/-- **The sequence of the triple `(X*, A* ∪ X^G, A*)`, exactness at `Ȟⁿ(X*, A*; M)`** (Bredon,
(7.8), p. 143). -/
theorem exact_orbitTripleProjection_restriction (n : ℕ) :
    Function.Exact (orbitTripleProjection hA M n).hom (orbitTripleRestriction hA M hAc n).hom :=
  exact_iso_conj (exact_colimMap (orbitTripleProjectionDiagram G X hA M n)
    (orbitTripleRestrictionDiagram G X hA M n) fun 𝒰 =>
      haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
      haveI := 𝒰.1.isInvariant_subnerve .rel hA
      Smith.exact_quotientTripleCohomology₂ (𝒰.1.subnerve_rel_le A) M n) _ _ _

/-- **The sequence of the triple `(X*, A* ∪ X^G, A*)`, exactness at `Ȟⁿ(X^G, A^G; M)`** (Bredon,
(7.8), p. 143). -/
theorem exact_orbitTripleRestriction_connecting (n : ℕ) :
    Function.Exact (orbitTripleRestriction hA M hAc n).hom
      (orbitTripleConnecting hA M hAc n).hom :=
  exact_iso_conj (exact_colimMap (orbitTripleRestrictionDiagram G X hA M n)
    (orbitTripleConnectingDiagram G X hA M n) fun 𝒰 =>
      haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
      haveI := 𝒰.1.isInvariant_subnerve .rel hA
      Smith.exact_quotientTripleCohomology₃ (𝒰.1.subnerve_rel_le A) M n) _ _ _

/-- **The sequence of the triple `(X*, A* ∪ X^G, A*)`, exactness at
`Ȟⁿ⁺¹(X*, A* ∪ X^G; M)`** (Bredon, (7.8), p. 143). -/
theorem exact_orbitTripleConnecting_projection (n : ℕ) :
    Function.Exact (orbitTripleConnecting hA M hAc n).hom
      (orbitTripleProjection hA M (n + 1)).hom :=
  exact_iso_conj (exact_colimMap (orbitTripleConnectingDiagram G X hA M n)
    (orbitTripleProjectionDiagram G X hA M (n + 1)) fun 𝒰 =>
      haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
      haveI := 𝒰.1.isInvariant_subnerve .rel hA
      Smith.exact_quotientTripleCohomology₁ (𝒰.1.subnerve_rel_le A) M n) _ _ _

/-- **The sequence of the triple `(X*, A* ∪ X^G, A*)` starts with `0 →`** (Bredon, p. 143):
`Ȟ⁰(X*, A* ∪ X^G; M) → Ȟ⁰(X*, A*; M)` is injective. -/
theorem injective_orbitTripleProjection_zero :
    Function.Injective (orbitTripleProjection hA M 0).hom := by
  have : Mono (colimMap (orbitTripleProjectionDiagram G X hA M 0)) :=
    (ModuleCat.mono_iff_injective _).mpr
      (injective_colimMap (orbitTripleProjectionDiagram G X hA M 0) fun 𝒰 =>
        haveI : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
        haveI := 𝒰.1.isInvariant_subnerve .rel hA
        Smith.injective_homologyMap_f_zero
          (Smith.quotientTripleCochainShortExact (𝒰.1.subnerve_rel_le A) M))
  exact (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono (_ ≫ _ ≫ _)))

end Triple

section Projection

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {p : ℕ} {g : G} (M : ModuleCat.{u} (ZMod p))

/-- `ρ^*` of (7.5) on the Smith special cohomology of the nerves, as a composite. -/
@[reassoc]
theorem toSmithCohomology_smithCohomologyProjection (i n : ℕ) (𝒰 : GCovering G X) :
    toSmithCohomology hA .rel p g i M n 𝒰 ≫ smithCohomologyProjection G X hA .rel p g M i n =
      (smithProjectionDiagram G X hA .rel p g M i n).app 𝒰 ≫ toCohomology .rel A M n 𝒰 :=
  ι_colimMap _ _

end Projection

section Ladder

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {p : ℕ} [Fact p.Prime] {g : G}
  (M : ModuleCat.{u} (ZMod p)) (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

variable (G X g) in
/-- **`(0, 1) : Ȟⁿ(X^G, A^G; M) → Ȟⁿ_ρ̄(X, A; M) × Ȟⁿ(X^G, A^G; M)`** (Bredon, (7.8), p. 143),
`ρ̄ = τ^j`. -/
def smithFixedInr (j n : ℕ) :
    fixedPointsCohomology G X p M A n ⟶ ModuleCat.of (ZMod p)
      ((smithCohomology G X hA .rel p g j M n).carrier ×
        (fixedPointsCohomology G X p M A n).carrier) :=
  ModuleCat.ofHom (LinearMap.inr (ZMod p) _ _)

variable [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **The inverse of (7.6) on the orbit complexes**: on the image of
`Hⁿ(K(𝒰)/G, (K(𝒰|A) ∪ K(𝒰)^G)/G; M)`, `𝒰` regular, it is the inverse of (3.10) for `𝒰`
followed by the map to `Ȟⁿ_σ(X, A; M)`. -/
@[reassoc]
theorem ι_smithSigmaOrbitCohomologyIso_inv (n : ℕ) (𝒰 : {𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitFixedCohomologyDiagram G X A M n) 𝒰 ≫
        (orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular).hom ≫
          (smithSigmaOrbitCohomologyIso hA M hG hg n).inv =
      (smithSigmaOrbitNatIso G X hA g M hG hg n).inv.app 𝒰 ≫
        toSmithCohomology hA .rel p g (p - 1) M n 𝒰.1 := by
  rw [smithSigmaOrbitCohomologyIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc, HasColimit.ι_isoOfNatIso_inv_assoc,
    ι_smithCohomologyIsoOfIsCofinal_hom]

/-- **(7.8), first square** (Bredon, (7.8), p. 143): `σ^* ∘ (7.6)⁻¹ = π^* ∘ j^*` from
`Ȟⁿ(X*, A* ∪ X^G; M)` to `Ȟⁿ(X, A; M)`, `σ^*` the map `ρ^*` of (7.5) for `ρ = σ`. -/
theorem orbitTripleProjection_comp_orbitProjectionCohomology (n : ℕ) :
    orbitTripleProjection hA M n ≫ orbitProjectionCohomology M n =
      (smithSigmaOrbitCohomologyIso hA M hG hg n).inv ≫
        smithCohomologyProjection G X hA .rel p g M (p - 1) n := by
  rw [← cancel_epi (orbitFixedCohomologyIsoOfIsCofinal A M n isCofinal_isRegular).hom]
  refine colimit.hom_ext fun 𝒰 => ?_
  have : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
  have := 𝒰.1.isInvariant_subnerve .rel hA
  have P := Smith.smithCohomologySigmaIso_inv_comp_projection (𝒰.1.subnerve_rel_le A)
    (𝒰.1.smithHypotheses_nerve hG hg) M n
  refine (ι_orbitTripleProjection_assoc hA M n 𝒰 (orbitProjectionCohomology M n)).trans
    (Eq.trans ?_ (ι_smithSigmaOrbitCohomologyIso_inv_assoc hA M hG hg n 𝒰
      (smithCohomologyProjection G X hA .rel p g M (p - 1) n)).symm)
  refine (congrArg (_ ≫ ·) ((ι_regularOrbitCohomologyIso_hom_assoc M n 𝒰
    (orbitProjectionCohomology M n)).trans (ι_orbitProjectionCohomology M n 𝒰.1))).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·)
        (toSmithCohomology_smithCohomologyProjection hA (g := g) M (p - 1) n 𝒰.1).symm).trans
          (Category.assoc _ _ _).symm))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) P.symm).trans
    (Category.assoc _ _ _))

variable (hAc : IsClosed A)

/-- **(7.8), second square** (Bredon, (7.8), p. 143): `i^* ∘ π^* = (0, 1) ∘ r^*` from
`Ȟⁿ(X*, A*; M)` to `Ȟⁿ_τ(X, A; M) × Ȟⁿ(X^G, A^G; M)`, `r^*` the map to `Ȟⁿ(X^G, A^G; M)` of the
sequence of the triple and `i^*` the map of (7.5) for `ρ = σ`, `ρ̄ = τ = τ^{p-(p-1)}`. -/
theorem orbitTripleRestriction_comp_smithFixedInr (n : ℕ) :
    orbitTripleRestriction hA M hAc n ≫ smithFixedInr G X hA g M (p - (p - 1)) n =
      orbitProjectionCohomology M n ≫
        smithCohomologyFixedInclusion G X hA p g M hAc (p - (p - 1)) n := by
  rw [← cancel_epi (regularOrbitCohomologyIso G A M n).hom]
  refine colimit.hom_ext fun 𝒰 => ?_
  rw [ι_orbitTripleRestriction_assoc, ι_fixedPointsCohomologyIsoRegular_hom_assoc,
    ι_regularOrbitCohomologyIso_hom_assoc, ι_orbitProjectionCohomology_assoc]
  have : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
  have := 𝒰.1.isInvariant_subnerve .rel hA
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have e := smithCohomologyInclusion_toCohomology hA .rel p g M (p - (p - 1)) n 𝒰.1
    ((orbitProjectionDiagram G X M n).app 𝒰.1 |>.hom x)
  have e₂ : Smith.smithCohomologyInclusion M g (p - (p - 1)) n
      (((orbitProjectionDiagram G X M n).app 𝒰.1).hom x) =
        (0, (Smith.cohomologyMap (Smith.quotientFixedInclusion (K := 𝒰.1.nerve)
          (L := 𝒰.1.subnerve .rel A) (G := G) (ZMod p)) M n).hom x) :=
    Smith.smithCohomologyInclusion_quotient (K := 𝒰.1.nerve) (L := 𝒰.1.subnerve .rel A)
      (G := G) M n x
  rw [e₂] at e
  change ((0 : smithCohomology G X hA .rel p g (p - (p - 1)) M n),
      (fixedPointsCohomologyIso A M n hAc).hom.hom
        ((colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰.1).hom
          (((orbitTripleRestrictionDiagram G X hA M n).app 𝒰).hom x))) =
    (smithFixedProdEquiv G X hA p g M hAc (p - (p - 1)) n)
      ((smithCohomologyInclusion G X hA .rel p g M (p - (p - 1)) n).hom
        ((toCohomology .rel A M n 𝒰.1).hom
          (((orbitProjectionDiagram G X M n).app 𝒰.1).hom x)))
  rw [e, map_zero]
  rfl

/-- **(7.8), third square** (Bredon, (7.8), p. 143): `δ^* ∘ (0, 1) = (7.6)⁻¹ ∘ δ^*` from
`Ȟⁿ(X^G, A^G; M)` to `Ȟⁿ⁺¹_σ(X, A; M)`, the connecting maps of (7.5) for `ρ = σ` and of the
sequence of the triple. -/
theorem orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv (n : ℕ) :
    orbitTripleConnecting hA M hAc n ≫ (smithSigmaOrbitCohomologyIso hA M hG hg (n + 1)).inv =
      smithFixedInr G X hA g M (p - (p - 1)) n ≫
        smithCohomologyFixedConnecting G X hA p g M hAc hG hg (Smith.one_le_prime_sub_one p)
          le_rfl n := by
  rw [← cancel_epi (fixedPointsCohomologyIsoRegular A M hAc n).hom]
  refine colimit.hom_ext fun 𝒰 => ?_
  rw [ι_orbitTripleConnecting_assoc, ι_smithSigmaOrbitCohomologyIso_inv,
    ι_fixedPointsCohomologyIsoRegular_hom_assoc]
  have : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
  have := 𝒰.1.isInvariant_subnerve .rel hA
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => ?_
  have e := smithCohomologyConnecting_toSmithCohomology hA .rel p M hG hg
    (Smith.one_le_prime_sub_one p) le_rfl n 𝒰.1 0 y
  rw [map_zero] at e
  refine Eq.trans ?_ (Eq.trans (e.trans (congrArg
    (toSmithCohomology hA .rel p g (p - 1) M (n + 1) 𝒰.1).hom
    (Smith.smithCohomologyConnecting_zero_fixed (K := 𝒰.1.nerve) (L := 𝒰.1.subnerve .rel A)
      (𝒰.1.subnerve_rel_le A) (𝒰.1.smithHypotheses_nerve hG hg) M n y))).symm ?_)
  · rfl
  · change _ = (smithCohomologyConnecting G X hA .rel p g M hG hg (Smith.one_le_prime_sub_one p)
      le_rfl n).hom ((smithFixedProdEquiv G X hA p g M hAc (p - (p - 1)) n).symm
        (0, (fixedPointsCohomologyIso A M n hAc).hom.hom
          ((colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰.1).hom y)))
    exact congrArg (smithCohomologyConnecting G X hA .rel p g M hG hg
      (Smith.one_le_prime_sub_one p) le_rfl n).hom (Prod.ext rfl
        ((fixedPointsCohomologyIso A M n hAc).toLinearEquiv.symm_apply_apply
          ((colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰.1).hom y)).symm)

end Ladder

end Cech

end TopComb
