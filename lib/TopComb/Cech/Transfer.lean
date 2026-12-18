module

public import TopComb.Cech.OrbitCohomology
public import TopComb.Smith.TransferNaturality

@[expose] public section

/-!
# The transfer in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, Section III.7, (7.1) and Theorem III.7.2
(pp. 141–142). Let `G` be a finite group acting on a paracompact Hausdorff space `X`, `A ⊆ X`
invariant, `X* = X/G`, `A* = π(A)` and `π : X → X*` the orbit map.

* `Cech.GCovering.nerveTransfer`: the transfer `μ^* : Hⁿ(K(𝒰), K(𝒰|A)) → Hⁿ(K(𝒰)/G, K(𝒰|A)/G)`
  of a regular `G`-covering `𝒰` (`Smith.transferCohomology`); it commutes with the maps of
  equivariant refinement projections
  (`Cech.GCovering.IsProjection.cohomologyMap_comp_nerveTransfer`, p. 141).
* `Cech.transferNatTrans`: these transfers as a natural transformation over the regular
  `G`-coverings, from the diagram of `Hⁿ(K(𝒰), K(𝒰|A); M)` to that of
  `Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)`.
* `Cech.transferCohomology`: the Čech transfer `μ^* : Ȟⁿ(X, A; M) → Ȟⁿ(X*, A*; M)`, the colimit,
  read through `Ȟⁿ(X, A; M) = lim→ Hⁿ(K(𝒰), K(𝒰|A); M)` (Theorem III.6.1, regular `G`-coverings
  are cofinal) and `Ȟⁿ(X*, A*; M) = lim→ Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)` (Proposition III.6.2,
  `Cech.orbitCohomologyIso`).
* `Cech.quotientProjCohomologyMap`: `π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)`;
  `Cech.smulCohomologyMap`: `g^* : Ȟⁿ(X, A; M) → Ȟⁿ(X, A; M)` of `x ↦ g x`; both are
  `Cech.cohomologyMap` of the maps of spaces, and on the nerves they are the maps of the orbit map
  and of `g` (`Cech.ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap`,
  `Cech.ι_regularCohomologyIso_hom_smulCohomologyMap`).
* **(7.1)** in cohomology: `μ^* π^* = |G|` on `Ȟ(X*, A*)` and `π^* μ^* = ∑_g g^*` on `Ȟ(X, A)`
  (`Cech.quotientProjCohomologyMap_comp_transferCohomology`,
  `Cech.transferCohomology_comp_quotientProjCohomologyMap`).
* `Cech.cohomologyRep`: the action of `G` on `Ȟⁿ(X, A; M)`, `g ↦ (g⁻¹)^*`.
* **Theorem III.7.2** in cohomology: for a field `k` in which `|G|` is invertible, `π^*` maps
  `Ȟⁿ(X*, A*; k)` isomorphically onto the invariants, `μ^*` restricted to the invariants is an
  isomorphism, and `ker μ^* = ker ∑_g g^*` (`Cech.bijective_quotientProjCohomologyMap_invariants`,
  `Cech.bijective_transferCohomology_invariants`,
  `Cech.ker_transferCohomology_eq_ker_sum_smulCohomologyMap`). The book derives Theorem 7.2
  from Theorem 2.4 on the nerves; here it follows from (7.1) as Theorem 2.4 follows from (2.2).

The coefficients are `M : ModuleCat.{max u v} R` for `X : Type u`, as for `Cech.cohomology`. The
book's `A` is closed; the constructions use only that `A` is invariant.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Pointwise

namespace TopComb.Cech

universe u v

open GCovering

section Nerve

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} {R : Type v} [CommRing R]

namespace GCovering

/-- **The transfer of a regular `G`-covering** (Bredon, p. 141, in the dual form of p. 121):
`μ^* : Hⁿ(K(𝒰), K(𝒰|A); M) → Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)` for a regular `G`-covering `𝒰` and an
invariant set `A`. -/
def nerveTransfer (𝒰 : GCovering G X) (h𝒰 : 𝒰.IsRegular) (hA : ∀ g : G, g • A ⊆ A)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M n ⟶
      Smith.relCohomology (𝒰.nerve.quotient G) (Smith.preQuotient G (𝒰.subnerve .rel A)) R M n :=
  haveI : Smith.IsRegularAction 𝒰.nerve G := h𝒰
  haveI := isInvariant_nerveRel (𝒰 := 𝒰) hA
  Smith.transferCohomology G M (𝒰.nerveRel_le A) n

/-- **Naturality of the transfer of the nerves** (Bredon, p. 141): for regular `G`-coverings
`𝒱`, `𝒰` and an equivariant refinement projection `p : 𝒱 → 𝒰`, `p^* ≫ μ^*_𝒱 = μ^*_𝒰 ≫ p̄^*`. -/
theorem IsProjection.cohomologyMap_comp_nerveTransfer {𝒱 𝒰 : GCovering G X}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjection 𝒱 𝒰 p) (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (h𝒱 : 𝒱.IsRegular) (h𝒰 : 𝒰.IsRegular) (hA : ∀ g : G, g • A ⊆ A)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    hp.cohomologyMap .rel A M n ≫ 𝒱.nerveTransfer h𝒱 hA M n =
      𝒰.nerveTransfer h𝒰 hA M n ≫
        hp.quotientCohomologyMap hpe (fun _ hs => hp.image_mem_nerveRel hs) M n := by
  have : Smith.IsRegularAction 𝒱.nerve G := h𝒱
  have : Smith.IsRegularAction 𝒰.nerve G := h𝒰
  have := isInvariant_nerveRel (𝒰 := 𝒱) hA
  have := isInvariant_nerveRel (𝒰 := 𝒰) hA
  exact Smith.transferCohomology_naturality (L := 𝒱.nerveRel A) (L' := 𝒰.nerveRel A)
    hp.simplicialMap hpe (fun _ hs => hp.image_mem_nerveRel hs) (𝒱.nerveRel_le A)
    (𝒰.nerveRel_le A) M n

end GCovering

variable (hA : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The transfer as a natural transformation** (Bredon, p. 141): over the regular
`G`-coverings, from `𝒰 ↦ Hⁿ(K(𝒰), K(𝒰|A); M)` to `𝒰 ↦ Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)`. -/
def transferNatTrans :
    regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n ⟶
      regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n where
  app 𝒰 := 𝒰.1.nerveTransfer 𝒰.2 hA M n
  naturality {𝒰 𝒱} h := by
    have hp := Refines.isProjection_projection (leOfHom ((regularFunctor G X).map h))
    have hpe := Refines.projection_smul (leOfHom ((regularFunctor G X).map h))
    rw [Functor.comp_map, Functor.comp_map, cohomologyDiagram_map _ hp,
      quotientDiagram_map _ hp hpe]
    exact IsProjection.cohomologyMap_comp_nerveTransfer hp hpe 𝒱.2 𝒰.2 hA M n

@[reassoc (attr := simp)]
theorem ι_colimMap_transferNatTrans (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
        colimMap (transferNatTrans hA M n) =
      𝒰.1.nerveTransfer 𝒰.2 hA M n ≫
        colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 :=
  ι_colimMap _ _

end Nerve

section Spaces

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Set X} {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Equal maps induce equal maps** on Čech cohomology. -/
theorem cohomologyMap_congr {H : Type*} [Group H] {Y Z : Type u} [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction H Y] [MulAction H Z] {k : NerveKind} {B : Set Y}
    {C : Set Z} {f f' : Y → Z} (h : f = f') (hf : Continuous f)
    (hfe : ∀ (c : H) y, f (c • y) = c • f y) (hBC : B ⊆ f ⁻¹' C) (hf' : Continuous f')
    (hfe' : ∀ (c : H) y, f' (c • y) = c • f' y) (hBC' : B ⊆ f' ⁻¹' C) :
    cohomologyMap k M n hf hfe hBC = cohomologyMap k M n hf' hfe' hBC' := by
  subst h
  rfl

variable (G A) in
/-- **The map `π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)` of the orbit map** `π : X → X* = X/G`,
`A* = π(A)` (Bredon, p. 142). -/
def quotientProjCohomologyMap :
    cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n ⟶ cohomology PUnit.{1} X A M n :=
  cohomologyMap (G := PUnit.{1}) .rel M n continuous_quotient_mk' (fun _ _ => rfl)
    (subset_preimage_image _ A)

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- An invariant set is mapped into itself by `x ↦ g x`. -/
theorem subset_preimage_smul (hA : ∀ g : G, g • A ⊆ A) (g : G) :
    A ⊆ (fun x : X => g • x) ⁻¹' A :=
  fun _ hx => hA g (smul_mem_smul_set hx)

/-- **The map `g^* : Ȟⁿ(X, A; M) → Ȟⁿ(X, A; M)` of `x ↦ g x`** for an invariant set `A`
(Bredon, p. 142). -/
def smulCohomologyMap (hA : ∀ g : G, g • A ⊆ A) (g : G) :
    cohomology PUnit.{1} X A M n ⟶ cohomology PUnit.{1} X A M n :=
  cohomologyMap (G := PUnit.{1}) (f := fun x : X => g • x) .rel M n (continuous_const_smul g)
    (fun _ _ => rfl) (subset_preimage_smul hA g)

variable (hA : ∀ g : G, g • A ⊆ A)

/-- `1^* = 1`. -/
theorem smulCohomologyMap_one : smulCohomologyMap M n hA 1 = 𝟙 _ :=
  (cohomologyMap_congr (H := PUnit.{1}) M n (funext fun x => one_smul G x) _ _ _ continuous_id
    (fun _ _ => rfl) fun _ hx => hx).trans (cohomologyMap_id _ _ _)

/-- `(g h)^* = g^* ≫ h^*`. -/
theorem smulCohomologyMap_mul (g h : G) :
    smulCohomologyMap M n hA (g * h) = smulCohomologyMap M n hA g ≫ smulCohomologyMap M n hA h :=
  (cohomologyMap_congr (H := PUnit.{1}) M n (funext fun x => mul_smul g h x) _ _ _
    ((continuous_const_smul g).comp (continuous_const_smul h)) (fun _ _ => rfl)
    fun _ hx => hA g (smul_mem_smul_set (hA h (smul_mem_smul_set hx)))).trans
    (cohomologyMap_comp (G := PUnit.{1}) _ _ _ _ _ _ _ _ _)

/-- `π^* ≫ g^* = π^*`, since `π ∘ g = π`. -/
theorem quotientProjCohomologyMap_comp_smulCohomologyMap (g : G) :
    quotientProjCohomologyMap G A M n ≫ smulCohomologyMap M n hA g =
      quotientProjCohomologyMap G A M n := by
  have hAg := subset_preimage_smul hA g
  have h := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := fun x : X => g • x) (g := Quotient.mk (MulAction.orbitRel G X))
    (continuous_const_smul g) (fun _ _ => rfl) continuous_quotient_mk' (fun _ _ => rfl)
    (continuous_quotient_mk'.comp (continuous_const_smul g)) (fun _ _ => rfl) hAg
    (subset_preimage_image _ A) (hAg.trans (preimage_mono (subset_preimage_image _ A)))
  refine h.symm.trans (cohomologyMap_congr (H := PUnit.{1}) M n
    (funext fun x => Quotient.sound (MulAction.mem_orbit x g)) _ _ _ _ _ _)

/-- **The action of `G` on `Ȟⁿ(X, A; M)`** (Bredon, p. 142): `g` acts by `(g⁻¹)^*`, so that this
is a representation; its invariants are the classes fixed by every `g^*`. -/
def cohomologyRep : Representation R G (cohomology PUnit.{1} X A M n) where
  toFun g := (smulCohomologyMap M n hA g⁻¹).hom
  map_one' := by
    rw [inv_one, smulCohomologyMap_one, ModuleCat.hom_id]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, smulCohomologyMap_mul, ModuleCat.hom_comp]
    rfl

theorem cohomologyRep_apply (g : G) (x : cohomology PUnit.{1} X A M n) :
    cohomologyRep M n hA g x = (smulCohomologyMap M n hA g⁻¹).hom x :=
  rfl

/-- A class is invariant if and only if it is fixed by every `g^*`. -/
theorem mem_cohomologyRep_invariants_iff (x : cohomology PUnit.{1} X A M n) :
    x ∈ (cohomologyRep M n hA).invariants ↔ ∀ g : G, (smulCohomologyMap M n hA g).hom x = x := by
  refine ⟨fun hx g => ?_, fun hx g => hx g⁻¹⟩
  have := hx g⁻¹
  rwa [cohomologyRep_apply, inv_inv] at this

/-- `π^*` takes values in the invariants. -/
theorem quotientProjCohomologyMap_mem_invariants
    (y : cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' A) M n) :
    (quotientProjCohomologyMap G A M n).hom y ∈ (cohomologyRep M n hA).invariants :=
  (mem_cohomologyRep_invariants_iff M n hA _).mpr fun g => by
    rw [← ModuleCat.comp_apply, quotientProjCohomologyMap_comp_smulCohomologyMap]

end Spaces

section Identification

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Set X} {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`π^*` on the nerves**: for a `G`-covering `𝒰`, `π^*` on the image of
`Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)` is the map of the orbit map `K(𝒰) → K(𝒰)/G` followed by the map from
`Hⁿ(K(𝒰), K(𝒰|A); M)`. -/
@[reassoc]
theorem ι_orbitCohomologyIso_hom_quotientProjCohomologyMap [Finite G] [ParacompactSpace X]
    [T2Space X] (𝒰 : GCovering G X) :
    colimit.ι (orbitCohomologyDiagram G X A M n) 𝒰 ≫ (orbitCohomologyIso A M n).hom ≫
        quotientProjCohomologyMap G A M n =
      Smith.cohomologyMap (Smith.quotientChainComplexMap (K := 𝒰.nerve)
          (L := 𝒰.subnerve .rel A) (G := G) R) M n ≫
        toCohomology .rel A M n 𝒰 ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom := by
  have hq : IsProjectionAlong (Quotient.mk (MulAction.orbitRel G X)) 𝒰.toCovering
      𝒰.orbitCovering fun V => 𝒰.orbitVertex (Quotient.mk _ (𝒰.ofToCoveringVertex V)) :=
    fun _ x hx => ⟨x, hx, rfl⟩
  have key : (orbitNerveCohomologyIso 𝒰 A M n).inv ≫
      hq.cohomologyMap .rel (subset_preimage_image _ A) M n =
      Smith.cohomologyMap (Smith.quotientChainComplexMap (K := 𝒰.nerve)
          (L := 𝒰.subnerve .rel A) (G := G) R) M n ≫
        𝒰.isProjection_ofToCoveringVertex.cohomologyMap .rel A M n := by
    rw [Iso.inv_comp_eq, orbitNerveCohomologyIso_hom]
    have e₁ := cohomologyMap_relChainComplexMap_comp (𝒰.nerve.quotientProjSimplicialMap G)
      (L₁ := 𝒰.subnerve .rel A) Smith.quotientProjSimplicialMap_mapsTo
      (isOrbitProjection_orbitVertex 𝒰).simplicialMap
      (fun _ ht => (isOrbitProjection_orbitVertex 𝒰).image_mem_nerveRel ht)
      ((isOrbitProjection_orbitVertex 𝒰).simplicialMap.comp (𝒰.nerve.quotientProjSimplicialMap G))
      (fun s hs => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact (isOrbitProjection_orbitVertex 𝒰).image_mem_nerveRel
          (Smith.quotientProjSimplicialMap_mapsTo hs))
      (fun _ => SimplicialMap.comp_apply _ _ _) M n
    have e₂ := cohomologyMap_relChainComplexMap_comp
      (f := 𝒰.isProjection_ofToCoveringVertex.simplicialMap)
      (L₁ := 𝒰.toCovering.subnerve .rel A)
      (hf := fun _ hs => 𝒰.isProjection_ofToCoveringVertex.image_mem_nerveRel hs)
      (g := (isOrbitProjection_orbitVertex 𝒰).simplicialMap.comp
        (𝒰.nerve.quotientProjSimplicialMap G))
      (hg := fun s hs => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact (isOrbitProjection_orbitVertex 𝒰).image_mem_nerveRel
          (Smith.quotientProjSimplicialMap_mapsTo hs))
      (h := hq.simplicialMap)
      (hh := fun _ hs => hq.image_mem_subnerve (subset_preimage_image _ A) hs)
      (hgf := fun _ => by rw [SimplicialMap.comp_apply, quotientProjSimplicialMap_apply]; rfl)
      (M := M) (n := n)
    exact e₂.symm.trans ((congrArg (· ≫ _) e₁.symm).trans (Category.assoc _ _ _))
  refine (ι_orbitCohomologyIso_hom_assoc A M n 𝒰 _).trans ((Category.assoc _ _ _).trans ?_)
  rw [quotientProjCohomologyMap, toCohomology_comp_cohomologyMap _ _ hq,
    toCohomology_cohomologyIsoCovering_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans (Category.assoc _ _ _))

/-- **`g^*` on the nerves**: for a `G`-covering `𝒰` and an invariant set `A`, `g^*` on the image
of `Hⁿ(K(𝒰), K(𝒰|A); M)` is the map of the simplicial map `g` of `K(𝒰)` followed by the map from
`Hⁿ(K(𝒰), K(𝒰|A); M)`. -/
@[reassoc]
theorem toCohomology_cohomologyIsoCovering_hom_smulCohomologyMap [Finite G] [ParacompactSpace X]
    [T2Space X] (hA : ∀ g : G, g • A ⊆ A) (𝒰 : GCovering G X) (g : G) :
    haveI := 𝒰.isInvariant_subnerve .rel hA
    toCohomology .rel A M n 𝒰 ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom ≫
        smulCohomologyMap M n hA g =
      Smith.cohomologyMap (Smith.relChainComplexSmul (K := 𝒰.nerve) (L := 𝒰.subnerve .rel A)
          R g) M n ≫
        toCohomology .rel A M n 𝒰 ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom := by
  have := 𝒰.isInvariant_subnerve .rel hA
  have := isInvariant_nerveRel (𝒰 := 𝒰) hA
  have hr : IsProjectionAlong (fun x : X => g • x) 𝒰.toCovering 𝒰.toCovering
      fun V => 𝒰.toCoveringVertex (g • 𝒰.ofToCoveringVertex V) :=
    fun _ _ hx => smul_mem_smul_set hx
  have hAg := subset_preimage_smul hA g
  rw [toCohomology_cohomologyIsoCovering_hom_assoc, smulCohomologyMap,
    toCohomology_comp_cohomologyMap _ _ hr, toCohomology_cohomologyIsoCovering_hom,
    ← Category.assoc, ← Category.assoc]
  congr 1
  have ho := 𝒰.isProjection_ofToCoveringVertex
  have e₁ := cohomologyMap_relChainComplexMap_comp hr.simplicialMap
    (L₁ := 𝒰.toCovering.subnerve .rel A) (fun _ hs => hr.image_mem_subnerve hAg hs)
    (ho.simplicialMap)
    (fun _ hs => ho.image_mem_nerveRel hs)
    ((𝒰.nerve.smulSimplicialMap g).comp (ho.simplicialMap))
    (fun s hs => by
      rw [SimplicialMap.coe_comp, ← Finset.image_image]
      exact Smith.smulSimplicialMap_mapsTo g
        (ho.image_mem_nerveRel hs))
    (fun _ => SimplicialMap.comp_apply _ _ _) M n
  have e₂ := cohomologyMap_relChainComplexMap_comp (ho.simplicialMap)
    (L₁ := 𝒰.toCovering.subnerve .rel A)
    (fun _ hs => ho.image_mem_nerveRel hs)
    (𝒰.nerve.smulSimplicialMap g) (Smith.smulSimplicialMap_mapsTo g)
    ((𝒰.nerve.smulSimplicialMap g).comp (ho.simplicialMap))
    (fun s hs => by
      rw [SimplicialMap.coe_comp, ← Finset.image_image]
      exact Smith.smulSimplicialMap_mapsTo g
        (ho.image_mem_nerveRel hs))
    (fun _ => SimplicialMap.comp_apply _ _ _) M n
  exact e₁.trans e₂.symm

end Identification

section Transfer

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X} {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

variable (G A) in
/-- **`Ȟⁿ(X, A; M)` from the regular `G`-coverings** (Bredon, p. 141): the colimit of
`Hⁿ(K(𝒰), K(𝒰|A); M)` over the regular `G`-coverings is the Čech cohomology of `(X, A)`
(Theorem III.6.1). -/
def regularCohomologyIso :
    colimit (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) ≅
      cohomology PUnit.{1} X A M n :=
  cohomologyIsoOfIsCofinal .rel A M n isCofinal_isRegular ≪≫ cohomologyIsoCovering .rel A M n

@[reassoc]
theorem ι_regularCohomologyIso_hom (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
        (regularCohomologyIso G A M n).hom =
      toCohomology .rel A M n 𝒰.1 ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom := by
  rw [regularCohomologyIso, Iso.trans_hom, ι_cohomologyIsoOfIsCofinal_hom_assoc]
  rfl

variable (G) in
/-- Two maps out of `Ȟⁿ(X, A; M)` agree if they agree on the cohomology of the nerves of the
regular `G`-coverings. -/
theorem regularCohomology_hom_ext {N : ModuleCat.{max u v} R}
    {φ ψ : cohomology PUnit.{1} X A M n ⟶ N}
    (h : ∀ 𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular},
      colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
          (regularCohomologyIso G A M n).hom ≫ φ =
        colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
          (regularCohomologyIso G A M n).hom ≫ ψ) : φ = ψ := by
  rw [← cancel_epi (regularCohomologyIso G A M n).hom]
  exact colimit.hom_ext h

/-- Two maps out of `Ȟⁿ(X*, A*; M)` agree if they agree on the cohomology of the orbit
complexes of the regular `G`-coverings. -/
theorem regularOrbitCohomology_hom_ext {N : ModuleCat.{max u v} R}
    {φ ψ : cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' A) M n ⟶ N}
    (h : ∀ 𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular},
      colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
          (regularOrbitCohomologyIso G A M n).hom ≫ φ =
        colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
          (regularOrbitCohomologyIso G A M n).hom ≫ ψ) : φ = ψ := by
  rw [← cancel_epi (regularOrbitCohomologyIso G A M n).hom]
  exact colimit.hom_ext h

/-- **`π^*` on the orbit complexes of the regular `G`-coverings**. -/
@[reassoc]
theorem ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap
    (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
        (regularOrbitCohomologyIso G A M n).hom ≫ quotientProjCohomologyMap G A M n =
      Smith.cohomologyMap (Smith.quotientChainComplexMap (K := 𝒰.1.nerve)
          (L := 𝒰.1.subnerve .rel A) (G := G) R) M n ≫
        colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
          (regularCohomologyIso G A M n).hom := by
  exact (ι_regularOrbitCohomologyIso_hom_assoc M n 𝒰 _).trans ((Category.assoc _ _ _).trans
    ((ι_orbitCohomologyIso_hom_quotientProjCohomologyMap M n 𝒰.1).trans
      (congrArg (_ ≫ ·) (ι_regularCohomologyIso_hom M n 𝒰).symm)))

/-- **`g^*` on the nerves of the regular `G`-coverings**. -/
@[reassoc]
theorem ι_regularCohomologyIso_hom_smulCohomologyMap (hA : ∀ g : G, g • A ⊆ A)
    (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) (g : G) :
    haveI := 𝒰.1.isInvariant_subnerve .rel hA
    colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
        (regularCohomologyIso G A M n).hom ≫ smulCohomologyMap M n hA g =
      Smith.cohomologyMap (Smith.relChainComplexSmul (K := 𝒰.1.nerve)
          (L := 𝒰.1.subnerve .rel A) R g) M n ≫
        colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
          (regularCohomologyIso G A M n).hom := by
  exact (ι_regularCohomologyIso_hom_assoc M n 𝒰 _).trans ((Category.assoc _ _ _).trans
    ((toCohomology_cohomologyIsoCovering_hom_smulCohomologyMap M n hA 𝒰.1 g).trans
      (congrArg (_ ≫ ·) (ι_regularCohomologyIso_hom M n 𝒰).symm)))

variable (hA : ∀ g : G, g • A ⊆ A)

/-- **The transfer in Čech cohomology** (Bredon, (7.1), p. 141, in the dual form of p. 142):
`μ^* : Ȟⁿ(X, A; M) → Ȟⁿ(X*, A*; M)`, `X* = X/G`, `A* = A/G`, the colimit of the transfers of the
nerves of the regular `G`-coverings. -/
def transferCohomology :
    cohomology PUnit.{1} X A M n ⟶
      cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' A) M n :=
  (regularCohomologyIso G A M n).inv ≫ colimMap (transferNatTrans hA M n) ≫
    (regularOrbitCohomologyIso G A M n).hom

/-- **The Čech transfer on the nerves**: on the image of `Hⁿ(K(𝒰), K(𝒰|A); M)` for a regular
`G`-covering `𝒰`, `μ^*` is the transfer of the nerve followed by the map from
`Hⁿ(K(𝒰)/G, K(𝒰|A)/G; M)`. -/
@[reassoc]
theorem ι_regularCohomologyIso_hom_transferCohomology
    (𝒰 : ↥{𝒰 : GCovering G X | 𝒰.IsRegular}) :
    colimit.ι (regularFunctor G X ⋙ cohomologyDiagram G X .rel A M n) 𝒰 ≫
        (regularCohomologyIso G A M n).hom ≫ transferCohomology M n hA =
      𝒰.1.nerveTransfer 𝒰.2 hA M n ≫
        colimit.ι (regularFunctor G X ⋙ orbitCohomologyDiagram G X A M n) 𝒰 ≫
          (regularOrbitCohomologyIso G A M n).hom := by
  rw [transferCohomology, Iso.hom_inv_id_assoc, ι_colimMap_transferNatTrans_assoc]
  exact Category.assoc _ _ _

/-- **(7.1), first part, in cohomology** (Bredon, p. 142): `μ^* π^* = |G|` on `Ȟⁿ(X*, A*; M)`. -/
theorem quotientProjCohomologyMap_comp_transferCohomology :
    quotientProjCohomologyMap G A M n ≫ transferCohomology M n hA = Fintype.card G • 𝟙 _ := by
  refine regularOrbitCohomology_hom_ext M n fun 𝒰 => ?_
  have : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
  have := isInvariant_nerveRel (𝒰 := 𝒰.1) hA
  have e₃ := Smith.quotientCohomologyMap_comp_transferCohomology (G := G) M (𝒰.1.nerveRel_le A) n
  refine (ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap_assoc M n 𝒰 _).trans
    ((congrArg (_ ≫ ·) (ι_regularCohomologyIso_hom_transferCohomology M n hA 𝒰)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₃).trans ?_)))
  refine (Preadditive.nsmul_comp _ _ _).trans ((congrArg (_ • ·) (Category.id_comp _)).trans ?_)
  rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.comp_nsmul]
  rfl

/-- **(7.1), second part, in cohomology** (Bredon, p. 142): `π^* μ^* = σ^* = ∑_g g^*` on
`Ȟⁿ(X, A; M)`. -/
theorem transferCohomology_comp_quotientProjCohomologyMap :
    transferCohomology M n hA ≫ quotientProjCohomologyMap G A M n =
      ∑ g : G, smulCohomologyMap M n hA g := by
  refine regularCohomology_hom_ext G M n fun 𝒰 => ?_
  have : Smith.IsRegularAction 𝒰.1.nerve G := 𝒰.2
  have := isInvariant_nerveRel (𝒰 := 𝒰.1) hA
  have e₃ := Smith.transferCohomology_comp_quotientCohomologyMap (G := G) M (𝒰.1.nerveRel_le A) n
  refine (ι_regularCohomologyIso_hom_transferCohomology_assoc M n hA 𝒰 _).trans
    ((congrArg (_ ≫ ·) (ι_regularOrbitCohomologyIso_hom_quotientProjCohomologyMap M n 𝒰)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₃).trans ?_)))
  refine (Preadditive.sum_comp _ _ _).trans ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun g _ =>
    (ι_regularCohomologyIso_hom_smulCohomologyMap M n hA 𝒰 g).symm

end Transfer

section Theorem

variable {G : Type*} [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X} {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ) (hA : ∀ g : G, g • A ⊆ A)

/-- `μ^* (π^* y) = |G| y`. -/
theorem transferCohomology_quotientProjCohomologyMap
    (y : cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' A) M n) :
    (transferCohomology M n hA).hom ((quotientProjCohomologyMap G A M n).hom y) =
      (Fintype.card G : R) • y := by
  have h := congrArg (fun f => f.hom y) (quotientProjCohomologyMap_comp_transferCohomology M n hA)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

/-- `π^* (μ^* x) = |G| x` for an invariant class `x`. -/
theorem quotientProjCohomologyMap_transferCohomology_of_mem_invariants
    {x : cohomology PUnit.{1} X A M n} (hx : x ∈ (cohomologyRep M n hA).invariants) :
    (quotientProjCohomologyMap G A M n).hom ((transferCohomology M n hA).hom x) =
      (Fintype.card G : R) • x := by
  have h := congrArg (fun f => f.hom x) (transferCohomology_comp_quotientProjCohomologyMap M n hA)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply] at h
  rw [h, Finset.sum_congr rfl fun g _ => (mem_cohomologyRep_invariants_iff M n hA x).mp hx g,
    Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

variable {M n}

/-- **Theorem III.7.2 in cohomology**, first part (Bredon, p. 142, with Theorem III.2.4): if
`|G|` is a unit of `R`, then `π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)^G` is an isomorphism. -/
theorem bijective_quotientProjCohomologyMap_invariants (hG : IsUnit (Fintype.card G : R)) :
    Function.Bijective ((quotientProjCohomologyMap G A M n).hom.codRestrict
      (cohomologyRep M n hA).invariants (quotientProjCohomologyMap_mem_invariants M n hA)) :=
  Smith.bijective_of_comp_eq_smul_of_isUnit hG _
    ((transferCohomology M n hA).hom ∘ₗ (cohomologyRep M n hA).invariants.subtype)
    (fun x => Subtype.ext <|
      quotientProjCohomologyMap_transferCohomology_of_mem_invariants M n hA x.2)
    (transferCohomology_quotientProjCohomologyMap M n hA)

/-- **Theorem III.7.2 in cohomology**, second part (Bredon, p. 142, with Theorem III.2.4): if
`|G|` is a unit of `R`, then `μ^*` restricted to the invariants, `Ȟⁿ(X, A; M)^G → Ȟⁿ(X*, A*; M)`,
is an isomorphism. -/
theorem bijective_transferCohomology_invariants (hG : IsUnit (Fintype.card G : R)) :
    Function.Bijective ((transferCohomology M n hA).hom ∘ₗ
      (cohomologyRep M n hA).invariants.subtype) :=
  Smith.bijective_of_comp_eq_smul_of_isUnit hG _
    ((quotientProjCohomologyMap G A M n).hom.codRestrict (cohomologyRep M n hA).invariants
      (quotientProjCohomologyMap_mem_invariants M n hA))
    (transferCohomology_quotientProjCohomologyMap M n hA)
    (fun x => Subtype.ext <|
      quotientProjCohomologyMap_transferCohomology_of_mem_invariants M n hA x.2)

include hA in
/-- If `|G|` is a unit of `R`, then `π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)` is injective. -/
theorem injective_quotientProjCohomologyMap (hG : IsUnit (Fintype.card G : R)) :
    Function.Injective (quotientProjCohomologyMap G A M n).hom := by
  intro y y' h
  have h' := congrArg (transferCohomology M n hA).hom h
  rw [transferCohomology_quotientProjCohomologyMap, transferCohomology_quotientProjCohomologyMap]
    at h'
  exact hG.smul_left_cancel.mp h'

/-- **Theorem III.7.2 in cohomology**, third part (Bredon, p. 142, with Theorem III.2.4): if
`|G|` is a unit of `R`, then the kernel of `μ^*` on `Ȟⁿ(X, A; M)` is the kernel of
`σ^* = ∑_g g^*`. -/
theorem ker_transferCohomology_eq_ker_sum_smulCohomologyMap (hG : IsUnit (Fintype.card G : R)) :
    LinearMap.ker (transferCohomology M n hA).hom =
      LinearMap.ker (∑ g : G, smulCohomologyMap M n hA g).hom := by
  rw [← transferCohomology_comp_quotientProjCohomologyMap, ModuleCat.hom_comp, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr (injective_quotientProjCohomologyMap hA hG), Submodule.comap_bot]

end Theorem

end TopComb.Cech
