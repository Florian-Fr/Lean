module

public import TopComb.SerreSecondPage.Coefficients
public import TopComb.SerreSecondPageNatural.FiberMaps
public import TopComb.SerreSecondPageNatural.PageMaps

/-!
# Naturality of the second page for discrete groups

For a discrete group `G`, a `G`-space `X` and an invariant subset `A` let `E_r^{p,q}(X, A)` be the
spectral sequence of the Borel pair `(X_G, A_G)` over the skeleta of `BG`. The isomorphism
`E₂^{p,q}(X, A) ≅ Hᵖ(G; H^q(X, A; k))` which maps the element represented by a relative cochain `x`
to the class of the cocycle of the values of `x` on the simplices of Milnor's space `EG` is
`TopComb.secondPageEquiv`.

A `G`-map of pairs `f : (X, A) → (Y, B)` induces a morphism `E_r(Y, B) → E_r(X, A)` of spectral
sequences (`TopComb.serreMap`) and a homomorphism `f^* : H^q(Y, B; k) → H^q(X, A; k)` of
representations of `G` (`TopComb.pairRepMap`). On the second pages the morphism corresponds to the
homomorphism induced by `f^*` in each of the following descriptions.

* `TopComb.secondPageEquiv_naturality`: the cohomology `Hᵖ(G; H^q(X, A; k))` of the group;
* `TopComb.localSecondPageEquiv_naturality`: the cohomology `Hᵖ(BG; H^q(X, A; k))` of `BG` with
  local coefficients;
* `TopComb.trivialSecondPageEquiv_naturality`: the singular cohomology `Hᵖ(BG; H^q(X, A; k))`, if
  `G` acts trivially on the cohomology of both pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TauCeti HomologicalComplex

namespace TopComb

attribute [local instance] universalGSpaceVertexOrder

/-! ### Maps of coefficients for the equivariant cochains -/

section Coefficients

variable {k G : Type} [CommRing k] [Group G] {M N : Rep.{0} k G} (η : M ⟶ N)

/-- The composition of the equivariant functions on the simplices of `EG` with a homomorphism of
representations. -/
def equivariantCochainsMap (n : ℕ) : equivariantCochains M n →ₗ[k] equivariantCochains N n where
  toFun a := ⟨fun c ↦ η.hom (a.1 c), fun g c ↦
    (congrArg η.hom (a.2 g c)).trans (Rep.hom_comm_apply _ _ _)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

theorem equivariantCochainsMap_apply {n : ℕ} (a : equivariantCochains M n)
    (c : UniversalCell G n) : (equivariantCochainsMap η n a).1 c = η.hom (a.1 c) := rfl

theorem equivariantCoboundary_equivariantCochainsMap {n : ℕ} (a : equivariantCochains M n) :
    equivariantCoboundary N n (equivariantCochainsMap η n a) =
      equivariantCochainsMap η (n + 1) (equivariantCoboundary M n a) := by
  refine Subtype.ext (funext fun c ↦ ?_)
  rw [equivariantCochainsMap_apply, equivariantCoboundary_apply, equivariantCoboundary_apply,
    map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    ((map_smul η.hom _ _).trans (congrArg _ (equivariantCochainsMap_apply η a _).symm)).symm

/-- The map of the complexes of the equivariant cochains induced by a homomorphism of
representations. -/
def equivariantCochainComplexMap :
    equivariantCochainComplex M ⟶ equivariantCochainComplex N where
  f n := ModuleCat.ofHom (equivariantCochainsMap η n)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    rw [equivariantCochainComplex_d, equivariantCochainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun a ↦
      equivariantCoboundary_equivariantCochainsMap η a)

/-- **The cohomology of the equivariant cochains is the cohomology of the group, naturally in the
coefficients.** -/
theorem equivariantCohomologyIso_hom_naturality (n : ℕ) :
    homologyMap (equivariantCochainComplexMap η) n ≫ (equivariantCohomologyIso N n).hom =
      (equivariantCohomologyIso M n).hom ≫ groupCohomology.map (MonoidHom.id G) η n := by
  have h₁ : (resolutionCochainsIso M).hom ≫ equivariantCochainComplexMap η =
      (universalGSpaceResolution k G).complex.linearYonedaObjMap k η ≫
        (resolutionCochainsIso N).hom := by
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    have h := (universalGSpaceResolution k G).complex.linearYonedaObjMap_f_hom_apply k η i φ
    refine Subtype.ext (funext fun c ↦ ?_)
    exact congrArg (fun ψ : Rep.ofMulAction k G (UniversalCell G i) ⟶ N ↦
      ψ.hom (MonoidAlgebra.single c 1)) h.symm
  have h₂ := TauCeti.Rep.groupCohomologyIso_inv_naturality η (universalGSpaceResolution k G) n
  have h₄ : homologyMap (equivariantCochainComplexMap η) n ≫
      homologyMap (resolutionCochainsIso N).inv n = homologyMap (resolutionCochainsIso M).inv n ≫
        homologyMap ((universalGSpaceResolution k G).complex.linearYonedaObjMap k η) n := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (homologyMap · n) ((Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).2 h₁)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end Coefficients

/-! ### The second page for one pair -/

section Pair

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) (k : Type) [CommRing k]

/-- The element of `E_r^{p,q}` represented by a relative cochain of the Borel pair. -/
abbrev serrePageClass (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) :
    (SerrePages.borelTower A k).pageCochains r p (q + p) →ₗ[k]
      ((SerrePages.borelTower A k).spectralSequence.page r hr).X ((p : ℤ), (q : ℤ)) :=
  (SerrePages.borelTower A k).pageClass r hr p q (q + p) (by push_cast; ring)

theorem exists_equiv_serrePageClass (p q : ℕ) :
    ∃ e : ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (equivariantCochainComplex (pairRep A k q)).homology p,
      ∀ x, e (serrePageClass A k 2 one_le_two p q x) = secondPageValue A k p q x :=
  exists_linearEquiv_of_ker_eq _ _ (RestrictionTower.surjective_pageClass _ _ _ _ _ _ _)
    (surjective_secondPageValue p q) fun x ↦
      (RestrictionTower.pageClass_eq_zero_iff ..).trans (secondPageValue_eq_zero_iff p q x).symm

/-- **The second page** `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A; k))`: the isomorphism that maps the element
represented by a relative cochain `x` to the class of the values of `x` on the simplices of `EG`. -/
def secondPageEquiv (p q : ℕ) :
    ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      groupCohomology (pairRep A k q) p :=
  (exists_equiv_serrePageClass A k p q).choose ≪≫ₗ
    (equivariantCohomologyIso (pairRep A k q) p).toLinearEquiv

/-- The isomorphism `TopComb.secondPageEquiv` on representatives. -/
theorem secondPageEquiv_serrePageClass (p q : ℕ) (x) :
    secondPageEquiv A k p q (serrePageClass A k 2 one_le_two p q x) =
      (equivariantCohomologyIso (pairRep A k q) p).hom (secondPageValue A k p q x) :=
  congrArg (equivariantCohomologyIso (pairRep A k q) p).hom
    ((exists_equiv_serrePageClass A k p q).choose_spec x)

/-- **The second page with local coefficients**: the isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`.
-/
def localSecondPageEquiv (p q : ℕ) :
    ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (cohomologySystem A k q).cohomology p :=
  secondPageEquiv A k p q ≪≫ₗ (cohomologySystemIso A k p q).symm.toLinearEquiv

variable {A k} in
/-- **The second page for trivial action**: the isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with
singular cohomology, if `G` acts trivially on `H^q(X, A; k)`. -/
def trivialSecondPageEquiv (p : ℕ) {q : ℕ} (h : ∀ g u, pairRepresentation A k q g u = u) :
    ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p :=
  secondPageEquiv A k p q ≪≫ₗ (groupCohomologyPairRepIso p h ≪≫
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G
      (pairCohomology A k q) p).symm).toLinearEquiv

end Pair

/-! ### Naturality -/

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  {A : SubMulAction G X} {B : SubMulAction G Y} (f : EquivariantMap G X Y)
  (hf : ∀ x ∈ A, f x ∈ B) {k : Type} [CommRing k]

theorem smulPairMap_fiberInducedMap (g : G) :
    smulPairMap A g ≫ fiberInducedMap A B f hf = fiberInducedMap A B f hf ≫ smulPairMap B g :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    let x' : X := x
    refine (congrArg (TopPair.Hom.fst (fiberInducedMap A B f hf))
      (smulPairMap_fst_apply (F := X) A g x')).trans ?_
    refine (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom f.toContinuousMap) hf (g • x')).trans ?_
    refine Eq.trans ?_ (congrArg (TopPair.Hom.fst (smulPairMap B g))
      (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom f.toContinuousMap) hf x')).symm
    exact (f.map_smul' g x').trans (smulPairMap_fst_apply (F := Y) B g (f x')).symm)

variable (k) in
/-- **The homomorphism of the coefficients** `f^* : H^q(Y, B; k) → H^q(X, A; k)` as a homomorphism
of representations of `G`. -/
def pairRepMap (q : ℕ) : pairRep B k q ⟶ pairRep A k q :=
  Rep.ofHom
    { toLinearMap := (pairCohomologyMap f hf q).hom
      isIntertwining' g := by
        refine LinearMap.ext fun u ↦ ?_
        change pairCohomologyMap f hf q (TopPair.singularCohomologyMap (smulPairMap B g⁻¹) q u) =
          TopPair.singularCohomologyMap (smulPairMap A g⁻¹) q (pairCohomologyMap f hf q u)
        rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
          smulPairMap_fiberInducedMap] }

theorem pairRepMap_apply (q : ℕ) (u : pairCohomology B k q) :
    (pairRepMap f hf k q).hom u = pairCohomologyMap f hf q u := rfl

variable (k) in
/-- **The morphism of spectral sequences** `E_r(Y, B) → E_r(X, A)` of a `G`-map of pairs
`(X, A) → (Y, B)`. -/
def serreMap : (SerrePages.borelTower B k).spectralSequence ⟶
    (SerrePages.borelTower A k).spectralSequence :=
  RestrictionTower.spectralSequenceMap (borelCochainsMap f hf k)
    (res_borelCochainsMap_eq_zero f hf)

/-- The restriction of a cochain which represents an element of a page. -/
def serrePull (r p : ℤ) (n : ℕ) (x : (SerrePages.borelTower B k).pageCochains r p n) :
    (SerrePages.borelTower A k).pageCochains r p n :=
  ⟨(borelCochainsMap f hf k).f n x.1, RestrictionTower.map_mem_pageCochains r p n _
    (res_borelCochainsMap_eq_zero f hf) x.2⟩

/-- The morphism of spectral sequences maps the element represented by `x` to the element
represented by `f^* x`. -/
theorem serreMap_serrePageClass (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (x : (SerrePages.borelTower B k).pageCochains r p (q + p)) :
    ((serreMap f hf k).hom r hr).f ((p : ℤ), (q : ℤ)) (serrePageClass B k r hr p q x) =
      serrePageClass A k r hr p q (serrePull f hf r p (q + p) x) :=
  RestrictionTower.spectralSequenceMap_pageClass ..

/-- The values on the simplices of `EG` of the restriction of a cochain along `f`. -/
theorem firstPageValue_serrePull (p q : ℕ)
    (x : (SerrePages.borelTower B k).pageCochains 1 p (q + p)) :
    firstPageValue A k p q (serrePull f hf 1 p (q + p) x) =
      equivariantCochainsMap (pairRepMap f hf k q) p (firstPageValue B k p q x) :=
  Subtype.ext (funext fun c ↦ cellValue_borelCochainsMap f hf p q x.1 x.2.1 _ c)

theorem secondPageValue_serrePull (p q : ℕ)
    (x : (SerrePages.borelTower B k).pageCochains 2 p (q + p)) :
    secondPageValue A k p q (serrePull f hf 2 p (q + p) x) =
      homologyMap (equivariantCochainComplexMap (pairRepMap f hf k q)) p
        (secondPageValue B k p q x) := by
  refine Eq.trans ?_ (homologyMap_kerClass _ _ _).symm
  exact kerClass_congr (firstPageValue_serrePull f hf p q ⟨x.1, mem_pageCochains_one x.2⟩) _

/-- **Naturality of the second page.** For a `G`-map of pairs `f : (X, A) → (Y, B)` the map
`E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(G; H^q(Y, B; k)) → Hᵖ(G; H^q(X, A; k))` induced by the homomorphism `f^*` of the
coefficients. -/
theorem secondPageEquiv_naturality (p q : ℕ)
    (u : ((SerrePages.borelTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    secondPageEquiv A k p q (((serreMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      groupCohomology.map (MonoidHom.id G) (pairRepMap f hf k q) p
        (secondPageEquiv B k p q u) := by
  obtain ⟨x, rfl⟩ := (SerrePages.borelTower B k).surjective_pageClass 2 one_le_two p q (q + p)
    (by push_cast; ring) u
  refine (congrArg _ (serreMap_serrePageClass f hf 2 one_le_two p q x)).trans ?_
  rw [secondPageEquiv_serrePageClass, secondPageValue_serrePull, secondPageEquiv_serrePageClass]
  exact ConcreteCategory.congr_hom
    (equivariantCohomologyIso_hom_naturality (pairRepMap f hf k q) p) (secondPageValue B k p q x)

variable (k) in
/-- The morphism of the systems of local coefficients `H^q(Y, B; k) → H^q(X, A; k)` on `BG`. -/
def cohomologySystemMap (q : ℕ) : cohomologySystem B k q ⟶ cohomologySystem A k q :=
  IsQuotientCoveringMap.associatedLocalSystemMap (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k (pairRepMap f hf k q)

/-- **Naturality of the second page with local coefficients.** The map
`E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the morphism `f^*` of the systems of local
coefficients. -/
theorem localSecondPageEquiv_naturality (p q : ℕ)
    (u : ((SerrePages.borelTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    localSecondPageEquiv A k p q (((serreMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      LocalCoefficientSystem.cohomologyCoefficientMap (cohomologySystemMap f hf k q) p
        (localSecondPageEquiv B k p q u) := by
  refine (congrArg (cohomologySystemIso A k p q).inv
    (secondPageEquiv_naturality f hf p q u)).trans ?_
  exact ConcreteCategory.congr_hom
    (IsQuotientCoveringMap.cohomologyIsoGroupCohomology_inv_naturality
    (E := TopCat.of (universalGSpace G)) (p := TopCat.ofHom
      ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k (pairRepMap f hf k q) p)
      (secondPageEquiv B k p q u)

/-! ### Trivial action -/

theorem iso_inv_apply_of_hom_comp {M N S T : ModuleCat.{0} k} {i : M ≅ S} {j : N ≅ T}
    {H : M ⟶ N} {g : S ⟶ T} (h : H ≫ j.hom = i.hom ≫ g) (a : S) :
    j.inv (g a) = H (i.inv a) := by
  have h' : i.inv ≫ H = g ≫ j.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (ConcreteCategory.congr_hom h' a).symm

theorem eqToHom_repOf_apply {V : Type} [AddCommGroup V] [Module k V]
    {ρ σ : Representation k G V} (h : ρ = σ) (v : V) :
    (eqToHom (congrArg Rep.of h)).hom v = v := by
  subst h
  rfl

theorem eqToHom_groupCohomology_naturality {M M' N N' : Rep.{0} k G} (hM : M = M') (hN : N = N')
    (η : M ⟶ N) (η' : M' ⟶ N') (h : η ≫ eqToHom hN = eqToHom hM ≫ η') (p : ℕ) :
    groupCohomology.map (MonoidHom.id G) η p ≫
        eqToHom (congrArg (groupCohomology · p) hN) =
      eqToHom (congrArg (groupCohomology · p) hM) ≫
        groupCohomology.map (MonoidHom.id G) η' p := by
  subst hM hN
  obtain rfl : η = η' := by simpa using h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem groupCohomologyPairRepIso_naturality (p : ℕ) {q : ℕ}
    (hA : ∀ g u, pairRepresentation A k q g u = u) (hB : ∀ g u, pairRepresentation B k q g u = u) :
    groupCohomology.map (MonoidHom.id G) (pairRepMap f hf k q) p ≫
        (groupCohomologyPairRepIso p hA).hom =
      (groupCohomologyPairRepIso p hB).hom ≫ groupCohomology.map (MonoidHom.id G)
        ((Rep.trivialFunctor k G).map (ModuleCat.ofHom (pairCohomologyMap f hf q).hom)) p := by
  refine eqToHom_groupCohomology_naturality (pairRep_eq_trivial hB) (pairRep_eq_trivial hA) _ _ ?_ p
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun u ↦ ?_))
  refine (eqToHom_repOf_apply (MonoidHom.ext fun g ↦ LinearMap.ext (hA g)) _).trans ?_
  have h' : (eqToHom (pairRep_eq_trivial hB)).hom u = u :=
    eqToHom_repOf_apply (MonoidHom.ext fun g ↦ LinearMap.ext (hB g)) u
  exact congrArg (pairCohomologyMap f hf q) h'.symm

/-- **Naturality of the second page for trivial action.** If `G` acts trivially on `H^q(X, A; k)`
and on `H^q(Y, B; k)`, the map `E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` of singular cohomology groups induced by the
homomorphism `f^*` of the coefficients. -/
theorem trivialSecondPageEquiv_naturality (p : ℕ) {q : ℕ}
    (hA : ∀ g u, pairRepresentation A k q g u = u) (hB : ∀ g u, pairRepresentation B k q g u = u)
    (u : ((SerrePages.borelTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    trivialSecondPageEquiv p hA (((serreMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      homologyMap (((singularChains k).obj (TopCat.of (classifyingSpace G))).linearYonedaObjMap k
        (ModuleCat.ofHom (pairCohomologyMap f hf q).hom)) p (trivialSecondPageEquiv p hB u) := by
  have h₁ := groupCohomologyPairRepIso_naturality f hf p hA hB
  have h₂ := classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k G
    (pairCohomologyMap f hf q).hom p
  refine (congrArg (fun v ↦ (classifyingSpaceSingularCohomologyIsoGroupCohomology k G
    (pairCohomology A k q) p).inv ((groupCohomologyPairRepIso p hA).hom v))
    (secondPageEquiv_naturality f hf p q u)).trans ?_
  refine (congrArg (classifyingSpaceSingularCohomologyIsoGroupCohomology k G
    (pairCohomology A k q) p).inv
      (ConcreteCategory.congr_hom h₁ (secondPageEquiv B k p q u))).trans ?_
  exact iso_inv_apply_of_hom_comp h₂ _

end TopComb
