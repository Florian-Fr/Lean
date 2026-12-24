module

public import TopComb.ProjectiveCohomologyBorel.ExcisivePageProducts

/-!
# Products on the second page for excisive pairs

Let `f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` be `G`-maps and let `B₁`, `B₂` be an excisive pair for
`A₃ ⊆ X₃` with `f₁ (B₁) ⊆ A₁` and `f₂ (B₂) ⊆ A₂`. The products of cochains define a product

`H^q(X₁, A₁; k) × H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)`

in the cohomology of the fibres (`TopComb.JoinBorel.excisiveFibreProduct`). If `G` acts trivially on
these groups, then the product on the second pages is `(-1)^{q p'}` times the cup product in the
cohomology of `BG` for this pairing of the coefficients
(`TopComb.JoinBorel.trivialPageEquiv_excisivePageProduct`). For a path connected group `G` the
operation is trivial (`TopComb.JoinBorel.connectedPageEquiv_excisivePageProduct`).

* `TopComb.singularCup_comp`: the cup product and homomorphisms of the coefficients;
* `TopComb.JoinBorel.pairCohomologyMap_excisiveFibreProduct`: the restrictions of the product in the
  cohomology of the fibres.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182, and III.(1.5).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-- The cup product for the composition of a pairing `μ : M ⊗ N → L` with a homomorphism
`η : L → L'` is the image under `η` of the cup product for `μ`. -/
theorem singularCup_comp {Y : TopCat.{0}} {M N L L' : ModuleCat.{0} k} (μ : M ⊗ N ⟶ L) (η : L ⟶ L')
    {p q n : ℕ} (h : p + q = n) (a : Y.singularCohomology kk k M p)
    (b : Y.singularCohomology kk k N q) :
    Y.singularCup k (λ_ kk).inv (μ ≫ η) p q n h a b =
      homologyMap (((TopCat.toSSet.obj Y).chainComplex kk).linearYonedaObjMap k η) n
        (Y.singularCup k (λ_ kk).inv μ p q n h a b) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  obtain ⟨b, rfl⟩ := surjective_normalizedClass b
  refine (singularCup_normalizedClass (μ ≫ η) h a b).trans (Eq.trans ?_
    (congrArg _ (singularCup_normalizedClass μ h a b)).symm)
  exact (congrArg _ (Subtype.ext rfl)).trans
    (homologyMap_normalizedClass η (cocycleCup μ h a b)).symm

/-- The identity induces the identity in the cohomology of pairs of simplicial sets. -/
theorem relPullback_id {P : SSetPair.{0}} (n : ℕ) (u : (relCochains k P).homology n) :
    relPullback k (𝟙 P) n u = u := by
  refine (ConcreteCategory.congr_hom (congrArg (homologyMap · n)
    (SSetPair.cochainComplexMap_id P)) u).trans ?_
  exact ConcreteCategory.congr_hom (homologyMap_id _ n) u

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X₁ X₂ X₃ : Type}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  {A₁ : SubMulAction G X₁} {A₂ : SubMulAction G X₂} {A₃ B₁ B₂ : SubMulAction G X₃}
  (f₁ : EquivariantMap G X₃ X₁) (f₂ : EquivariantMap G X₃ X₂)
  (hf₁ : ∀ x ∈ B₁, f₁ x ∈ A₁) (hf₂ : ∀ x ∈ B₂, f₂ x ∈ A₂)

/-! ### The product in the cohomology of the fibres -/

/-- **The product in the cohomology of the fibres for excisive pairs**
`H^q(X₁, A₁; k) × H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)`. For `X₁ = X₂ = X₃ = X` and
`f₁ = f₂ = id` this is the relative product `H^q(X, A₁) × H^{q'}(X, A₂) → H^{q + q'}(X, A₃)`, given
by the products of cochains. -/
def excisiveFibreProduct (h : IsFibreExcisive k B₁ B₂ A₃) {q q' Q : ℕ} (hQ : q + q' = Q) :
    pairCohomology A₁ k q →ₗ[k] pairCohomology A₂ k q' →ₗ[k] pairCohomology A₃ k Q :=
  ((smallFibreProductMaps f₁ f₂ hf₁ hf₂).relProduct hQ).compr₂
    (LinearEquiv.ofBijective _ (bijective_relPullback_smallToFibre h Q)).symm.toLinearMap

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X₁] [ContinuousSMul G X₂]
  [ContinuousSMul G X₃] in
/-- The product is determined by the products of cochains, which vanish on the simplices that lie in
`B₁` or in `B₂`. -/
theorem relPullback_excisiveFibreProduct (h : IsFibreExcisive k B₁ B₂ A₃) {q q' Q : ℕ}
    (hQ : q + q' = Q) (v : pairCohomology A₁ k q) (w : pairCohomology A₂ k q') :
    relPullback k (smallToFibre h.left_le h.right_le) Q
        (excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ v w) =
      (smallFibreProductMaps f₁ f₂ hf₁ hf₂).relProduct hQ v w :=
  (LinearEquiv.ofBijective _ (bijective_relPullback_smallToFibre h Q)).apply_symm_apply _

/-- The pairing `H^q(X₁, A₁; k) ⊗ H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)` of the
coefficients. -/
def excisiveFibrePairing (h : IsFibreExcisive k B₁ B₂ A₃) {q q' Q : ℕ} (hQ : q + q' = Q) :
    ModuleCat.of k (pairCohomology A₁ k q) ⊗ ModuleCat.of k (pairCohomology A₂ k q') ⟶
      ModuleCat.of k (pairCohomology A₃ k Q) :=
  ModuleCat.ofHom (TensorProduct.lift (excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ))

section Restriction

variable {X : Type} [TopologicalSpace X] [MulAction G X] {A : SubMulAction G X}
  (g : EquivariantMap G X X₃)

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X₃] in
/-- A `G`-map `g : X → X₃` which maps `A` to `B₁` or to `B₂` defines a map of `(X, A)` to the pair
of simplicial sets for `B₁` and `B₂`. -/
theorem exists_mapToSmall (hg : (∀ x ∈ A, g x ∈ B₁) ∨ ∀ x ∈ A, g x ∈ B₂) :
    ∃ Ψ : singularFibre A ⟶ smallFibrePair B₁ B₂,
      Ψ.right = TopCat.toSSet.map (TopCat.ofHom g.toContinuousMap) := by
  have key {B : SubMulAction G X₃} (h : ∀ x ∈ A, g x ∈ B) (i : Fin 2)
      (hB : (B : Set X₃) ⊆ ![(B₁ : Set X₃), (B₂ : Set X₃)] i) :
      ∃ Ψ : singularFibre A ⟶ smallFibrePair B₁ B₂,
        Ψ.right = TopCat.toSSet.map (TopCat.ofHom g.toContinuousMap) := by
    refine ⟨TopPair.toSSetPair.map (TopPair.ofSubsetMap (TopCat.ofHom g.toContinuousMap) h) ≫
      pairToSmall (X := TopCat.of X₃) _ hB, ?_⟩
    exact (Category.comp_id _).trans
      (congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst (TopCat.ofHom g.toContinuousMap) h))
  rcases hg with h | h
  · exact key h 0 Set.Subset.rfl
  · exact key h 1 Set.Subset.rfl

variable {f₁ f₂}

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X₁] [ContinuousSMul G X₂]
  [ContinuousSMul G X₃] in
/-- **The restrictions of the product in the cohomology of the fibres.** Let `g : (X, A) → (X₃, A₃)`
be a `G`-map of pairs which maps `A` to `B₁` or to `B₂`, and let `g₁ = f₁ g` and `g₂ = f₂ g`. Then
the image of the product of `v` and `w` in `H^{q + q'}(X, A; k)` is `g₁^* v ⌣ g₂^* w`. In
particular, for `X₁ = X₂ = X₃` and `f₁ = f₂ = id`, the images of the product in the cohomology of
`X₃` and of `(X₃, B₂)` are the cup products of the images of the factors. -/
theorem pairCohomologyMap_excisiveFibreProduct (h : IsFibreExcisive k B₁ B₂ A₃)
    (hgA : ∀ x ∈ A, g x ∈ A₃) (hg : (∀ x ∈ A, g x ∈ B₁) ∨ ∀ x ∈ A, g x ∈ B₂)
    {g₁ : EquivariantMap G X X₁} {g₂ : EquivariantMap G X X₂} (e₁ : ∀ x, g₁ x = f₁ (g x))
    (e₂ : ∀ x, g₂ x = f₂ (g x)) (hg' : (∀ x ∈ A, g₁ x ∈ A₁) ∨ ∀ x ∈ A, g₂ x ∈ A₂) {q q' Q : ℕ}
    (hQ : q + q' = Q) (v : pairCohomology A₁ k q) (w : pairCohomology A₂ k q') :
    pairCohomologyMap g hgA Q (excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ v w) =
      pairCohomologyProduct k g₁ g₂ hg' hQ v w := by
  obtain ⟨Ψ, hΨ⟩ := exists_mapToSmall g hg
  have h₁ : singularFibreMap g hgA = Ψ ≫ smallToFibre h.left_le h.right_le :=
    SSetPair.hom_ext_right ((congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst
      (TopCat.ofHom g.toContinuousMap) hgA)).trans (hΨ.symm.trans (Category.comp_id _).symm))
  have hc {Y : Type} [TopologicalSpace Y] [MulAction G Y] {f : EquivariantMap G X₃ Y}
      {f' : EquivariantMap G X Y} (e : ∀ x, f' x = f (g x)) :
      TopCat.toSSet.map (TopCat.ofHom f'.toContinuousMap) =
        TopCat.toSSet.map (TopCat.ofHom g.toContinuousMap) ≫
          TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap) :=
    (congrArg TopCat.toSSet.map (TopCat.ext e)).trans (TopCat.toSSet.map_comp _ _)
  have hM : PairProduct.IsMap (fibreProductMaps g₁ g₂ hg') (smallFibreProductMaps f₁ f₂ hf₁ hf₂)
      (𝟙 (singularFibre A₁)) (𝟙 (singularFibre A₂)) Ψ :=
    ⟨(Category.comp_id _).trans ((hc e₁).trans (congrArg (· ≫ _) hΨ.symm)),
      (Category.comp_id _).trans ((hc e₂).trans (congrArg (· ≫ _) hΨ.symm))⟩
  refine (congrArg (fun φ ↦ relPullback k φ Q (excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ v w))
    h₁).trans ((relPullback_comp _ _ _ _).trans ?_)
  rw [relPullback_excisiveFibreProduct, PairProduct.relProduct_relPullback hM, relPullback_id,
    relPullback_id]
  rfl

end Restriction

/-! ### The product on the second page -/

/-- **Products on the second page for excisive pairs and trivial action.** Let `G` act trivially on
`H^q(X₁, A₁; k)`, `H^{q'}(X₂, A₂; k)` and `H^{q + q'}(X₃, A₃; k)`. The product
`E₂^{p,q}(X₁, A₁) × E₂^{p',q'}(X₂, A₂) → E₂^{p + p',q + q'}(X₃, A₃)` corresponds to `(-1)^{q p'}`
times the cup product `Hᵖ(BG; H^q(X₁, A₁; k)) × H^{p'}(BG; H^{q'}(X₂, A₂; k)) →
H^{p + p'}(BG; H^{q + q'}(X₃, A₃; k))` for the product in the cohomology of the fibres. -/
theorem trivialPageEquiv_excisivePageProduct (h : IsFibreExcisive k B₁ B₂ A₃)
    {p p' R q q' Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (h₁ : ∀ (u : pairCohomology A₁ k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₁ g) q u = u)
    (h₂ : ∀ (u : pairCohomology A₂ k q') (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₂ g) q' u = u)
    (h₃ : ∀ (u : pairCohomology A₃ k Q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₃ g) Q u = u)
    (u : ((serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    trivialPageEquiv R h₃ (excisivePageProduct f₁ f₂ hf₁ hf₂ h 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • (TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (excisiveFibrePairing f₁ f₂ hf₁ hf₂ h hQ) p p' R hR (trivialPageEquiv p h₁ u)
          (trivialPageEquiv p' h₂ v) := by
  let C := smallComparison h
  have t₃ : ChartSystem.invariants (k := k) (singularSmul A₃) Q = ⊤ :=
    eq_top_iff.2 fun u _ g ↦ h₃ u g
  let η : (relCochains k (singularFibre A₃)).homology Q ⟶
      (relCochains k (smallFibrePair B₁ B₂)).homology Q :=
    homologyMap (SSetPair.cochainComplexMap (smallToFibre h.left_le h.right_le)) Q
  have hη : IsIso η := isIso_homologyMap_of_isExcisiveFamily h k kk Q
  let F := homologyMap (((TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))).chainComplex
    kk).linearYonedaObjMap k η) R
  have hF : Function.Injective F := by
    have : IsIso (((TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))).chainComplex
        kk).linearYonedaObjMap k η) :=
      ⟨((TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))).chainComplex
        kk).linearYonedaObjMap k (inv η), by
          rw [← ChainComplex.linearYonedaObjMap_comp, IsIso.hom_inv_id,
            ChainComplex.linearYonedaObjMap_id], by
          rw [← ChainComplex.linearYonedaObjMap_comp, IsIso.inv_hom_id,
            ChainComplex.linearYonedaObjMap_id]⟩
    exact ((ConcreteCategory.isIso_iff_bijective F).1 inferInstance).1
  refine hF ?_
  have e₁ := C.chartSystem.moduleSecondPageEquiv_naturality (chartSystem A₃ k)
    (smallToBorel h.left_le h.right_le) C.comp_eq (smallToFibre h.left_le h.right_le)
    (fun e ↦ ⟨e, rfl, C.chart_comp e⟩) R Q (C.invariants_eq_top t₃) t₃
    (excisivePageProduct f₁ f₂ hf₁ hf₂ h 2 one_le_two hR hQ u v)
  refine e₁.symm.trans ?_
  refine (congrArg _ (smallPageEquiv_excisivePageProduct f₁ f₂ hf₁ hf₂ h 2 one_le_two hR hQ u
    v)).trans ?_
  refine (ChartSystem.moduleSecondPageEquiv_pageProduct
    (smallChartSystem_isProduct f₁ f₂ hf₁ hf₂ h) (smallProductMaps_isOver f₁ f₂ hf₁ hf₂) hR hQ
      (eq_top_iff.2 fun u _ g ↦ h₁ u g) (eq_top_iff.2 fun u _ g ↦ h₂ u g)
        (C.invariants_eq_top t₃) u v).trans ?_
  rw [map_zsmul]
  refine congrArg _ (Eq.trans ?_ (singularCup_comp (excisiveFibrePairing f₁ f₂ hf₁ hf₂ h hQ) η hR
    _ _))
  have hp : (smallFibreProductMaps f₁ f₂ hf₁ hf₂).coefficientPairing k hQ =
      excisiveFibrePairing f₁ f₂ hf₁ hf₂ h hQ ≫ η :=
    ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦
      (relPullback_excisiveFibreProduct f₁ f₂ hf₁ hf₂ h hQ a b).symm)
  rw [hp]
  rfl

/-- **Products on the second page for excisive pairs and path connected groups.** -/
theorem connectedPageEquiv_excisivePageProduct [PathConnectedSpace G]
    (h : IsFibreExcisive k B₁ B₂ A₃) {p p' R q q' Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    connectedPageEquiv A₃ k R Q (excisivePageProduct f₁ f₂ hf₁ hf₂ h 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • (TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (excisiveFibrePairing f₁ f₂ hf₁ hf₂ h hQ) p p' R hR (connectedPageEquiv A₁ k p q u)
          (connectedPageEquiv A₂ k p' q' v) :=
  trivialPageEquiv_excisivePageProduct f₁ f₂ hf₁ hf₂ h hR hQ _ _ _ u v

end JoinBorel

end TopComb
