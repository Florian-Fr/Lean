module

public import TopComb.SerreSecondPageNatural.BorelLocalPages
public import TopComb.SerreSecondPageNatural.BorelProducts
public import TopComb.SerreSecondPageNatural.LocalPageProducts
public import TopComb.SerreSecondPageNatural.ProductMaps

/-!
# Products in the Leray–Serre spectral sequence with local coefficients

Let `G` be a topological group, let `A₁ ⊆ X₁`, `A₂ ⊆ X₂` and `A₃ ⊆ X₃` be invariant subsets of
`G`-spaces and let `f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` be `G`-maps such that `f₁` maps `A₃` to `A₁` or
`f₂` maps `A₃` to `A₂`.

* The product `(v, w) ↦ f₁^* v ⌣ f₂^* w` of the cohomology of the fibres is equivariant for `π₀(G)`
  (`TopComb.JoinBorel.pairCohomologyProduct_componentRepresentation`) and gives a pairing of the
  systems of local coefficients on `BG` (`TopComb.JoinBorel.pairCohomologySystemPairing`).
* The product `E₂^{p,q}(X₁, A₁) × E₂^{p',q'}(X₂, A₂) → E₂^{p + p',q + q'}(X₃, A₃)` is `(-1)^{q p'}`
  times the cup product with local coefficients (`TopComb.JoinBorel.localPageEquiv_serreProduct`).
* The operation of `H^*(BG; k)` on `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` is the cup product
  (`TopComb.JoinBorel.localPageEquiv_classifyingAction`).
* The products on the pages are natural (`TopComb.JoinBorel.serreSequenceMap_serreProduct`).
* If `G` acts trivially on `H^q(X, A; k)`, the isomorphism with local coefficients agrees with the
  isomorphism for constant coefficients (`TopComb.JoinBorel.localPageEquiv_trivial`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### Pairings of representations -/

section Pairing

variable {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
  [AddCommGroup M₃] [Module k M₃]
  {ρ₁ : Representation k (G ⧸ Subgroup.pathComponentOne G) M₁}
  {ρ₂ : Representation k (G ⧸ Subgroup.pathComponentOne G) M₂}
  {ρ₃ : Representation k (G ⧸ Subgroup.pathComponentOne G) M₃}
  (β : M₁ →ₗ[k] M₂ →ₗ[k] M₃) (hβ : ∀ a v w, β (ρ₁ a v) (ρ₂ a w) = ρ₃ a (β v w))

/-- The product of equivariant functions on a fibre of `EG → BG` for an equivariant bilinear map of
the values. -/
def fibreFunctionsPairing (b : MilnorJoin.Base G) :
    fibreFunctions ρ₁ b →ₗ[k] fibreFunctions ρ₂ b →ₗ[k] fibreFunctions ρ₃ b :=
  LinearMap.mk₂ k (fun φ ψ ↦ ⟨fun e ↦ β (φ.1 e) (ψ.1 e), fun g e e' he ↦
      (congrArg₂ (fun v w ↦ β v w) (φ.2 g e e' he) (ψ.2 g e e' he)).trans (hβ _ _ _)⟩)
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _))

theorem fibreEval_fibreFunctionsPairing {b : MilnorJoin.Base G} (e : MilnorJoin G)
    (h : Quotient.mk _ e = b) (φ : fibreFunctions ρ₁ b) (ψ : fibreFunctions ρ₂ b) :
    fibreEval ρ₃ e h (fibreFunctionsPairing β hβ b φ ψ) =
      β (fibreEval ρ₁ e h φ) (fibreEval ρ₂ e h ψ) := rfl

/-- **The pairing of systems of local coefficients** on `BG` given by an equivariant bilinear map of
representations of `π₀(G)`. -/
def componentSystemPairing :
    componentSystem ρ₁ ⊗ componentSystem ρ₂ ⟶ componentSystem ρ₃ where
  app x := ModuleCat.ofHom (TensorProduct.lift (fibreFunctionsPairing β hβ x.as))
  naturality x y q := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (φ : fibreFunctions ρ₁ x.as)
      (ψ : fibreFunctions ρ₂ x.as) ↦ ?_)
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := exists_lift (K := unitInterval) (G := G) γ.toContinuousMap
    refine (fibreEval ρ₃ (c 1) ((hc 1).trans γ.target)).injective ?_
    refine (congrArg₂ (fun v w ↦ β v w) (fibreEval_fibreTransport ρ₁ _ γ rfl c hc φ)
      (fibreEval_fibreTransport ρ₂ _ γ rfl c hc ψ)).trans ?_
    exact (fibreEval_fibreTransport ρ₃ _ γ rfl c hc
      (fibreFunctionsPairing β hβ x.as φ ψ)).symm

theorem fibrePairing_componentSystemPairing (x : FundamentalGroupoid (MilnorJoin.Base G))
    (φ : fibreFunctions ρ₁ x.as) (ψ : fibreFunctions ρ₂ x.as) :
    fibrePairing (Y := TopCat.of (MilnorJoin.Base G)) (componentSystemPairing β hβ) x φ ψ =
      fibreFunctionsPairing β hβ x.as φ ψ := rfl

end Pairing

/-! ### Products -/

section Products

variable {X₁ X₂ X₃ : Type}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  {A₁ : SubMulAction G X₁} {A₂ : SubMulAction G X₂} {A₃ : SubMulAction G X₃}
  (f₁ : EquivariantMap G X₃ X₁) (f₂ : EquivariantMap G X₃ X₂)
  (hf : (∀ x ∈ A₃, f₁ x ∈ A₁) ∨ ∀ x ∈ A₃, f₂ x ∈ A₂)

omit [IsTopologicalGroup G] in
theorem smulPairMap_comp_toSSet {X Y : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {A : SubMulAction G X} {B : SubMulAction G Y} (f : EquivariantMap G X Y) (g : G) :
    TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap) ≫ (singularSmul B g).right =
      (singularSmul A g).right ≫ TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap) := by
  refine (TopCat.toSSet.map_comp _ _).symm.trans (Eq.trans ?_ (TopCat.toSSet.map_comp _ _))
  refine congrArg TopCat.toSSet.map (TopCat.ext fun x ↦ ?_)
  exact (smulPairMap_fst_apply B g (f x)).trans
    ((f.map_smul g x).symm.trans (congrArg f (smulPairMap_fst_apply A g x).symm))

/-- **The product in the cohomology of the fibres is equivariant** for the operations of
`π₀(G)`. -/
theorem pairCohomologyProduct_componentRepresentation {q q' Q : ℕ} (hQ : q + q' = Q)
    (a : G ⧸ Subgroup.pathComponentOne G) (v : pairCohomology A₁ k q)
    (w : pairCohomology A₂ k q') :
    pairCohomologyProduct k f₁ f₂ hf hQ (componentRepresentation A₁ k q a v)
        (componentRepresentation A₂ k q' a w) =
      componentRepresentation A₃ k Q a (pairCohomologyProduct k f₁ f₂ hf hQ v w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact (PairProduct.relProduct_relPullback (m' := fibreProductMaps f₁ f₂ hf)
    (m := fibreProductMaps f₁ f₂ hf) (Φ₁ := singularSmul A₁ g⁻¹) (Φ₂ := singularSmul A₂ g⁻¹)
    (Φ₃ := singularSmul A₃ g⁻¹) ⟨smulPairMap_comp_toSSet f₁ g⁻¹, smulPairMap_comp_toSSet f₂ g⁻¹⟩
    hQ v w).symm

variable (k) in
/-- **The pairing** `H^q(X₁, A₁; k) ⊗ H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)`,
`v ⊗ w ↦ f₁^* v ⌣ f₂^* w`, of the systems of local coefficients on `BG`. -/
def pairCohomologySystemPairing {q q' Q : ℕ} (hQ : q + q' = Q) :
    pairCohomologySystem A₁ k q ⊗ pairCohomologySystem A₂ k q' ⟶ pairCohomologySystem A₃ k Q :=
  componentSystemPairing (pairCohomologyProduct k f₁ f₂ hf hQ)
    (pairCohomologyProduct_componentRepresentation f₁ f₂ hf hQ)

/-- **Products on the second page with local coefficients.** The product
`E₂^{p,q}(X₁, A₁) × E₂^{p',q'}(X₂, A₂) → E₂^{p + p',q + q'}(X₃, A₃)` corresponds to `(-1)^{q p'}`
times the cup product `Hᵖ(BG; H^q(X₁, A₁; k)) × H^{p'}(BG; H^{q'}(X₂, A₂; k)) →
H^{p + p'}(BG; H^{q + q'}(X₃, A₃; k))` for the pairing `v ⊗ w ↦ f₁^* v ⌣ f₂^* w` of the local
coefficients. -/
theorem localPageEquiv_serreProduct {p p' R q q' Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    localPageEquiv A₃ k R Q (serreProduct k f₁ f₂ hf 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • localCupProduct (pairCohomologySystemPairing k f₁ f₂ hf hQ) hR
        (localPageEquiv A₁ k p q u) (localPageEquiv A₂ k p' q' v) :=
  ChartSystem.LocalValues.secondPageEquiv_pageProduct (V₁ := pairCohomologyValues A₁ k q)
    (V₂ := pairCohomologyValues A₂ k q') (V₃ := pairCohomologyValues A₃ k Q)
    (m := borelProductMaps f₁ f₂ hf) (f := fibreProductMaps f₁ f₂ hf)
    (μ := pairCohomologySystemPairing k f₁ f₂ hf hQ)
    (fun e ↦ ⟨e, e, rfl, rfl, borelChart_induced f₁ e, borelChart_induced f₂ e, fun _ _ ↦ rfl⟩)
    (borelProductMaps_isOver f₁ f₂ hf) hR u v

/-! ### Naturality of the products -/

variable {X₁' X₂' X₃' : Type}
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂']
  [TopologicalSpace X₃'] [MulAction G X₃'] [ContinuousSMul G X₃']
  {A₁' : SubMulAction G X₁'} {A₂' : SubMulAction G X₂'} {A₃' : SubMulAction G X₃'}
  {f₁' : EquivariantMap G X₃' X₁'} {f₂' : EquivariantMap G X₃' X₂'}
  (hf' : (∀ x ∈ A₃', f₁' x ∈ A₁') ∨ ∀ x ∈ A₃', f₂' x ∈ A₂')

omit [IsTopologicalGroup G] [ContinuousSMul G X₁] [ContinuousSMul G X₂] [ContinuousSMul G X₁']
  [ContinuousSMul G X₂'] in
theorem induced_comp_induced {f : EquivariantMap G X₂ X₁} {f' : EquivariantMap G X₂' X₁'}
    {h₁ : EquivariantMap G X₁' X₁} {h₂ : EquivariantMap G X₂' X₂}
    (h : ∀ x, h₁ (f' x) = f (h₂ x)) :
    TopCat.ofHom (induced f') ≫ TopCat.ofHom (induced h₁) =
      TopCat.ofHom (induced h₂) ≫ TopCat.ofHom (induced f) := by
  refine TopCat.ext fun z ↦ ?_
  induction z using Quotient.inductionOn with
  | h z => exact congrArg (fun y ↦ (Quotient.mk _ (z.1, y) : Space G X₁)) (h z.2)

/-- **Naturality of the products on the pages.** Let `h₁ : (X₁', A₁') → (X₁, A₁)`,
`h₂ : (X₂', A₂') → (X₂, A₂)` and `h₃ : (X₃', A₃') → (X₃, A₃)` be `G`-maps of pairs with
`h₁ f₁' = f₁ h₃` and `h₂ f₂' = f₂ h₃`. Then `h₃^* (u · v) = h₁^* u · h₂^* v` on all pages. -/
theorem serreSequenceMap_serreProduct (h₁ : EquivariantMap G X₁' X₁) (h₂ : EquivariantMap G X₂' X₂)
    (h₃ : EquivariantMap G X₃' X₃) (hA₁ : ∀ x ∈ A₁', h₁ x ∈ A₁) (hA₂ : ∀ x ∈ A₂', h₂ x ∈ A₂)
    (hA₃ : ∀ x ∈ A₃', h₃ x ∈ A₃) (e₁ : ∀ x, h₁ (f₁' x) = f₁ (h₃ x))
    (e₂ : ∀ x, h₂ (f₂' x) = f₂ (h₃ x)) (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((serreSequenceMap h₃ hA₃ k).hom r (by exact_mod_cast hr)).f ((R : ℤ), (Q : ℤ))
        (serreProduct k f₁ f₂ hf r hr hR hQ u v) =
      serreProduct k f₁' f₂' hf' r hr hR hQ
        (((serreSequenceMap h₁ hA₁ k).hom r (by exact_mod_cast hr)).f ((p : ℤ), (q : ℤ)) u)
        (((serreSequenceMap h₂ hA₂ k).hom r (by exact_mod_cast hr)).f ((p' : ℤ), (q' : ℤ)) v) := by
  refine PairProduct.skeletalSequenceMap_pageProduct (m' := borelProductMaps f₁' f₂' hf')
    (m := borelProductMaps f₁ f₂ hf) (Φ₁ := singularInduced h₁ hA₁)
    (Φ₂ := singularInduced h₂ hA₂) (Φ₃ := singularInduced h₃ hA₃) ⟨?_, ?_⟩ _ _ _ _ _ r hr hR hQ u v
  · exact (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map (induced_comp_induced e₁)).trans (TopCat.toSSet.map_comp _ _))
  · exact (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map (induced_comp_induced e₂)).trans (TopCat.toSSet.map_comp _ _))

end Products

/-! ### The module structure and trivial action -/

section Module

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A : SubMulAction G X}

/-- **The module structure on the second page with local coefficients.** The isomorphism
`E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` maps the product of `a ∈ H^s(BG; k)` and `u` to the cup product of
`a` with the image of `u`, for the scalar multiplication of `k` on the local coefficients. -/
theorem localPageEquiv_classifyingAction {s p R q : ℕ} (hR : s + p = R)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s)
    (u : ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    localPageEquiv A k R q (classifyingAction k A 2 le_rfl hR q a u) =
      localCupProduct (L₁ := (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj kk)
        (λ_ (pairCohomologySystem A k q)).hom hR
          (constantCohomologyEquiv (TopCat.of (MilnorJoin.Base G)) kk s a)
          (localPageEquiv A k p q u) :=
  (pairCohomologyValues A k q).secondPageEquiv_baseAction hR a u

variable {M : Type} [AddCommGroup M] [Module k M]
  (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M)

/-- For a trivial representation `M` of `π₀(G)` the system of local coefficients on `BG` is the
constant system `M`: an equivariant function on a fibre of `EG → BG` is mapped to its constant
value. -/
def componentSystemTrivialIso (hρ : ∀ a m, ρ a m = m) : componentSystem ρ ≅
    (constantFunctor (TopCat.of (MilnorJoin.Base G))).obj (ModuleCat.of k M) :=
  NatIso.ofComponents (fun x ↦ (fibreEval ρ (Quotient.out x.as)
      (Quotient.out_eq x.as)).toModuleIso) (fun {x y} q ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun (φ : fibreFunctions ρ x.as) ↦ ?_)
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := exists_lift (K := unitInterval) (G := G) γ.toContinuousMap
    have h {b : MilnorJoin.Base G} (e e' : MilnorJoin G) (he : Quotient.mk _ e = b)
        (he' : Quotient.mk _ e' = b) (φ : fibreFunctions ρ b) :
        fibreEval ρ e' he' φ = fibreEval ρ e he φ := by
      obtain ⟨g, hg⟩ : ∃ g : G, g • e = e' :=
        Quotient.exact (s := MulAction.orbitRel G (MilnorJoin G)) (he'.trans he.symm)
      exact (fibreEval_smul ρ e e' he he' hg.symm φ).trans (hρ _ _)
    exact (h (c 1) _ ((hc 1).trans γ.target) _ _).trans
      ((fibreEval_fibreTransport ρ _ γ rfl c hc φ).trans (h _ (c 0) _ _ φ)))

theorem componentSystemTrivialIso_hom_app (hρ : ∀ a m, ρ a m = m) {b : MilnorJoin.Base G}
    (e : MilnorJoin G) (he : Quotient.mk _ e = b) (φ : fibreFunctions ρ b) :
    (componentSystemTrivialIso ρ hρ).hom.app (FundamentalGroupoid.mk b) φ = fibreEval ρ e he φ := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • e = Quotient.out b :=
    Quotient.exact (s := MulAction.orbitRel G (MilnorJoin G)) ((Quotient.out_eq b).trans he.symm)
  exact (fibreEval_smul ρ e _ he (Quotient.out_eq b) hg.symm φ).trans (hρ _ _)

theorem componentRepresentation_eq_self {q : ℕ} (h : ∀ (u : pairCohomology A k q) (g : G),
    TopPair.singularCohomologyMap (smulPairMap A g) q u = u) (a : G ⧸ Subgroup.pathComponentOne G)
    (u : pairCohomology A k q) : componentRepresentation A k q a u = u := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact h u g⁻¹

/-- **Comparison for trivial action.** Let `G` act trivially on `H^q(X, A; k)`. Then the system of
local coefficients is constant, and the isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with local
coefficients agrees with the isomorphism for singular cohomology with coefficients in
`H^q(X, A; k)`. -/
theorem localPageEquiv_trivial (p : ℕ) {q : ℕ} (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    (u : ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    cohomologyCoefficientMap (componentSystemTrivialIso (componentRepresentation A k q)
        (componentRepresentation_eq_self h)).hom p (localPageEquiv A k p q u) =
      constantCohomologyEquiv (TopCat.of (MilnorJoin.Base G))
        (ModuleCat.of k (pairCohomology A k q)) p (trivialPageEquiv p h u) :=
  (pairCohomologyValues A k q).cohomologyCoefficientMap_secondPageEquiv
    (eq_top_iff.2 fun u _ g ↦ h u g) (componentSystemTrivialIso (componentRepresentation A k q)
      (componentRepresentation_eq_self h)).hom
    (fun e y ↦ componentSystemTrivialIso_hom_app _ _ (initialPoint e) (mk_initialPoint e) y) p u

end Module

end TopComb.JoinBorel
