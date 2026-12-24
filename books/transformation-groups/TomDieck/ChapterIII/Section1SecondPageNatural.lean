module

public import TopComb.SerreSecondPageNatural.BorelLocalProducts
public import TopComb.SerreSecondPageNatural.FundamentalGroup

/-!
# Chapter III, Section 1: naturality and products for the second page

T. tom Dieck, *Transformation Groups*, p. 182: naturality in `(X, A)` and compatibility with
products of the isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A))`, and local coefficients for topological
groups. Cohomology has coefficients in a commutative ring `k`.

For discrete groups `G` the spectral sequence is that of the filtration by the parts over the
skeleta of `BG`, as in `TomDieck.ChapterIII.Section1SecondPage`; the isomorphisms are
`TopComb.secondPageEquiv` (cohomology of the group), `TopComb.localSecondPageEquiv` (local
coefficients) and `TopComb.trivialSecondPageEquiv` (trivial action).

* `unnumbered_III_1_p182_naturality_group`, `unnumbered_III_1_p182_naturality_local`,
  `unnumbered_III_1_p182_naturality_trivial`: naturality for discrete groups.

For topological groups the spectral sequence is that of `TomDieck.ChapterIII.Section1GeneralGroups`.
The group `π₀(G)`, the quotient of `G` by the path component of the identity, acts on
`H^q(X, A; k)`, and this gives a system of local coefficients on `BG`
(`JoinBorel.pairCohomologySystem A k q`): its fibre at `b ∈ BG` consists of the equivariant
functions with values in `H^q(X, A; k)` on the part of `EG` over `b`.

* `unnumbered_III_1_p182_fundamental_group`, `unnumbered_III_1_p182_fundamental_group_acts`: the
  isomorphism `π₁(BG) ≅ π₀(G)` and the operation of `π₁(BG)` on the local coefficients;
* `unnumbered_III_1_p182_secondPage_local_topological`: `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`;
* `unnumbered_III_1_p182_naturality_topological`, `unnumbered_III_1_p182_naturality_connected`:
  naturality;
* `unnumbered_III_1_p182_product_derivation`, `unnumbered_III_1_p182_product_naturality`,
  `unnumbered_III_1_p182_product_local`, `unnumbered_III_1_p182_product_trivial`: products;
* `unnumbered_III_1_p182_module`, `unnumbered_III_1_p182_module_derivation`,
  `unnumbered_III_1_p182_module_local`, `unnumbered_III_1_p182_module_trivial`: the module structure
  over `H^*(BG; k)`;
* `unnumbered_III_1_p182_local_eq_trivial`: comparison of the two forms for trivial action.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb Opposite Simplicial MonoidalCategory HomologicalComplex

namespace TomDieck

/-! ### Discrete groups -/

section Discrete

variable {G : Type} [Group G] {X Y : Type} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  {A : SubMulAction G X} {B : SubMulAction G Y} (f : EquivariantMap G X Y)
  (hf : ∀ x ∈ A, f x ∈ B) {k : Type} [CommRing k]

/-- **Naturality of the second page** (p. 182) for a discrete group `G`. For a `G`-map of pairs
`f : (X, A) → (Y, B)` the map `E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(G; H^q(Y, B; k)) → Hᵖ(G; H^q(X, A; k))` induced by the homomorphism `f^*` of the
coefficients. -/
theorem unnumbered_III_1_p182_naturality_group (p q : ℕ)
    (u : ((SerrePages.borelTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    secondPageEquiv A k p q (((serreMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      groupCohomology.map (MonoidHom.id G) (pairRepMap f hf k q) p (secondPageEquiv B k p q u) :=
  secondPageEquiv_naturality f hf p q u

/-- **Naturality of the second page with local coefficients** (p. 182) for a discrete group `G`: the
map `E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the homomorphism `f^*` of the local
coefficients. -/
theorem unnumbered_III_1_p182_naturality_local (p q : ℕ)
    (u : ((SerrePages.borelTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    localSecondPageEquiv A k p q (((serreMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      LocalCoefficientSystem.cohomologyCoefficientMap (cohomologySystemMap f hf k q) p
        (localSecondPageEquiv B k p q u) :=
  localSecondPageEquiv_naturality f hf p q u

/-- **Naturality of the second page for trivial action** (p. 182) for a discrete group `G` that acts
trivially on `H^q(X, A; k)` and `H^q(Y, B; k)`: the map `E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)`
corresponds to the homomorphism of singular cohomology groups
`Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the homomorphism `f^*` of the
coefficients. -/
theorem unnumbered_III_1_p182_naturality_trivial (p : ℕ) {q : ℕ}
    (hA : ∀ g u, pairRepresentation A k q g u = u) (hB : ∀ g u, pairRepresentation B k q g u = u)
    (u : ((SerrePages.borelTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    trivialSecondPageEquiv p hA (((serreMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      homologyMap (((singularChains k).obj (TopCat.of (classifyingSpace G))).linearYonedaObjMap k
        (ModuleCat.ofHom (pairCohomologyMap f hf q).hom)) p (trivialSecondPageEquiv p hB u) :=
  trivialSecondPageEquiv_naturality f hf p hA hB u

end Discrete

/-! ### Topological groups: local coefficients -/

section Topological

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`π₁(BG) ≅ π₀(G)`** (p. 182). Let `e` be a point of `EG`. There is an isomorphism of the
fundamental group of `BG` at the image of `e` onto `π₀(G)` that maps the class of the image of a
path of `EG` from `e` to `g e` to the component of `g⁻¹`. Every element of the fundamental group is
the class of the image of such a path. -/
theorem unnumbered_III_1_p182_fundamental_group (e : MilnorJoin G) :
    (∀ (g : G) (δ : Path e (g • e)), JoinBorel.fundamentalGroupEquiv e (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (JoinBorel.imageLoop δ))) = QuotientGroup.mk g⁻¹) ∧
      ∀ q : FundamentalGroup (MilnorJoin.Base G) (Quotient.mk _ e), ∃ (g : G) (δ : Path e (g • e)),
        q = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (JoinBorel.imageLoop δ)) := by
  refine ⟨fun g δ ↦ JoinBorel.fundamentalGroupEquiv_imageLoop δ, fun q ↦ ?_⟩
  obtain ⟨g, δ, h⟩ := JoinBorel.exists_path_smul e q.asHom
  exact ⟨g, δ, congrArg End.of h⟩

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {k : Type} [CommRing k]

/-- **The local coefficients of the action of `π₀(G)`** (p. 182). The evaluation at a point `e` of
`EG` identifies the fibre of the system of local coefficients at the image of `e` with
`H^q(X, A; k)`. An element of `π₁(BG)` operates on this fibre as its image under the isomorphism
`π₁(BG) ≅ π₀(G)`. -/
theorem unnumbered_III_1_p182_fundamental_group_acts (A : SubMulAction G X) (q : ℕ)
    (e : MilnorJoin G) (a : FundamentalGroup (MilnorJoin.Base G) (Quotient.mk _ e))
    (φ : (JoinBorel.pairCohomologySystem A k q).obj
      (FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G))) :
    JoinBorel.fibreEval (JoinBorel.componentRepresentation A k q) e rfl
        ((JoinBorel.pairCohomologySystem A k q).map a.asHom φ) =
      JoinBorel.componentRepresentation A k q (JoinBorel.fundamentalGroupEquiv e a)
        (JoinBorel.fibreEval (JoinBorel.componentRepresentation A k q) e rfl φ) :=
  JoinBorel.fibreEval_componentSystem_fundamentalGroup _ e a φ

/-- **The second page with local coefficients** (p. 182) for a topological group `G`:
`E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`, where `π₀(G)` acts on `H^q(X, A; k)`. The isomorphism maps the
element represented by a cochain `x ∈ Fᵖ` with `d x ∈ Fᵖ⁺²` to the class of a cocycle `c x`. For a
singular simplex `σ` of `EG` the value of `c x` on the image of `σ` in `BG` is, after evaluation at
the initial vertex of `σ`, the class of `x` in the chart `(t, y) ↦ [σ t, y]` of `X_G` over `σ`. -/
theorem unnumbered_III_1_p182_secondPage_local_topological (A : SubMulAction G X) (p q : ℕ) :
    ∃ c : filteredCochains k (JoinBorel.singularProj A) 2 p (p + q) →ₗ[k]
        localCocycles (JoinBorel.pairCohomologySystem A k q) p,
      (∀ x, JoinBorel.localPageEquiv A k p q
        (filteredPageClass k (JoinBorel.singularProj A) 2 one_le_two p q (p + q) rfl x) =
          localClass _ p (c x)) ∧
      ∀ x (σ : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌),
        JoinBorel.fibreEval (JoinBorel.componentRepresentation A k q) (JoinBorel.initialPoint σ)
            (JoinBorel.mk_initialPoint σ)
            (LocalCoefficientSystem.cochainComplexEval (JoinBorel.pairCohomologySystem A k q) p
              ((JoinBorel.singularQuotient G).app (op ⦋p⦌) σ) (c x).1) =
          (JoinBorel.borelChart A σ).valueClass rfl (toOne one_le_two x) :=
  ⟨(JoinBorel.pairCohomologyValues A k q).valueCocycle rfl,
    (JoinBorel.pairCohomologyValues A k q).secondPageEquiv_filteredPageClass p rfl,
    fun x σ ↦ (JoinBorel.pairCohomologyValues A k q).equiv_valueCochain rfl
      (toOne one_le_two x) _ σ rfl⟩

section Naturality

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {A : SubMulAction G X} {B : SubMulAction G Y} (f : EquivariantMap G X Y)
  (hf : ∀ x ∈ A, f x ∈ B)

/-- **Naturality of the second page with local coefficients** (p. 182) for a topological group `G`.
For a `G`-map of pairs `f : (X, A) → (Y, B)` the map `E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds
to the homomorphism `Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the homomorphism `f^*`
of the local coefficients. -/
theorem unnumbered_III_1_p182_naturality_topological (p q : ℕ)
    (u : ((JoinBorel.serreTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    JoinBorel.localPageEquiv A k p q
        (((JoinBorel.serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      LocalCoefficientSystem.cohomologyCoefficientMap
        (JoinBorel.pairCohomologySystemMap A k f hf q) p (JoinBorel.localPageEquiv B k p q u) :=
  JoinBorel.localPageEquiv_naturality A f hf p q u

/-- **Naturality of the second page for a path connected group** (p. 182): the map
`E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism of singular cohomology groups
`Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the homomorphism `f^*` of the
coefficients. -/
theorem unnumbered_III_1_p182_naturality_connected [PathConnectedSpace G] (p q : ℕ)
    (u : ((JoinBorel.serreTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    JoinBorel.connectedPageEquiv A k p q
        (((JoinBorel.serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      homologyMap (((singularChains k).obj
        (TopCat.of (MilnorJoin.Base G))).linearYonedaObjMap k
          (ModuleCat.ofHom (pairCohomologyMap f hf q).hom)) p
            (JoinBorel.connectedPageEquiv B k p q u) :=
  JoinBorel.connectedPageEquiv_naturality f hf p q u

end Naturality

/-! ### Topological groups: products -/

section Products

variable {X₁ X₂ X₃ : Type}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  {A₁ : SubMulAction G X₁} {A₂ : SubMulAction G X₂} {A₃ : SubMulAction G X₃}
  (f₁ : EquivariantMap G X₃ X₁) (f₂ : EquivariantMap G X₃ X₂)
  (hf : (∀ x ∈ A₃, f₁ x ∈ A₁) ∨ ∀ x ∈ A₃, f₂ x ∈ A₂)

/-- **The differentials are derivations** (p. 182, the multiplicative properties of the spectral
sequence). Let `f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` be `G`-maps such that `f₁` maps `A₃` to `A₁` or
`f₂` maps `A₃` to `A₂`, and let `u · v ∈ E_r(X₃, A₃)` be the product of `u ∈ E_r^{p,q}(X₁, A₁)` and
`v ∈ E_r^{p',q'}(X₂, A₂)` that is represented by `f₁^* x ⌣ f₂^* y` for representing cochains `x` and
`y`. Then `d_r (u · v) = d_r u · v + (-1)^{p + q} u · d_r v`. -/
theorem unnumbered_III_1_p182_product_derivation (r : ℕ) (hr : 1 ≤ r)
    {p q p' q' R Q p₁ q₁ p₁' q₁' R₁ Q₁ : ℕ} (hR : p + p' = R) (hQ : q + q' = Q) (hp₁ : p + r = p₁)
    (hq₁ : q₁ + r = q + 1) (hp₁' : p' + r = p₁') (hq₁' : q₁' + r = q' + 1) (hR₁ : R + r = R₁)
    (hQ₁ : Q₁ + r = Q + 1)
    (u : ((JoinBorel.serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((JoinBorel.serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((JoinBorel.serreTower A₃ k).spectralSequence.page r (by exact_mod_cast hr)).d
        ((R : ℤ), (Q : ℤ)) ((R₁ : ℤ), (Q₁ : ℤ))
          (JoinBorel.serreProduct k f₁ f₂ hf r hr hR hQ u v) =
      JoinBorel.serreProduct k f₁ f₂ hf r hr (by omega : p₁ + p' = R₁) (by omega : q₁ + q' = Q₁)
          (((JoinBorel.serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) v +
        (-1 : ℤ) ^ (p + q) • JoinBorel.serreProduct k f₁ f₂ hf r hr (by omega : p + p₁' = R₁)
          (by omega : q + q₁' = Q₁) u
          (((JoinBorel.serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p' : ℤ), (q' : ℤ)) ((p₁' : ℤ), (q₁' : ℤ)) v) :=
  JoinBorel.page_d_serreProduct f₁ f₂ hf r hr hR hQ hp₁ hq₁ hp₁' hq₁' hR₁ hQ₁ u v

/-- **Products on the second page with local coefficients** (p. 182). The product
`E₂^{p,q}(X₁, A₁) × E₂^{p',q'}(X₂, A₂) → E₂^{p + p',q + q'}(X₃, A₃)` corresponds to `(-1)^{q p'}`
times the cup product `Hᵖ(BG; H^q(X₁, A₁; k)) × H^{p'}(BG; H^{q'}(X₂, A₂; k)) →
H^{p + p'}(BG; H^{q + q'}(X₃, A₃; k))` for the pairing `v ⊗ w ↦ f₁^* v ⌣ f₂^* w` of the local
coefficients. -/
theorem unnumbered_III_1_p182_product_local {p p' R q q' Q : ℕ} (hR : p + p' = R)
    (hQ : q + q' = Q)
    (u : ((JoinBorel.serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((JoinBorel.serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    JoinBorel.localPageEquiv A₃ k R Q
        (JoinBorel.serreProduct k f₁ f₂ hf 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') •
        localCupProduct (JoinBorel.pairCohomologySystemPairing k f₁ f₂ hf hQ) hR
          (JoinBorel.localPageEquiv A₁ k p q u) (JoinBorel.localPageEquiv A₂ k p' q' v) :=
  JoinBorel.localPageEquiv_serreProduct f₁ f₂ hf hR hQ u v

/-- **Products on the second page for trivial action** (p. 182). Let `G` act trivially on the
cohomology groups `H^q(X₁, A₁; k)`, `H^{q'}(X₂, A₂; k)` and `H^{q + q'}(X₃, A₃; k)`. The product on
the second page corresponds to `(-1)^{q p'}` times the cup product in singular cohomology
`Hᵖ(BG; H^q(X₁, A₁; k)) × H^{p'}(BG; H^{q'}(X₂, A₂; k)) → H^{p + p'}(BG; H^{q + q'}(X₃, A₃; k))` for
the pairing `v ⊗ w ↦ f₁^* v ⌣ f₂^* w` of the coefficients. -/
theorem unnumbered_III_1_p182_product_trivial {p p' R q q' Q : ℕ} (hR : p + p' = R)
    (hQ : q + q' = Q)
    (h₁ : ∀ (u : pairCohomology A₁ k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₁ g) q u = u)
    (h₂ : ∀ (u : pairCohomology A₂ k q') (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₂ g) q' u = u)
    (h₃ : ∀ (u : pairCohomology A₃ k Q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₃ g) Q u = u)
    (u : ((JoinBorel.serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((JoinBorel.serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    JoinBorel.trivialPageEquiv R h₃ (JoinBorel.serreProduct k f₁ f₂ hf 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • (TopCat.of (MilnorJoin.Base G)).singularCup k
        (λ_ (ModuleCat.of k k)).inv (JoinBorel.pairCohomologyPairing k f₁ f₂ hf hQ) p p' R hR
          (JoinBorel.trivialPageEquiv p h₁ u) (JoinBorel.trivialPageEquiv p' h₂ v) :=
  JoinBorel.trivialPageEquiv_serreProduct f₁ f₂ hf hR hQ h₁ h₂ h₃ u v

variable {X₁' X₂' X₃' : Type}
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂']
  [TopologicalSpace X₃'] [MulAction G X₃'] [ContinuousSMul G X₃']
  {A₁' : SubMulAction G X₁'} {A₂' : SubMulAction G X₂'} {A₃' : SubMulAction G X₃'}
  {f₁' : EquivariantMap G X₃' X₁'} {f₂' : EquivariantMap G X₃' X₂'}
  (hf' : (∀ x ∈ A₃', f₁' x ∈ A₁') ∨ ∀ x ∈ A₃', f₂' x ∈ A₂')

/-- **Naturality of the products** (p. 182). Let `h₁ : (X₁', A₁') → (X₁, A₁)`,
`h₂ : (X₂', A₂') → (X₂, A₂)` and `h₃ : (X₃', A₃') → (X₃, A₃)` be `G`-maps of pairs with
`h₁ f₁' = f₁ h₃` and `h₂ f₂' = f₂ h₃`. Then `h₃^* (u · v) = h₁^* u · h₂^* v` on all pages. -/
theorem unnumbered_III_1_p182_product_naturality (h₁ : EquivariantMap G X₁' X₁)
    (h₂ : EquivariantMap G X₂' X₂) (h₃ : EquivariantMap G X₃' X₃) (hA₁ : ∀ x ∈ A₁', h₁ x ∈ A₁)
    (hA₂ : ∀ x ∈ A₂', h₂ x ∈ A₂) (hA₃ : ∀ x ∈ A₃', h₃ x ∈ A₃)
    (e₁ : ∀ x, h₁ (f₁' x) = f₁ (h₃ x)) (e₂ : ∀ x, h₂ (f₂' x) = f₂ (h₃ x)) (r : ℕ) (hr : 1 ≤ r)
    {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((JoinBorel.serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p : ℤ), (q : ℤ)))
    (v : ((JoinBorel.serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((JoinBorel.serreSequenceMap h₃ hA₃ k).hom r (by exact_mod_cast hr)).f ((R : ℤ), (Q : ℤ))
        (JoinBorel.serreProduct k f₁ f₂ hf r hr hR hQ u v) =
      JoinBorel.serreProduct k f₁' f₂' hf' r hr hR hQ
        (((JoinBorel.serreSequenceMap h₁ hA₁ k).hom r (by exact_mod_cast hr)).f
          ((p : ℤ), (q : ℤ)) u)
        (((JoinBorel.serreSequenceMap h₂ hA₂ k).hom r (by exact_mod_cast hr)).f
          ((p' : ℤ), (q' : ℤ)) v) :=
  JoinBorel.serreSequenceMap_serreProduct f₁ f₂ hf hf' h₁ h₂ h₃ hA₁ hA₂ hA₃ e₁ e₂ r hr hR hQ u v

end Products

/-! ### Topological groups: the module structure over the cohomology of `BG` -/

section Module

variable {A : SubMulAction G X}

/-- **The pages as modules over `H^*(BG; k)`** (p. 182): for `r ≥ 2` the product
`H^s(BG; k) × E_r^{p,q}(X, A) → E_r^{s + p,q}(X, A)`, represented by `p^* a ⌣ x` for a normalized
cocycle `a` and a representing cochain `x`, satisfies `(a ⌣ b) · u = a · (b · u)` and
`1 · u = u`. -/
theorem unnumbered_III_1_p182_module (r : ℕ) (hr : 2 ≤ r) {p q : ℕ}
    (u : ((JoinBorel.serreTower A k).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    JoinBorel.classifyingAction k A r hr (zero_add p) q
        (((TopCat.of (MilnorJoin.Base G)).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).homologyπ 0
            ((TopCat.of (MilnorJoin.Base G)).constSingularCocycle k (𝟙 (ModuleCat.of k k)))) u = u ∧
      ∀ {s s' t R₁ R : ℕ} (hs : s + s' = t) (hR₁ : s' + p = R₁) (hR : t + p = R)
        (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) s)
        (b : (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) s'),
        JoinBorel.classifyingAction k A r hr hR q ((TopCat.of (MilnorJoin.Base G)).singularCup k
            (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom s s' t hs a b) u =
          JoinBorel.classifyingAction k A r hr (by omega : s + R₁ = R) q a
            (JoinBorel.classifyingAction k A r hr hR₁ q b u) :=
  ⟨JoinBorel.classifyingAction_one r hr u,
    fun hs hR₁ hR a b ↦ JoinBorel.classifyingAction_cup r hr hs hR₁ hR a b u⟩

/-- **The differentials and the module structure** (p. 182): `d_r (a · u) = (-1)^s a · d_r u` for
`a ∈ H^s(BG; k)` and `r ≥ 2`. -/
theorem unnumbered_III_1_p182_module_derivation (r : ℕ) (hr : 2 ≤ r) {s p R q p₁ q₁ R₁ : ℕ}
    (hR : s + p = R) (hp₁ : p + r = p₁) (hq₁ : q₁ + r = q + 1) (hR₁ : s + p₁ = R₁)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) s)
    (u : ((JoinBorel.serreTower A k).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    ((JoinBorel.serreTower A k).spectralSequence.page r (one_le_cast hr)).d ((R : ℤ), (q : ℤ))
        ((R₁ : ℤ), (q₁ : ℤ)) (JoinBorel.classifyingAction k A r hr hR q a u) =
      (-1 : ℤ) ^ s • JoinBorel.classifyingAction k A r hr hR₁ q₁ a
        (((JoinBorel.serreTower A k).spectralSequence.page r (one_le_cast hr)).d
          ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) :=
  JoinBorel.page_d_classifyingAction r hr hR hp₁ hq₁ hR₁ a u

/-- **The module structure on the second page with local coefficients** (p. 182). The isomorphism
`E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` maps the product of `a ∈ H^s(BG; k)` and `u` to the cup product of
`a` with the image of `u`, for the scalar multiplication of `k` on the local coefficients. -/
theorem unnumbered_III_1_p182_module_local {s p R q : ℕ} (hR : s + p = R)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) s)
    (u : ((JoinBorel.serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    JoinBorel.localPageEquiv A k R q (JoinBorel.classifyingAction k A 2 le_rfl hR q a u) =
      localCupProduct (L₁ := (LocalCoefficientSystem.constantFunctor
          (TopCat.of (MilnorJoin.Base G))).obj (ModuleCat.of k k))
        (λ_ (JoinBorel.pairCohomologySystem A k q)).hom hR
          (constantCohomologyEquiv (TopCat.of (MilnorJoin.Base G)) (ModuleCat.of k k) s a)
          (JoinBorel.localPageEquiv A k p q u) :=
  JoinBorel.localPageEquiv_classifyingAction hR a u

/-- **The module structure on the second page for trivial action** (p. 182). If `G` acts trivially
on `H^q(X, A; k)`, the isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with singular cohomology maps
the product of `a ∈ H^s(BG; k)` and `u` to the cup product of `a` with the image of `u`. -/
theorem unnumbered_III_1_p182_module_trivial {s p R q : ℕ} (hR : s + p = R)
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) s)
    (u : ((JoinBorel.serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    JoinBorel.trivialPageEquiv R h (JoinBorel.classifyingAction k A 2 le_rfl hR q a u) =
      (TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ (ModuleCat.of k k)).inv
        (λ_ (ModuleCat.of k (pairCohomology A k q))).hom s p R hR a
          (JoinBorel.trivialPageEquiv p h u) :=
  JoinBorel.trivialPageEquiv_classifyingAction hR h a u

/-- **Local coefficients and trivial action** (p. 182). If `G` acts trivially on `H^q(X, A; k)`, the
system of local coefficients on `BG` is isomorphic to the constant system `H^q(X, A; k)`, by the
values of the equivariant functions, and the isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with
local coefficients agrees with the isomorphism for singular cohomology. -/
theorem unnumbered_III_1_p182_local_eq_trivial (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    (u : ((JoinBorel.serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    LocalCoefficientSystem.cohomologyCoefficientMap
        (JoinBorel.componentSystemTrivialIso (JoinBorel.componentRepresentation A k q)
          (JoinBorel.componentRepresentation_eq_self h)).hom p
            (JoinBorel.localPageEquiv A k p q u) =
      constantCohomologyEquiv (TopCat.of (MilnorJoin.Base G))
        (ModuleCat.of k (pairCohomology A k q)) p (JoinBorel.trivialPageEquiv p h u) :=
  JoinBorel.localPageEquiv_trivial p h u

end Module

end Topological

end TomDieck
