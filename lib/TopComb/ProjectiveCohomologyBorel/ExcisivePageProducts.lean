module

public import TopComb.ProjectiveCohomologyBorel.SmallBorelPairs
public import TopComb.SerreSecondPageNatural.BorelLocalProducts

/-!
# Products of the pages for excisive pairs

Let `G` be a topological group, let `A₁ ⊆ X₁`, `A₂ ⊆ X₂` and `A₃ ⊆ X₃` be invariant subsets of
`G`-spaces and let `f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` be `G`-maps. Let `B₁`, `B₂ ⊆ A₃` be invariant
subsets with `f₁ (B₁) ⊆ A₁` and `f₂ (B₂) ⊆ A₂` which form an excisive pair for `A₃`
(`TopComb.JoinBorel.IsFibreExcisive`); examples are open subsets `B₁`, `B₂` of `A₃ = B₁ ∪ B₂`. For
`X₁ = X₂ = X₃ = X` and `f₁ = f₂ = id` this is the situation of the relative cup product
`H*(X, A₁) ⊗ H*(X, A₂) → H*(X, A₁ ∪ A₂)`. For `X₃ = X₁ × X₂`, `B₁ = A₁ × X₂` and `B₂ = X₁ × A₂`
it is the one of the exterior product.

The products `(x, y) ↦ f₁^* x ⌣ f₂^* y` of cochains vanish on the simplices that lie in `B₁` or in
`B₂`. They define products

`E_r^{p,q}(X₁, A₁) × E_r^{p',q'}(X₂, A₂) → E_r^{p + p',q + q'}(X₃, A₃)`, `r ≥ 1`,

of the pages of the Leray–Serre spectral sequences of the Borel constructions.

* `TopComb.JoinBorel.excisivePageProduct`: the products;
* `TopComb.JoinBorel.page_d_excisivePageProduct`: the differentials are derivations;
* `TopComb.JoinBorel.serreSequenceMap_excisivePageProduct`: the pullback of the product to a pair
  `(X₃', A₃')` for which `A₃'` is mapped to `B₁` or to `B₂` is the product
  `TopComb.JoinBorel.serreProduct`; for `(X₃', A₃') = (X₃, B₂)` or `(X₃, ∅)` this describes the
  restrictions of the product, and `TopComb.JoinBorel.excisivePageProduct_eq_serreProduct` is the
  case in which both products are defined;
* `TopComb.JoinBorel.excisiveFibreProduct`: the product `H^q(X₁, A₁) × H^{q'}(X₂, A₂) →
  H^{q + q'}(X₃, A₃)` in the cohomology of the fibres;
* `TopComb.JoinBorel.trivialPageEquiv_excisivePageProduct`: for trivial action on the cohomology of
  the fibres the product on the second page is `(-1)^{q p'}` times the cup product in the cohomology
  of `BG` for this pairing of the coefficients.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182, and III.(1.5).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X₁ X₂ X₃ : Type}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  {A₁ : SubMulAction G X₁} {A₂ : SubMulAction G X₂} {A₃ B₁ B₂ : SubMulAction G X₃}
  (f₁ : EquivariantMap G X₃ X₁) (f₂ : EquivariantMap G X₃ X₂)
  (hf₁ : ∀ x ∈ B₁, f₁ x ∈ A₁) (hf₂ : ∀ x ∈ B₂, f₂ x ∈ A₂) {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### The maps that define the products -/

omit [IsTopologicalGroup G] [ContinuousSMul G X₁] [ContinuousSMul G X₃] in
theorem mapsTo_induced_subspaceRange {A : SubMulAction G X₁} {B : SubMulAction G X₃}
    (f : EquivariantMap G X₃ X₁) (h : ∀ x ∈ B, f x ∈ A) :
    Set.MapsTo (induced f) (subspaceRange B) (subspaceRange A) := by
  intro z hz
  induction z using Quotient.inductionOn with | _ z
  exact (mk_mem_range_incl A (z.1, f z.2)).2 (h _ ((mk_mem_range_incl B z).1 hz))

/-- The products of the singular cochains of `((X₁)_G, (A₁)_G)` and `((X₂)_G, (A₂)_G)` vanish on the
simplices of `(X₃)_G` that lie in `(B₁)_G` or in `(B₂)_G`. -/
def smallProductMaps :
    PairProduct (singularPair A₁) (singularPair A₂) (smallBorelPair B₁ B₂) where
  fst := TopCat.toSSet.map (TopCat.ofHom (induced f₁))
  snd := TopCat.toSSet.map (TopCat.ofHom (induced f₂))
  mem ρ hρ := by
    obtain ⟨i, hi⟩ := mem_pairSub_smallPair.1 hρ
    fin_cases i
    · exact Or.inl (mem_pairSub_toSSetPair.2 fun t ↦ mapsTo_induced_subspaceRange f₁ hf₁ (hi t))
    · exact Or.inr (mem_pairSub_toSSetPair.2 fun t ↦ mapsTo_induced_subspaceRange f₂ hf₂ (hi t))

omit [ContinuousSMul G X₃] in
theorem smallProductMaps_isOver : (smallProductMaps f₁ f₂ hf₁ hf₂).IsOver (singularProj A₁)
    (singularProj A₂) (smallProj B₁ B₂) where
  fst_comp := (TopCat.toSSet.map_comp _ _).symm.trans
    (congrArg (fun g ↦ TopCat.toSSet.map (TopCat.ofHom g)) (proj_comp_induced f₁))
  snd_comp := (TopCat.toSSet.map_comp _ _).symm.trans
    (congrArg (fun g ↦ TopCat.toSSet.map (TopCat.ofHom g)) (proj_comp_induced f₂))

/-- The products of the singular cochains of `(X₁, A₁)` and `(X₂, A₂)` vanish on the simplices of
`X₃` that lie in `B₁` or in `B₂`. -/
def smallFibreProductMaps :
    PairProduct (singularFibre A₁) (singularFibre A₂) (smallFibrePair B₁ B₂) where
  fst := TopCat.toSSet.map (TopCat.ofHom f₁.toContinuousMap)
  snd := TopCat.toSSet.map (TopCat.ofHom f₂.toContinuousMap)
  mem ρ hρ := by
    obtain ⟨i, hi⟩ := mem_pairSub_smallPair.1 hρ
    fin_cases i
    · exact Or.inl (mem_pairSub_toSSetPair.2 fun t ↦ ⟨⟨_, hf₁ _ (hi t)⟩, rfl⟩)
    · exact Or.inr (mem_pairSub_toSSetPair.2 fun t ↦ ⟨⟨_, hf₂ _ (hi t)⟩, rfl⟩)

/-- The charts are compatible with the products. -/
theorem smallChartSystem_isProduct (h : IsFibreExcisive k B₁ B₂ A₃) :
    ChartSystem.IsProduct (smallProductMaps f₁ f₂ hf₁ hf₂) (smallFibreProductMaps f₁ f₂ hf₁ hf₂)
      (chartSystem A₁ k) (chartSystem A₂ k) (smallComparison h).chartSystem where
  fst e := ⟨e, rfl, borelChart_induced (A₃ := B₁) f₁ e⟩
  snd e := ⟨e, rfl, borelChart_induced (A₃ := B₁) f₂ e⟩

/-! ### Products on the pages -/

/-- **The products on the pages of the Leray–Serre spectral sequences for excisive pairs**
`E_r^{p,q}(X₁, A₁) × E_r^{p',q'}(X₂, A₂) → E_r^{p + p',q + q'}(X₃, A₃)`, `r ≥ 1`, for `G`-maps
`f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` and an excisive pair `B₁`, `B₂` for `A₃` with `f₁ (B₁) ⊆ A₁` and
`f₂ (B₂) ⊆ A₂`. -/
def excisivePageProduct (h : IsFibreExcisive k B₁ B₂ A₃) (r : ℕ) (hr : 1 ≤ r)
    {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q) :
    ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ))
      →ₗ[k] ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
        ((p' : ℤ), (q' : ℤ)) →ₗ[k]
      ((serreTower A₃ k).spectralSequence.page r (by exact_mod_cast hr)).X ((R : ℤ), (Q : ℤ)) :=
  (PairProduct.pageProduct (smallProductMaps_isOver f₁ f₂ hf₁ hf₂) r hr hR hQ).compr₂
    (smallPageEquiv r hr R Q h).symm.toLinearMap

/-- The image of the product in the spectral sequence of the pair `B₁`, `B₂` is represented by the
products of cochains. -/
theorem smallPageEquiv_excisivePageProduct (h : IsFibreExcisive k B₁ B₂ A₃) (r : ℕ) (hr : 1 ≤ r)
    {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    smallPageEquiv r hr R Q h (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v) =
      PairProduct.pageProduct (smallProductMaps_isOver f₁ f₂ hf₁ hf₂) r hr hR hQ u v :=
  (smallPageEquiv r hr R Q h).apply_symm_apply _

/-- **The product in terms of cochains.** Let `z` be a cochain of `((X₃)_G, (A₃)_G)` whose values
are those of `f₁^* x ⌣ f₂^* y`. Then the product of the elements represented by `x` and `y` is
represented by `z`. -/
theorem excisivePageProduct_filteredPageClass (h : IsFibreExcisive k B₁ B₂ A₃) (r : ℕ)
    (hr : 1 ≤ r) {p q p' q' R Q n n' N : ℕ} (hR : p + p' = R) (hQ : q + q' = Q) (hn : p + q = n)
    (hn' : p' + q' = n') (hN : n + n' = N) (hN' : R + Q = N)
    (x : filteredCochains k (singularProj A₁) r p n)
    (y : filteredCochains k (singularProj A₂) r p' n')
    (z : filteredCochains k (singularProj A₃) r R N)
    (hz : z.1 = (smallProductMaps f₁ f₂ hf₁ hf₂).cochain hN x.1 y.1) :
    excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ
        (filteredPageClass k (singularProj A₁) r hr p q n hn x)
        (filteredPageClass k (singularProj A₂) r hr p' q' n' hn' y) =
      filteredPageClass k (singularProj A₃) r hr R Q N hN' z := by
  refine (smallPageEquiv r hr R Q h).injective ?_
  rw [smallPageEquiv_excisivePageProduct, smallPageEquiv_filteredPageClass,
    PairProduct.pageProduct_filteredPageClass _ r hr hR hQ hn hn' hN hN']
  refine congrArg _ (Subtype.ext (hz.symm.trans ?_))
  rw [filteredPull_coe, smallToBorel_right]
  rfl

/-- **The differentials are derivations**: `d_r (u · v) = d_r u · v + (-1)^{p + q} u · d_r v` for
`u ∈ E_r^{p,q}(X₁, A₁)` and `v ∈ E_r^{p',q'}(X₂, A₂)`. -/
theorem page_d_excisivePageProduct (h : IsFibreExcisive k B₁ B₂ A₃) (r : ℕ) (hr : 1 ≤ r)
    {p q p' q' R Q p₁ q₁ p₁' q₁' R₁ Q₁ : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (hp₁ : p + r = p₁) (hq₁ : q₁ + r = q + 1)
    (hp₁' : p' + r = p₁') (hq₁' : q₁' + r = q' + 1) (hR₁ : R + r = R₁) (hQ₁ : Q₁ + r = Q + 1)
    (u : ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((serreTower A₃ k).spectralSequence.page r (by exact_mod_cast hr)).d ((R : ℤ), (Q : ℤ))
        ((R₁ : ℤ), (Q₁ : ℤ)) (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v) =
      excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr (by omega : p₁ + p' = R₁) (by omega : q₁ + q' = Q₁)
          (((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) v +
        (-1 : ℤ) ^ (p + q) • excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr (by omega : p + p₁' = R₁)
          (by omega : q + q₁' = Q₁) u
          (((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p' : ℤ), (q' : ℤ)) ((p₁' : ℤ), (q₁' : ℤ)) v) := by
  have hc := ConcreteCategory.congr_hom (((skeletalSequenceMap k
    (smallToBorel h.left_le h.right_le) (smallComparison h).comp_eq).hom r
      (by exact_mod_cast hr)).comm ((R : ℤ), (Q : ℤ)) ((R₁ : ℤ), (Q₁ : ℤ)))
        (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v)
  refine (smallPageEquiv r hr R₁ Q₁ h).injective ?_
  rw [map_add, map_zsmul, smallPageEquiv_excisivePageProduct, smallPageEquiv_excisivePageProduct]
  refine hc.symm.trans (Eq.trans ?_ (PairProduct.page_d_pageProduct
    (smallProductMaps_isOver f₁ f₂ hf₁ hf₂) r hr hR hQ hp₁ hq₁ hp₁' hq₁' hR₁ hQ₁ u v))
  exact congrArg _ (smallPageEquiv_excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v)

/-! ### Restrictions of the product -/

section Restriction

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A : SubMulAction G X} (g : EquivariantMap G X X₃)

omit [ContinuousSMul G X₃] in
/-- A `G`-map `g : X → X₃` which maps `A` to `B₁` or to `B₂` defines a map of `(X_G, A_G)` to the
pair of simplicial sets for `B₁` and `B₂`. -/
theorem exists_inducedToSmall (hg : (∀ x ∈ A, g x ∈ B₁) ∨ ∀ x ∈ A, g x ∈ B₂) :
    ∃ Ψ : singularPair A ⟶ smallBorelPair B₁ B₂,
      Ψ.right = TopCat.toSSet.map (TopCat.ofHom (induced g)) := by
  have key {B : SubMulAction G X₃} (h : ∀ x ∈ A, g x ∈ B) (i : Fin 2)
      (hB : subspaceRange B ⊆ ![subspaceRange B₁, subspaceRange B₂] i) :
      ∃ Ψ : singularPair A ⟶ smallBorelPair B₁ B₂,
        Ψ.right = TopCat.toSSet.map (TopCat.ofHom (induced g)) := by
    refine ⟨TopPair.toSSetPair.map (rangeIso A).hom ≫ TopPair.toSSetPair.map
      (TopPair.ofSubsetMap (TopCat.ofHom (induced g)) (mapsTo_induced_subspaceRange g h)) ≫
        pairToSmall _ hB, ?_⟩
    have h₁ : (TopPair.toSSetPair.map (rangeIso A).hom).right = 𝟙 _ :=
      (congrArg TopCat.toSSet.map (TopCat.ext fun x ↦
        TopPair.isoOfSubsetRange_hom_fst_apply (pair A) x)).trans (TopCat.toSSet.map_id _)
    have h₂ := congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst (TopCat.ofHom (induced g))
      (mapsTo_induced_subspaceRange g h))
    exact (congrArg₂ (fun a b ↦ a ≫ b ≫ 𝟙 _) h₁ h₂).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rcases hg with h | h
  · exact key h 0 Set.Subset.rfl
  · exact key h 1 Set.Subset.rfl

variable {f₁ f₂}

/-- **The restrictions of the product.** Let `g : (X, A) → (X₃, A₃)` be a `G`-map of pairs which
maps `A` to `B₁` or to `B₂`, and let `g₁ = f₁ g` and `g₂ = f₂ g`. Then `g^* (u · v)` is the product
`TopComb.JoinBorel.serreProduct` of `u` and `v` for `g₁` and `g₂`. For the identity of `X₃` and
`A = B₂` this is the restriction to the pages of `(X₃, B₂)`, and for `A = ∅` the restriction to
those of `X₃`. -/
theorem serreSequenceMap_excisivePageProduct (h : IsFibreExcisive k B₁ B₂ A₃)
    (hgA : ∀ x ∈ A, g x ∈ A₃) (hg : (∀ x ∈ A, g x ∈ B₁) ∨ ∀ x ∈ A, g x ∈ B₂)
    {g₁ : EquivariantMap G X X₁} {g₂ : EquivariantMap G X X₂} (e₁ : ∀ x, g₁ x = f₁ (g x))
    (e₂ : ∀ x, g₂ x = f₂ (g x)) (hg' : (∀ x ∈ A, g₁ x ∈ A₁) ∨ ∀ x ∈ A, g₂ x ∈ A₂) (r : ℕ)
    (hr : 1 ≤ r) {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((serreSequenceMap g hgA k).hom r (by exact_mod_cast hr)).f ((R : ℤ), (Q : ℤ))
        (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v) =
      serreProduct k g₁ g₂ hg' r hr hR hQ u v := by
  obtain ⟨Ψ, hΨ⟩ := exists_inducedToSmall g hg
  have hΨ' : Ψ.right ≫ smallProj B₁ B₂ = singularProj A := by
    rw [hΨ]
    exact (TopCat.toSSet.map_comp _ _).symm.trans
      (congrArg (fun g ↦ TopCat.toSSet.map (TopCat.ofHom g)) (proj_comp_induced g))
  have hw : ((serreSequenceMap g hgA k).hom r (by exact_mod_cast hr)).f ((R : ℤ), (Q : ℤ))
        (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v) =
      ((skeletalSequenceMap k Ψ hΨ').hom r (by exact_mod_cast hr)).f ((R : ℤ), (Q : ℤ))
        (PairProduct.pageProduct (smallProductMaps_isOver f₁ f₂ hf₁ hf₂) r hr hR hQ u v) := by
    rw [← smallPageEquiv_excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v]
    obtain ⟨z, hz⟩ := surjective_filteredPageClass k (singularProj A₃) r hr R Q _ rfl
      (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v)
    rw [← hz, smallPageEquiv_filteredPageClass, serreSequenceMap_filteredPageClass,
      skeletalSequenceMap_filteredPageClass]
    refine congrArg _ (Subtype.ext ?_)
    have h₁ : (singularInduced g hgA).right = Ψ.right ≫ (smallToBorel h.left_le h.right_le).right :=
      (congrArg TopCat.toSSet.map (inducedPair_fst A A₃ g hgA)).trans (hΨ.symm.trans (by
        rw [smallToBorel_right]
        exact (Category.comp_id _).symm))
    exact congrArg (fun φ : (singularPair A).right ⟶ (singularPair A₃).right ↦ z.1 ∘ φ.app _) h₁
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k (singularProj A₁) r hr p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k (singularProj A₂) r hr p' q' _ rfl v
  have hc {Y : Type} [TopologicalSpace Y] [MulAction G Y] {f : EquivariantMap G X₃ Y}
      {f' : EquivariantMap G X Y} (e : ∀ x, f' x = f (g x)) :
      TopCat.toSSet.map (TopCat.ofHom (induced f')) =
        TopCat.toSSet.map (TopCat.ofHom (induced g)) ≫
          TopCat.toSSet.map (TopCat.ofHom (induced f)) := by
    refine Eq.trans (congrArg TopCat.toSSet.map (TopCat.ext fun z ↦ ?_))
      (TopCat.toSSet.map_comp _ _)
    induction z using Quotient.inductionOn with
    | h z => exact congrArg (fun y ↦ (Quotient.mk _ (z.1, y) : Space G Y)) (e z.2)
  have hM : PairProduct.IsMap (borelProductMaps g₁ g₂ hg') (smallProductMaps f₁ f₂ hf₁ hf₂)
      (𝟙 (singularPair A₁)) (𝟙 (singularPair A₂)) Ψ :=
    ⟨(Category.comp_id _).trans ((hc e₁).trans (congrArg (· ≫ _) hΨ.symm)),
      (Category.comp_id _).trans ((hc e₂).trans (congrArg (· ≫ _) hΨ.symm))⟩
  rw [hw, PairProduct.pageProduct_filteredPageClass _ r hr hR hQ rfl rfl rfl (by omega),
    skeletalSequenceMap_filteredPageClass,
    serreProduct_filteredPageClass g₁ g₂ hg' r hr hR hQ rfl rfl rfl (by omega)]
  exact congrArg _ (Subtype.ext (PairProduct.cochain_comp hM rfl x.1 y.1))

/-- If `A₃ = B₁` or `A₃ = B₂`, then `f₁` maps `A₃` to `A₁` or `f₂` maps `A₃` to `A₂`, and the
product is `TopComb.JoinBorel.serreProduct`. -/
theorem excisivePageProduct_eq_serreProduct (h : IsFibreExcisive k B₁ B₂ A₃)
    (hA : A₃ ≤ B₁ ∨ A₃ ≤ B₂) (hf : (∀ x ∈ A₃, f₁ x ∈ A₁) ∨ ∀ x ∈ A₃, f₂ x ∈ A₂) (r : ℕ)
    (hr : 1 ≤ r) {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (u : ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v =
      serreProduct k f₁ f₂ hf r hr hR hQ u v := by
  have hi : ∀ x ∈ A₃, EquivariantMap.id G X₃ x ∈ A₃ := fun _ hx ↦ hx
  refine Eq.trans ?_ (serreSequenceMap_excisivePageProduct hf₁ hf₂ (EquivariantMap.id G X₃) h
    hi hA (fun _ ↦ rfl) (fun _ ↦ rfl) hf r hr hR hQ u v)
  obtain ⟨z, hz⟩ := surjective_filteredPageClass k (singularProj A₃) r hr R Q _ rfl
    (excisivePageProduct f₁ f₂ hf₁ hf₂ h r hr hR hQ u v)
  rw [← hz, serreSequenceMap_filteredPageClass]
  refine congrArg _ (Subtype.ext ?_)
  have h₁ : (singularInduced (EquivariantMap.id G X₃) hi).right = 𝟙 (singularPair A₃).right :=
    (congrArg TopCat.toSSet.map ((inducedPair_fst A₃ A₃ _ hi).trans
      (congrArg TopCat.ofHom induced_id))).trans (TopCat.toSSet.map_id _)
  exact (congrArg (fun φ : (singularPair A₃).right ⟶ (singularPair A₃).right ↦ z.1 ∘ φ.app _)
    h₁).symm

end Restriction

end TopComb.JoinBorel
