module

public import TopComb.SerreSecondPageNatural.BaseModule
public import TopComb.SerreSecondPageNatural.BorelNaturality

/-!
# Products in the Leray–Serre spectral sequence of the Borel construction

Let `G` be a topological group, let `A₁ ⊆ X₁`, `A₂ ⊆ X₂` and `A₃ ⊆ X₃` be invariant subsets of
`G`-spaces and let `f₁ : X₃ → X₁` and `f₂ : X₃ → X₂` be `G`-maps such that `f₁` maps `A₃` to `A₁` or
`f₂` maps `A₃` to `A₂`. The products `(x, y) ↦ f₁^* x ⌣ f₂^* y` define

* products of the pages of the spectral sequences
  `E_r^{p,q}(X₁, A₁) × E_r^{p',q'}(X₂, A₂) → E_r^{p + p',q + q'}(X₃, A₃)`
  (`TopComb.JoinBorel.serreProduct`) with `d_r (u · v) = d_r u · v + (-1)^{p + q} u · d_r v`
  (`TopComb.JoinBorel.page_d_serreProduct`);
* products of the cohomology of the fibres (`TopComb.JoinBorel.pairCohomologyProduct`).

If `G` acts trivially on the cohomology of the fibres, the product on the second page is
`(-1)^{q p'}` times the cup product in the cohomology of `BG` with the pairing
`H^q(X₁, A₁) ⊗ H^{q'}(X₂, A₂) → H^{q + q'}(X₃, A₃)` of the coefficients
(`TopComb.JoinBorel.trivialPageEquiv_serreProduct`).

The cohomology of `BG` acts on the pages, `r ≥ 2` (`TopComb.JoinBorel.classifyingAction`), and for
trivial action on the cohomology of the fibre the action on the second page is the cup product
(`TopComb.JoinBorel.trivialPageEquiv_classifyingAction`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### Comparison with the cup product of absolute and relative cohomology -/

section Cup

/-- The class of a relative cocycle in the cohomology of the space is given by the same values. -/
theorem isClassOfValues_singularCohomologyπ {P : TopPair.{0}} {p : ℕ}
    (z : relCocycles k (TopPair.toSSetPair.obj P) p) :
    IsClassOfValues (Y := P.fst) (P.singularCohomologyπ kk k kk p (relClass k _ p z)) z.1 := by
  obtain ⟨y, hy⟩ := exists_relValues_eq z.2.1
  have hy' : (relCochains k (TopPair.toSSetPair.obj P)).d p (p + 1) y = 0 :=
    (relValues_mem_relCocycles_iff y).1 (hy ▸ z.2)
  have hz : relClass k _ p z = kerClass y hy' :=
    (congrArg _ (Subtype.ext hy.symm)).trans (relClass_relValues y hy')
  let f := (P.singularCochainComplexShortComplex kk k kk).f
  refine ⟨f.f p y, d_f_eq_zero f hy', ?_, ?_⟩
  · exact (relValues_eq_cochainValuesEquiv y).symm.trans hy
  · rw [hz]
    exact (homologyMap_kerClass f y hy').symm

/-- **Comparison with the cup product.** Let `g : X → X₁` be a map and `A ⊆ X`, `A₁ ⊆ X₁` subsets.
The product `Hᵖ(X₁, A₁) × H^q(X, A) → Hⁿ(X, A)` of the classes `v` and `w` is `g^* v ⌣ w`, the cup
product of an absolute and a relative class. -/
theorem relProduct_eq_pullbackCup {P₁ P : TopPair.{0}} (g : P.fst ⟶ P₁.fst)
    (m : PairProduct (TopPair.toSSetPair.obj P₁) (TopPair.toSSetPair.obj P)
      (TopPair.toSSetPair.obj P)) (hm₁ : m.fst = TopCat.toSSet.map g) (hm₂ : m.snd = 𝟙 _)
    {p q n : ℕ} (h : p + q = n) (v : P₁.singularCohomology kk k kk p)
    (w : P.singularCohomology kk k kk q) :
    m.relProduct h v w = P.pullbackCup kk g q p n h w (P₁.singularCohomologyπ kk k kk p v) := by
  obtain ⟨x, rfl⟩ := surjective_relClass (P := TopPair.toSSetPair.obj P₁) v
  obtain ⟨z, rfl⟩ := surjective_relClass (P := TopPair.toSSetPair.obj P) w
  refine (m.relProduct_relClass h x z).trans (Eq.trans ?_
    (pullbackCup_relClass g h (isClassOfValues_singularCohomologyπ x) x.2.2 z).symm)
  refine congrArg _ (Subtype.ext ?_)
  change faceProduct p q n h (x.1 ∘ m.fst.app _) (z.1 ∘ m.snd.app _) =
    faceProduct p q n h (x.1 ∘ (TopCat.toSSet.map g).app _) z.1
  rw [hm₁, hm₂]
  rfl

end Cup

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X₁ X₂ X₃ : Type}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  {A₁ : SubMulAction G X₁} {A₂ : SubMulAction G X₂} {A₃ : SubMulAction G X₃}
  (f₁ : EquivariantMap G X₃ X₁) (f₂ : EquivariantMap G X₃ X₂)
  (hf : (∀ x ∈ A₃, f₁ x ∈ A₁) ∨ ∀ x ∈ A₃, f₂ x ∈ A₂)

/-! ### The maps that define the products -/

/-- The products of the singular cochains of `((X₁)_G, (A₁)_G)` and `((X₂)_G, (A₂)_G)` with values
in the cochains of `((X₃)_G, (A₃)_G)`. -/
def borelProductMaps : PairProduct (singularPair A₁) (singularPair A₂) (singularPair A₃) where
  fst := TopCat.toSSet.map (TopCat.ofHom (induced f₁))
  snd := TopCat.toSSet.map (TopCat.ofHom (induced f₂))
  mem ρ hρ := hf.imp
    (fun h ↦ by
      rw [← inducedPair_fst A₃ A₁ f₁ h]
      exact right_app_mem_pairSub (singularInduced f₁ h) hρ)
    (fun h ↦ by
      rw [← inducedPair_fst A₃ A₂ f₂ h]
      exact right_app_mem_pairSub (singularInduced f₂ h) hρ)

theorem borelProductMaps_isOver : (borelProductMaps f₁ f₂ hf).IsOver (singularProj A₁)
    (singularProj A₂) (singularProj A₃) where
  fst_comp := (TopCat.toSSet.map_comp _ _).symm.trans
    (congrArg (fun g ↦ TopCat.toSSet.map (TopCat.ofHom g)) (proj_comp_induced f₁))
  snd_comp := (TopCat.toSSet.map_comp _ _).symm.trans
    (congrArg (fun g ↦ TopCat.toSSet.map (TopCat.ofHom g)) (proj_comp_induced f₂))

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X₁] [ContinuousSMul G X₃] in
theorem toSSet_map_mem_pairSub {f : EquivariantMap G X₃ X₁} (h : ∀ x ∈ A₃, f x ∈ A₁) {n : ℕ}
    {ρ : (singularFibre A₃).right _⦋n⦌} (hρ : ρ ∈ (pairSub (singularFibre A₃)).obj (op ⦋n⦌)) :
    (TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap)).app _ ρ ∈
      (pairSub (singularFibre A₁)).obj (op ⦋n⦌) := by
  refine mem_pairSub_toSSetPair.2 fun t ↦ ?_
  obtain ⟨a, ha⟩ := mem_pairSub_toSSetPair.1 hρ t
  exact ⟨⟨f a.1, h _ a.2⟩, congrArg f ha⟩

/-- The products of the singular cochains of `(X₁, A₁)` and `(X₂, A₂)` with values in the cochains
of `(X₃, A₃)`. -/
def fibreProductMaps : PairProduct (singularFibre A₁) (singularFibre A₂) (singularFibre A₃) where
  fst := TopCat.toSSet.map (TopCat.ofHom f₁.toContinuousMap)
  snd := TopCat.toSSet.map (TopCat.ofHom f₂.toContinuousMap)
  mem _ hρ := hf.imp (fun h ↦ toSSet_map_mem_pairSub h hρ) fun h ↦ toSSet_map_mem_pairSub h hρ

/-- The map `(X₃)_G → (X₁)_G` in the charts: `[e(t), x] ↦ [e(t), f x]`. -/
theorem borelChart_induced (f : EquivariantMap G X₃ X₁) {p : ℕ}
    (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    (borelChart A₃ e).toHom ≫ TopCat.toSSet.map (TopCat.ofHom (induced f)) =
      Δ[p] ◁ TopCat.toSSet.map (TopCat.ofHom f.toContinuousMap) ≫ (borelChart A₁ e).toHom := by
  ext n z
  exact (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t ↦ rfl)

variable (k) in
/-- The chart systems are compatible with the products. -/
theorem chartSystem_isProduct : ChartSystem.IsProduct (borelProductMaps f₁ f₂ hf)
    (fibreProductMaps f₁ f₂ hf) (chartSystem A₁ k) (chartSystem A₂ k) (chartSystem A₃ k) where
  fst e := ⟨e, rfl, borelChart_induced f₁ e⟩
  snd e := ⟨e, rfl, borelChart_induced f₂ e⟩

/-! ### Products on the pages -/

variable (k) in
/-- **The products on the pages of the Leray–Serre spectral sequences**
`E_r^{p,q}(X₁, A₁) × E_r^{p',q'}(X₂, A₂) → E_r^{p + p',q + q'}(X₃, A₃)`, `r ≥ 1`: the product of the
elements represented by the cochains `x` and `y` is represented by `f₁^* x ⌣ f₂^* y`. -/
def serreProduct (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q) :
    ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ))
      →ₗ[k] ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
        ((p' : ℤ), (q' : ℤ)) →ₗ[k]
      ((serreTower A₃ k).spectralSequence.page r (by exact_mod_cast hr)).X ((R : ℤ), (Q : ℤ)) :=
  PairProduct.pageProduct (borelProductMaps_isOver f₁ f₂ hf) r hr hR hQ

/-- The products on the pages are given by the products of the representing cochains. -/
theorem serreProduct_filteredPageClass (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q n n' N : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (h : p + q = n) (h' : p' + q' = n') (hN : n + n' = N)
    (hN' : R + Q = N) (x : filteredCochains k (singularProj A₁) r p n)
    (y : filteredCochains k (singularProj A₂) r p' n') :
    serreProduct k f₁ f₂ hf r hr hR hQ
        (filteredPageClass k (singularProj A₁) r hr p q n h x)
        (filteredPageClass k (singularProj A₂) r hr p' q' n' h' y) =
      filteredPageClass k (singularProj A₃) r hr R Q N hN'
        (PairProduct.filteredProduct (borelProductMaps_isOver f₁ f₂ hf) r hR hN x y) :=
  PairProduct.pageProduct_filteredPageClass _ r hr hR hQ h h' hN hN' x y

/-- **The differentials are derivations**: `d_r (u · v) = d_r u · v + (-1)^{p + q} u · d_r v` for
`u ∈ E_r^{p,q}(X₁, A₁)` and `v ∈ E_r^{p',q'}(X₂, A₂)`. -/
theorem page_d_serreProduct (r : ℕ) (hr : 1 ≤ r) {p q p' q' R Q p₁ q₁ p₁' q₁' R₁ Q₁ : ℕ}
    (hR : p + p' = R) (hQ : q + q' = Q) (hp₁ : p + r = p₁) (hq₁ : q₁ + r = q + 1)
    (hp₁' : p' + r = p₁') (hq₁' : q₁' + r = q' + 1) (hR₁ : R + r = R₁) (hQ₁ : Q₁ + r = Q + 1)
    (u : ((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).X
      ((p' : ℤ), (q' : ℤ))) :
    ((serreTower A₃ k).spectralSequence.page r (by exact_mod_cast hr)).d ((R : ℤ), (Q : ℤ))
        ((R₁ : ℤ), (Q₁ : ℤ)) (serreProduct k f₁ f₂ hf r hr hR hQ u v) =
      serreProduct k f₁ f₂ hf r hr (by omega : p₁ + p' = R₁) (by omega : q₁ + q' = Q₁)
          (((serreTower A₁ k).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) v +
        (-1 : ℤ) ^ (p + q) • serreProduct k f₁ f₂ hf r hr (by omega : p + p₁' = R₁)
          (by omega : q + q₁' = Q₁) u
          (((serreTower A₂ k).spectralSequence.page r (by exact_mod_cast hr)).d
            ((p' : ℤ), (q' : ℤ)) ((p₁' : ℤ), (q₁' : ℤ)) v) :=
  PairProduct.page_d_pageProduct _ r hr hR hQ hp₁ hq₁ hp₁' hq₁' hR₁ hQ₁ u v

/-! ### Products on the second page for trivial action -/

variable (k) in
/-- **The product in the cohomology of the fibres** `H^q(X₁, A₁; k) × H^{q'}(X₂, A₂; k) →
H^{q + q'}(X₃, A₃; k)`, `(v, w) ↦ f₁^* v ⌣ f₂^* w`. -/
def pairCohomologyProduct {q q' Q : ℕ} (hQ : q + q' = Q) :
    pairCohomology A₁ k q →ₗ[k] pairCohomology A₂ k q' →ₗ[k] pairCohomology A₃ k Q :=
  (fibreProductMaps f₁ f₂ hf).relProduct hQ

variable (k) in
/-- The pairing `H^q(X₁, A₁; k) ⊗ H^{q'}(X₂, A₂; k) → H^{q + q'}(X₃, A₃; k)` of the
coefficients. -/
def pairCohomologyPairing {q q' Q : ℕ} (hQ : q + q' = Q) :
    ModuleCat.of k (pairCohomology A₁ k q) ⊗ ModuleCat.of k (pairCohomology A₂ k q') ⟶
      ModuleCat.of k (pairCohomology A₃ k Q) :=
  ModuleCat.ofHom (TensorProduct.lift (pairCohomologyProduct k f₁ f₂ hf hQ))

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X₁] [ContinuousSMul G X₂] in
/-- For `X₃ = X₂`, `A₃ = A₂` and `f₂ = id` the product of `v ∈ H^q(X₁, A₁; k)` and
`w ∈ H^{q'}(X₂, A₂; k)` is `f₁^* v ⌣ w`, the cup product of an absolute and a relative class. -/
theorem pairCohomologyProduct_eq_pullbackCup (f : EquivariantMap G X₂ X₁) {q q' Q : ℕ}
    (hQ : q + q' = Q) (v : pairCohomology A₁ k q) (w : pairCohomology A₂ k q') :
    pairCohomologyProduct k (A₁ := A₁) (A₂ := A₂) f (EquivariantMap.id G X₂) (.inr fun _ h ↦ h) hQ
        v w =
      (TopPair.ofSubset (X := TopCat.of X₂) (A₂ : Set X₂)).pullbackCup kk
        (TopCat.ofHom f.toContinuousMap) q' q Q hQ w
          ((TopPair.ofSubset (X := TopCat.of X₁) (A₁ : Set X₁)).singularCohomologyπ kk k kk q v) :=
  relProduct_eq_pullbackCup (P₁ := TopPair.ofSubset (X := TopCat.of X₁) (A₁ : Set X₁))
    (P := TopPair.ofSubset (X := TopCat.of X₂) (A₂ : Set X₂)) (TopCat.ofHom f.toContinuousMap) _
      rfl (TopCat.toSSet.map_id _) hQ v w

/-- **Products on the second page for trivial action.** Let `G` act trivially on
`H^q(X₁, A₁; k)`, `H^{q'}(X₂, A₂; k)` and `H^{q + q'}(X₃, A₃; k)`. The product
`E₂^{p,q}(X₁, A₁) × E₂^{p',q'}(X₂, A₂) → E₂^{p + p',q + q'}(X₃, A₃)` corresponds to `(-1)^{q p'}`
times the cup product `Hᵖ(BG; H^q(X₁, A₁; k)) × H^{p'}(BG; H^{q'}(X₂, A₂; k)) →
H^{p + p'}(BG; H^{q + q'}(X₃, A₃; k))` for the pairing `v ⊗ w ↦ f₁^* v ⌣ f₂^* w` of the
coefficients. -/
theorem trivialPageEquiv_serreProduct {p p' R q q' Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (h₁ : ∀ (u : pairCohomology A₁ k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₁ g) q u = u)
    (h₂ : ∀ (u : pairCohomology A₂ k q') (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₂ g) q' u = u)
    (h₃ : ∀ (u : pairCohomology A₃ k Q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A₃ g) Q u = u)
    (u : ((serreTower A₁ k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((serreTower A₂ k).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    trivialPageEquiv R h₃ (serreProduct k f₁ f₂ hf 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • (TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (pairCohomologyPairing k f₁ f₂ hf hQ) p p' R hR (trivialPageEquiv p h₁ u)
          (trivialPageEquiv p' h₂ v) :=
  ChartSystem.moduleSecondPageEquiv_pageProduct (chartSystem_isProduct k f₁ f₂ hf)
    (borelProductMaps_isOver f₁ f₂ hf) hR hQ (eq_top_iff.2 fun u _ g ↦ h₁ u g)
      (eq_top_iff.2 fun u _ g ↦ h₂ u g) (eq_top_iff.2 fun u _ g ↦ h₃ u g) u v

/-! ### The module structure over the cohomology of the classifying space -/

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A : SubMulAction G X}

variable (k A) in
/-- **The operation of `H^*(BG; k)` on the pages** `H^s(BG; k) × E_r^{p,q}(X, A) →
E_r^{s + p,q}(X, A)`, `r ≥ 2`: the product of the class of a normalized cocycle `a` and the element
represented by `x` is represented by `p^* a ⌣ x`, `p : X_G → BG`. -/
def classifyingAction (r : ℕ) (hr : 2 ≤ r) {s p R : ℕ} (hR : s + p = R) (q : ℕ) :
    (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s →ₗ[k]
      ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ)) →ₗ[k]
        ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X ((R : ℤ), (q : ℤ)) :=
  baseAction k (singularProj A) r hr hR q

/-- `(a ⌣ b) · u = a · (b · u)`. -/
theorem classifyingAction_cup (r : ℕ) (hr : 2 ≤ r) {s s' t p R₁ R q : ℕ} (hs : s + s' = t)
    (hR₁ : s' + p = R₁) (hR : t + p = R)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s)
    (b : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s')
    (u : ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ))) :
    classifyingAction k A r hr hR q ((TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (λ_ kk).hom s s' t hs a b) u =
      classifyingAction k A r hr (by omega : s + R₁ = R) q a
        (classifyingAction k A r hr hR₁ q b u) :=
  baseAction_singularCup r hr hs hR₁ hR a b u

/-- `1 · u = u`. -/
theorem classifyingAction_one (r : ℕ) (hr : 2 ≤ r) {p q : ℕ}
    (u : ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ))) :
    classifyingAction k A r hr (zero_add p) q
      (((TopCat.of (MilnorJoin.Base G)).singularCochainComplex kk k kk).homologyπ 0
        ((TopCat.of (MilnorJoin.Base G)).constSingularCocycle k (𝟙 kk))) u = u :=
  baseAction_one r hr u

/-- `d_r (a · u) = (-1)^s a · d_r u` for `a ∈ H^s(BG; k)`. -/
theorem page_d_classifyingAction (r : ℕ) (hr : 2 ≤ r) {s p R q p₁ q₁ R₁ : ℕ} (hR : s + p = R)
    (hp₁ : p + r = p₁) (hq₁ : q₁ + r = q + 1) (hR₁ : s + p₁ = R₁)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s)
    (u : ((serreTower A k).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ))) :
    ((serreTower A k).spectralSequence.page r (one_le_cast hr)).d ((R : ℤ), (q : ℤ))
        ((R₁ : ℤ), (q₁ : ℤ)) (classifyingAction k A r hr hR q a u) =
      (-1 : ℤ) ^ s • classifyingAction k A r hr hR₁ q₁ a
        (((serreTower A k).spectralSequence.page r (one_le_cast hr)).d
          ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) :=
  page_d_baseAction r hr hR hp₁ hq₁ hR₁ a u

/-- The morphisms of the spectral sequences of `G`-maps of pairs are linear over `H^*(BG; k)`. -/
theorem serreSequenceMap_classifyingAction {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {A' : SubMulAction G X'} (f : EquivariantMap G X X')
    (hf : ∀ x ∈ A, f x ∈ A') (r : ℕ) (hr : 2 ≤ r) {s p R q : ℕ} (hR : s + p = R)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s)
    (u : ((serreTower A' k).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ))) :
    ((serreSequenceMap f hf k).hom r (one_le_cast hr)).f ((R : ℤ), (q : ℤ))
        (classifyingAction k A' r hr hR q a u) =
      classifyingAction k A r hr hR q a
        (((serreSequenceMap f hf k).hom r (one_le_cast hr)).f ((p : ℤ), (q : ℤ)) u) :=
  skeletalSequenceMap_baseAction (singularInduced f hf) (singularInduced_proj f hf) r hr hR a u

/-- **The module structure on the second page for trivial action.** Let `G` act trivially on
`H^q(X, A; k)`. The isomorphism `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` maps the product of
`a ∈ H^s(BG; k)` and `u` to the cup product of `a` with the image of `u`, for the scalar
multiplication `k ⊗ H^q(X, A; k) → H^q(X, A; k)`. -/
theorem trivialPageEquiv_classifyingAction {s p R q : ℕ} (hR : s + p = R)
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    (a : (TopCat.of (MilnorJoin.Base G)).singularCohomology kk k kk s)
    (u : ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    trivialPageEquiv R h (classifyingAction k A 2 le_rfl hR q a u) =
      (TopCat.of (MilnorJoin.Base G)).singularCup k (λ_ kk).inv
        (λ_ (ModuleCat.of k (pairCohomology A k q))).hom s p R hR a (trivialPageEquiv p h u) :=
  (chartSystem A k).moduleSecondPageEquiv_baseAction hR (eq_top_iff.2 fun u _ g ↦ h u g) a u

end JoinBorel

end TopComb
