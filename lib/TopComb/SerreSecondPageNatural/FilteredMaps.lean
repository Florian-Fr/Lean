module

public import TopComb.SerreGeneralGroups.SecondPage
public import TopComb.SerreSecondPageNatural.PageMaps

/-!
# Maps over a base and the pages of the simplicial Leray–Serre spectral sequence

Let `π : E → B` be a map of simplicial sets, `Z ⊆ E` a subcomplex and `F^p` the cochains of `(E, Z)`
that vanish on the simplices over the simplices of dimension less than `p` in `B`. A cochain
`x ∈ F^p` of degree `p + q` with `d x ∈ F^{p + r}` represents an element of `E_r^{p,q}`
(`TopComb.filteredPageClass`).

A map of pairs `Φ : (E, Z) → (E', Z')` over `B` induces a morphism of spectral sequences
(`TopComb.skeletalSequenceMap`); the element represented by `x` is mapped to the element represented
by `x ∘ Φ` (`TopComb.skeletalSequenceMap_filteredPageClass`). If a chart `Δ[p] × Y → E` over a
simplex `σ` of the base and a chart `Δ[p] × Y' → E'` over `σ` are related by a map
`φ : (Y, D) → (Y', D')` of the fibres, the class of `x ∘ Φ` for the first chart is the image under
`φ^*` of the class of `x` for the second one (`TopComb.SimplexChart.valueClass_filteredPull`).

For trivial action on the cohomology of the fibres the second page is `Hᵖ(B; H^q(Y, D; k))`
(`TopComb.ChartSystem.moduleSecondPageEquiv`), and the morphism of the spectral sequences
corresponds to the homomorphism induced by `φ^* : H^q(Y', D'; k) → H^q(Y, D; k)`
(`TopComb.ChartSystem.moduleSecondPageEquiv_naturality`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P P' Q Q' : SSetPair.{0}} {B : SSet.{0}}

/-! ### The element of a page represented by a cochain -/

section PageClass

variable (k) (π : P.right ⟶ B) (r : ℕ) (hr : 1 ≤ r) (p q n : ℕ) (h : p + q = n)

/-- **The element of `E_r^{p,q}` represented by a cochain** `x ∈ F^p` of degree `n = p + q` with
`d x ∈ F^{p + r}`. -/
def filteredPageClass : filteredCochains k π r p n →ₗ[k]
    ((skeletalTower k π).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ)) :=
  (skeletalTower k π).pageClass r (by exact_mod_cast hr) p q n (by exact_mod_cast h.symm) ∘ₗ
    (pageCochainsEquiv k π r p n).symm.toLinearMap

theorem filteredPageClass_eq (x : (skeletalTower k π).pageCochains r p n) :
    filteredPageClass k π r hr p q n h (pageCochainsEquiv k π r p n x) =
      (skeletalTower k π).pageClass r (by exact_mod_cast hr) p q n (by exact_mod_cast h.symm) x :=
  congrArg ((skeletalTower k π).pageClass r (by exact_mod_cast hr) p q n (by exact_mod_cast h.symm))
    ((pageCochainsEquiv k π r p n).symm_apply_apply x)

theorem surjective_filteredPageClass :
    Function.Surjective (filteredPageClass k π r hr p q n h) :=
  ((skeletalTower k π).surjective_pageClass _ _ _ _ _ _).comp
    (pageCochainsEquiv k π r p n).symm.surjective

/-- The cochain `x` represents zero in `E_r^{p,q}` if and only if `x = y + d w` with
`y ∈ F^{p + 1}` and `w ∈ F^{p - r + 1}`. -/
theorem filteredPageClass_eq_zero_iff (x : filteredCochains k π r p n) :
    filteredPageClass k π r hr p q n h x = 0 ↔ ∃ y, VanishesOn (stageSub π (p + 1)) y ∧
      IsRelCobd (stageSub π (p + 1 - r)) (x.1 - y) := by
  obtain ⟨x, rfl⟩ := (pageCochainsEquiv k π r p n).surjective x
  rw [filteredPageClass_eq]
  exact ((skeletalTower k π).pageClass_eq_zero_iff _ _ _ _ _ _ x).trans
    (exists_res_iff_isRelCobd (by lia) x.1)

/-- The differential `d_r` maps the element represented by `x` to the element represented by the
coboundary of `x`. -/
theorem page_d_filteredPageClass (x : filteredCochains k π r p n) (p' q' : ℕ) (hp' : p + r = p')
    (h' : p' + q' = n + 1) :
    ((skeletalTower k π).spectralSequence.page r (by exact_mod_cast hr)).d ((p : ℤ), (q : ℤ))
        ((p' : ℤ), (q' : ℤ)) (filteredPageClass k π r hr p q n h x) =
      filteredPageClass k π r hr p' q' (n + 1) h'
        ⟨simplexCobd _ n x.1, hp' ▸ simplexCobd_mem_filteredCochains x.2 r⟩ := by
  obtain ⟨x, rfl⟩ := (pageCochainsEquiv k π r p n).surjective x
  have key : ∀ (s : ℤ) (hs : s = p + r) (hs' : ((n + 1 : ℕ) : ℤ) = s + q')
      (y : (skeletalTower k π).pageCochains r s (n + 1))
      (_ : y.1 = (relCochains k P).d n (n + 1) x.1),
      ((skeletalTower k π).spectralSequence.page r (by exact_mod_cast hr)).d ((p : ℤ), (q : ℤ))
          (s, (q' : ℤ)) ((skeletalTower k π).pageClass r (by exact_mod_cast hr) p q n
            (by exact_mod_cast h.symm) x) =
        (skeletalTower k π).pageClass r (by exact_mod_cast hr) s q' (n + 1) hs' y := by
    rintro _ rfl hs' ⟨y, hy⟩ rfl
    exact (skeletalTower k π).page_d_pageClass _ _ _ _ _ _ x q' hs'
  rw [filteredPageClass_eq]
  let y := (pageCochainsEquiv k π r p' (n + 1)).symm ⟨simplexCobd _ n
    (pageCochainsEquiv k π r p n x).1, hp' ▸ simplexCobd_mem_filteredCochains
      (pageCochainsEquiv k π r p n x).2 r⟩
  refine key p' (by exact_mod_cast hp'.symm) (by exact_mod_cast h'.symm) y ?_
  refine relValues_injective ?_
  rw [relValues_d]
  exact congrArg Subtype.val ((pageCochainsEquiv k π r p' (n + 1)).apply_symm_apply _)

end PageClass

/-! ### Maps over the base -/

section Maps

variable {π : P.right ⟶ B} {π' : P'.right ⟶ B} (Φ : P ⟶ P') (hΦ : Φ.right ≫ π' = π)

theorem right_app_mem_pairSub {n : ℕ} {ρ : P.right _⦋n⦌} (hρ : ρ ∈ (pairSub P).obj (op ⦋n⦌)) :
    Φ.right.app _ ρ ∈ (pairSub P').obj (op ⦋n⦌) := by
  obtain ⟨a, rfl⟩ := mem_pairSub.1 hρ
  exact mem_pairSub.2 ⟨Φ.left.app _ a,
    ConcreteCategory.congr_hom (NatTrans.congr_app (MorphismProperty.Arrow.w Φ) (op ⦋n⦌)) a⟩

include hΦ in
theorem right_app_mem_stageSub {p n : ℕ} {ρ : P.right _⦋n⦌}
    (hρ : ρ ∈ (stageSub π p).obj (op ⦋n⦌)) :
    Φ.right.app _ ρ ∈ (stageSub π' p).obj (op ⦋n⦌) := by
  subst hΦ
  exact mem_stageSub.2 ((mem_stageSub.1 hρ).imp id (right_app_mem_pairSub Φ))

include hΦ in
theorem VanishesOn.comp_stageSub {p n : ℕ} {x : P'.right _⦋n⦌ → k}
    (hx : VanishesOn (stageSub π' p) x) :
    VanishesOn (stageSub π p) (x ∘ Φ.right.app (op ⦋n⦌)) := fun _ hρ ↦
  hx _ (right_app_mem_stageSub Φ hΦ hρ)

/-- The composition of a cochain of the filtration with a map over the base. -/
def filteredPull (r p n : ℕ) : filteredCochains k π' r p n →ₗ[k] filteredCochains k π r p n :=
  (LinearMap.funLeft k k (Φ.right.app (op ⦋n⦌))).restrict fun x hx ↦
    ⟨hx.1.comp_stageSub Φ hΦ, by
      have h := simplexCobd_comp Φ.right x
      change VanishesOn _ (simplexCobd _ n (x ∘ Φ.right.app (op ⦋n⦌)))
      rw [h]
      exact hx.2.comp_stageSub Φ hΦ⟩

theorem filteredPull_coe {r p n : ℕ} (x : filteredCochains k π' r p n) :
    (filteredPull Φ hΦ r p n x).1 = x.1 ∘ Φ.right.app (op ⦋n⦌) := rfl

include hΦ in
theorem res_cochainComplexMap_eq_zero (j : ℤ) (n : ℕ) (x : (relCochains k P').X n)
    (hx : ((skeletalTower k π').res j).f n x = 0) :
    ((skeletalTower k π).res j).f n ((SSetPair.cochainComplexMap Φ).f n x) = 0 := by
  rw [skeletalTower_res_eq_zero_iff, relValues_map]
  exact ((skeletalTower_res_eq_zero_iff j x).1 hx).comp_stageSub Φ hΦ

variable (k) in
/-- **The morphism of spectral sequences** `E_r(E', Z') → E_r(E, Z)` of a map of pairs
`(E, Z) → (E', Z')` over the base. -/
def skeletalSequenceMap :
    (skeletalTower k π').spectralSequence ⟶ (skeletalTower k π).spectralSequence :=
  RestrictionTower.spectralSequenceMap (SSetPair.cochainComplexMap Φ)
    (res_cochainComplexMap_eq_zero Φ hΦ)

/-- The morphism of spectral sequences maps the element represented by `x` to the element
represented by the composition of `x` with the map. -/
theorem skeletalSequenceMap_filteredPageClass (r : ℕ) (hr : 1 ≤ r) (p q n : ℕ) (h : p + q = n)
    (x : filteredCochains k π' r p n) :
    ((skeletalSequenceMap k Φ hΦ).hom r (by exact_mod_cast hr)).f ((p : ℤ), (q : ℤ))
        (filteredPageClass k π' r hr p q n h x) =
      filteredPageClass k π r hr p q n h (filteredPull Φ hΦ r p n x) := by
  obtain ⟨x, rfl⟩ := (pageCochainsEquiv k π' r p n).surjective x
  rw [filteredPageClass_eq]
  refine (RestrictionTower.spectralSequenceMap_pageClass _ _ _ _ _ _ _ _ x).trans ?_
  refine (filteredPageClass_eq k π r hr p q n h _).symm.trans (congrArg _ (Subtype.ext ?_))
  exact relValues_map Φ x.1

/-! ### The classes for charts -/

/-- **Naturality of the classes.** Let `T` and `T'` be charts over the same simplex of the base with
`Φ ∘ T = T' ∘ (id × φ)`. The class of `x ∘ Φ` for `T` is the image under `φ^*` of the class of `x`
for `T'`. -/
theorem SimplexChart.valueClass_filteredPull {p : ℕ} {σ : B _⦋p⦌} (T : SimplexChart Q π σ)
    (T' : SimplexChart Q' π' σ) (φ : Q ⟶ Q')
    (hT : T.toHom ≫ Φ.right = Δ[p] ◁ φ.right ≫ T'.toHom) {q n : ℕ} (h : p + q = n)
    (x : filteredCochains k π' 1 p n) :
    T.valueClass h (filteredPull Φ hΦ 1 p n x) = relPullback k φ q (T'.valueClass h x) := by
  rw [SimplexChart.valueClass_apply, SimplexChart.valueClass_apply]
  refine Eq.trans ?_ (homologyMap_relClass φ _).symm
  refine congrArg _ (Subtype.ext ?_)
  refine Eq.trans ?_ (shuffleValue_comp h φ.right (T'.pull x.1))
  refine congrArg (shuffleValue p q n h) (funext fun z ↦ congrArg x.1 ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hT (op ⦋n⦌)) z

end Maps

/-! ### Homomorphisms of coefficient modules -/

section Modules

variable {M N : ModuleCat.{0} k} (η : M ⟶ N)

theorem moduleCobd_comp {p : ℕ} (a : B _⦋p⦌ → M) :
    moduleCobd B N p (η ∘ a) = η ∘ moduleCobd B M p a := by
  funext σ
  rw [moduleCobd_apply, Function.comp_apply, moduleCobd_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).symm

/-- The composition of a normalized cocycle with a homomorphism of the coefficients. -/
def normalizedCocyclesMap (p : ℕ) (a : normalizedCocycles B M p) : normalizedCocycles B N p :=
  ⟨η ∘ a.1, fun σ hσ ↦ (congrArg η (a.2.1 σ hσ)).trans (map_zero _), by
    rw [moduleCobd_comp, a.2.2]
    exact funext fun _ ↦ map_zero _⟩

theorem moduleValues_linearYonedaObjMap {p : ℕ} (x : (moduleCochains B M).X p) :
    moduleValues B N p (((B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap k η).f p x) =
      η ∘ moduleValues B M p x := by
  rw [moduleValues_eq, moduleValues_eq]
  funext σ
  refine (cochainValuesEquiv_apply k N B p _ σ).trans ?_
  refine Eq.trans ?_ (congrArg η (cochainValuesEquiv_apply k M B p x σ)).symm
  let x' : (B.chainComplex (ModuleCat.of k k)).X p ⟶ M := x
  have h : ((B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap k η).f p x = x' ≫ η :=
    (B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap_f_hom_apply k η p x'
  exact congrArg (fun y : (B.chainComplex (ModuleCat.of k k)).X p ⟶ N ↦
    (B.ιChainComplex σ ≫ y) (1 : k)) h

/-- The class of a normalized cocycle is natural in the coefficients. -/
theorem homologyMap_normalizedClass {p : ℕ} (a : normalizedCocycles B M p) :
    homologyMap ((B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap k η) p
        (normalizedClass B M p a) = normalizedClass B N p (normalizedCocyclesMap η p a) := by
  refine (homologyMap_kerClass _ _ _).trans (kerClass_congr ?_ _)
  refine (moduleValues B N p).injective ?_
  rw [moduleValues_linearYonedaObjMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

end Modules

/-! ### The second page for trivial action -/

namespace ChartSystem

variable {π : P.right ⟶ B} {π' : P'.right ⟶ B} {G G' : Type} {act : G → (Q ⟶ Q)}
  {act' : G' → (Q' ⟶ Q')} (S : ChartSystem k π act) (S' : ChartSystem k π' act')

/-- The normalized cocycle of the classes of a cochain `x ∈ F^p` with `d x ∈ F^{p + 2}`. -/
def valueCocycle {p q n : ℕ} (hn : p + q = n) (hact : invariants act k q = ⊤) :
    filteredCochains k π 2 p n →ₗ[k] normalizedCocycles B ((relCochains k Q).homology q) p :=
  (S.valueFunction hn ∘ₗ toOne one_le_two).codRestrict _
    (S.valueFunction_mem_normalizedCocycles hn hact)

theorem exists_moduleSecondPageEquiv (p q : ℕ) (hact : invariants act k q = ⊤) :
    ∃ e : ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
        (moduleCochains B ((relCochains k Q).homology q)).homology p,
      ∀ x, e (filteredPageClass k π 2 one_le_two p q _ rfl x) =
        normalizedClass B _ p (S.valueCocycle rfl hact x) :=
  exists_linearEquiv_of_ker_eq _ (normalizedClass B _ p ∘ₗ S.valueCocycle rfl hact)
    (surjective_filteredPageClass k π 2 one_le_two p q _ rfl)
    (surjective_normalizedClass.comp fun u ↦
      (S.exists_valueFunction_eq_of_cocycle rfl hact u).imp fun _ hx ↦ Subtype.ext hx)
    fun x ↦ (filteredPageClass_eq_zero_iff k π 2 one_le_two p q _ rfl x).trans
      (S.exists_isRelCobd_iff_normalizedClass_eq_zero rfl hact x)

/-- **The second page for trivial action** on `H^q(Y, D; k)`: the isomorphism
`E₂^{p,q} ≅ Hᵖ(B; H^q(Y, D; k))` that maps the element represented by a cochain to the class of the
cocycle of its classes over the simplices of the base. -/
def moduleSecondPageEquiv (p q : ℕ) (hact : invariants act k q = ⊤) :
    ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (moduleCochains B ((relCochains k Q).homology q)).homology p :=
  (S.exists_moduleSecondPageEquiv p q hact).choose

theorem moduleSecondPageEquiv_filteredPageClass (p q : ℕ) {n : ℕ} (hn : p + q = n)
    (hact : invariants act k q = ⊤) (x : filteredCochains k π 2 p n) :
    S.moduleSecondPageEquiv p q hact (filteredPageClass k π 2 one_le_two p q n hn x) =
      normalizedClass B _ p (S.valueCocycle hn hact x) := by
  subst hn
  exact (S.exists_moduleSecondPageEquiv p q hact).choose_spec x

/-- **Naturality of the second page for trivial action.** Let `Φ : (E, Z) → (E', Z')` be a map over
the base and `φ : (Y, D) → (Y', D')` a map of the fibres, such that every chart for `E` has a chart
for `E'` over the same simplex with `Φ ∘ T = T' ∘ (id × φ)`. The map
`E₂^{p,q}(E', Z') → E₂^{p,q}(E, Z)` corresponds to the homomorphism
`Hᵖ(B; H^q(Y', D'; k)) → Hᵖ(B; H^q(Y, D; k))` induced by `φ^*`. -/
theorem moduleSecondPageEquiv_naturality (Φ : P ⟶ P') (hΦ : Φ.right ≫ π' = π) (φ : Q ⟶ Q')
    (hS : ∀ {p : ℕ} (e : S.total _⦋p⦌), ∃ e' : S'.total _⦋p⦌, S'.proj.app _ e' = S.proj.app _ e ∧
      (S.chart e).toHom ≫ Φ.right = Δ[p] ◁ φ.right ≫ (S'.chart e').toHom) (p q : ℕ)
    (hact : invariants act k q = ⊤) (hact' : invariants act' k q = ⊤)
    (u : ((skeletalTower k π').spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    S.moduleSecondPageEquiv p q hact
        (((skeletalSequenceMap k Φ hΦ).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      homologyMap ((B.chainComplex (ModuleCat.of k k)).linearYonedaObjMap k
        (homologyMap (SSetPair.cochainComplexMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) φ) q)) p (S'.moduleSecondPageEquiv p q hact' u) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π' 2 one_le_two p q _ rfl u
  refine (congrArg _ (skeletalSequenceMap_filteredPageClass Φ hΦ 2 one_le_two p q _ rfl x)).trans ?_
  rw [moduleSecondPageEquiv_filteredPageClass, moduleSecondPageEquiv_filteredPageClass,
    homologyMap_normalizedClass]
  refine congrArg _ (Subtype.ext (funext fun σ ↦ ?_))
  obtain ⟨e', he', h⟩ := hS (S.lift σ)
  refine (SimplexChart.valueClass_filteredPull Φ hΦ (S.chart (S.lift σ))
    ((S'.chart e').copy he') φ h rfl (toOne one_le_two x)).trans (congrArg (relPullback k φ q) ?_)
  refine (SimplexChart.valueClass_congr rfl rfl _).trans ?_
  refine (S'.valueFunction_proj rfl hact' (toOne one_le_two x) e').symm.trans ?_
  exact congrArg _ (he'.trans (S.proj_lift σ))

end ChartSystem

end TopComb
