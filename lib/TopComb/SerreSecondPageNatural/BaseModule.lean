module

public import TopComb.SerreSecondPageNatural.SecondPageProducts
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# The pages as modules over the cohomology of the base

Let `π : E → B` be a map of simplicial sets and `Z ⊆ E` a subcomplex. For `r ≥ 2` the cohomology of
the base acts on the pages of the spectral sequence of the skeletal filtration,
`H^s(B; k) × E_r^{p,q}(E, Z) → E_r^{s + p,q}(E, Z)` (`TopComb.baseAction`): the product of the class
of a normalized cocycle `a` and the element represented by `x` is represented by `π^* a ⌣ x`
(`TopComb.baseAction_filteredPageClass`).

* `TopComb.page_d_baseAction`: `d_r (a · u) = (-1)^s a · d_r u`;
* `TopComb.baseAction_singularCup`, `TopComb.baseAction_one`: `(a ⌣ b) · u = a · (b · u)` and
  `1 · u = u`, if `B` is the singular simplicial set of a space;
* `TopComb.skeletalSequenceMap_baseAction`: the morphisms of spectral sequences of maps over `B` are
  linear over `H^*(B; k)`;
* `TopComb.ChartSystem.moduleSecondPageEquiv_baseAction`: for trivial action on the cohomology of
  the fibres the action on `E₂^{p,q} ≅ Hᵖ(B; H^q(Y, D; k))` is the cup product with classes of
  `H^*(B; k)`, without sign.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### Homomorphisms on quotients -/

/-- The homomorphism on the image of a surjective homomorphism that is induced by a homomorphism
vanishing on the kernel. -/
def linearDesc {M M' L : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
    [AddCommGroup L] [Module k L] (f : M →ₗ[k] M') (hf : Function.Surjective f) (g : M →ₗ[k] L)
    (h : ∀ x, f x = 0 → g x = 0) : M' →ₗ[k] L :=
  (LinearMap.ker f).liftQ g (fun x hx ↦ h x hx) ∘ₗ
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap

theorem linearDesc_apply {M M' L : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] [AddCommGroup L] [Module k L] {f : M →ₗ[k] M'} {hf : Function.Surjective f}
    {g : M →ₗ[k] L} {h : ∀ x, f x = 0 → g x = 0} (x : M) : linearDesc f hf g h (f x) = g x := by
  have h₁ : (f.quotKerEquivOfSurjective hf).symm (f x) = (LinearMap.ker f).mkQ x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  exact congrArg ((LinearMap.ker f).liftQ g fun x hx ↦ h x hx) h₁

theorem one_le_cast {r : ℕ} (hr : 2 ≤ r) : (1 : ℤ) ≤ r := by omega

/-! ### Classes of the base in the row `0` -/

section Base

variable {B : SSet.{0}}

omit [CommRing k] in
theorem notMem_pairSub_pair {n : ℕ} (σ : B _⦋n⦌) : σ ∉ (pairSub B.pair).obj (op ⦋n⦌) := by
  intro h
  obtain ⟨x, -⟩ := mem_pairSub.1 h
  exact x.2.elim

theorem moduleCobd_eq_simplexCobd {s : ℕ} (a : B _⦋s⦌ → k) :
    moduleCobd B kk s a = simplexCobd B s a := rfl

theorem vanishesOn_of_isNormalizedValue {s R : ℕ} (hR : R ≤ s) {a : B _⦋s⦌ → k}
    (ha : IsNormalizedValue (M := kk) a) :
    VanishesOn (stageSub (P := B.pair) (𝟙 B) R) a := by
  intro σ hσ
  rcases mem_stageSub.1 hσ with h | h
  · exact ha σ (degenerate_of_mem_skeleton (B.skeleton.monotone hR _ h))
  · exact (notMem_pairSub_pair σ h).elim

variable (B k) in
/-- A normalized cocycle of degree `s` of the base as an element of `F^s` with coboundary zero. -/
def baseCochain (r s : ℕ) :
    normalizedCocycles B kk s →ₗ[k] filteredCochains (P := B.pair) k (𝟙 B) r s s where
  toFun a := ⟨a.1, vanishesOn_of_isNormalizedValue le_rfl a.2.1, by
    have h : simplexCobd B s a.1 = 0 := a.2.2
    change VanishesOn _ (simplexCobd B s a.1)
    rw [h]
    exact fun _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k B) in
/-- The homomorphism `H^s(B; k) → E_r^{s,0}`, `r ≥ 2`, for the identity of the base. -/
def baseClass (r : ℕ) (hr : 2 ≤ r) (s : ℕ) : (moduleCochains B kk).homology s →ₗ[k]
    ((skeletalTower (P := B.pair) k (𝟙 B)).spectralSequence.page r
      (one_le_cast hr)).X ((s : ℤ), ((0 : ℕ) : ℤ)) :=
  linearDesc (normalizedClass B kk s) surjective_normalizedClass
    (filteredPageClass (P := B.pair) k (𝟙 B) r (by omega) s 0 s rfl ∘ₗ baseCochain k B r s)
    fun a ha ↦ by
      refine (filteredPageClass_eq_zero_iff (P := B.pair) k (𝟙 B) r (by omega) s 0 s rfl _).2
        ⟨0, fun _ _ ↦ rfl, ?_⟩
      rw [sub_zero]
      cases s with
      | zero =>
        rw [(normalizedClass_zero_eq_zero_iff a).1 ha, map_zero]
        exact isRelCobd_zero _
      | succ s =>
        obtain ⟨b, hb, hb'⟩ := (normalizedClass_eq_zero_iff a).1 ha
        exact ⟨b, vanishesOn_of_isNormalizedValue (by omega) hb, hb'⟩

theorem baseClass_normalizedClass (r : ℕ) (hr : 2 ≤ r) (s : ℕ) (a : normalizedCocycles B kk s) :
    baseClass k B r hr s (normalizedClass B kk s a) =
      filteredPageClass (P := B.pair) k (𝟙 B) r (by omega) s 0 s rfl (baseCochain k B r s a) :=
  linearDesc_apply a

end Base

/-! ### The action on the pages -/

section Action

variable {P P' : SSetPair.{0}} {B : SSet.{0}} (π : P.right ⟶ B) {π' : P'.right ⟶ B}

/-- The maps `π : E → B` and `id : E → E`, which define the products `π^* a ⌣ x`. -/
def baseProductMaps : PairProduct B.pair P P where
  fst := π
  snd := 𝟙 _
  mem _ h := Or.inr h

theorem baseProductMaps_isOver : (baseProductMaps π).IsOver (𝟙 B) π π where
  fst_comp := Category.comp_id π
  snd_comp := Category.id_comp π

variable (k) in
/-- **The operation of the cohomology of the base on the pages**
`H^s(B; k) × E_r^{p,q}(E, Z) → E_r^{s + p,q}(E, Z)`, `r ≥ 2`: the product of the class of the
normalized cocycle `a` and the element represented by `x` is represented by `π^* a ⌣ x`. -/
def baseAction (r : ℕ) (hr : 2 ≤ r) {s p R : ℕ} (hR : s + p = R) (q : ℕ) :
    (moduleCochains B kk).homology s →ₗ[k]
      ((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).X ((p : ℤ), (q : ℤ))
        →ₗ[k] ((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).X
          ((R : ℤ), (q : ℤ)) :=
  PairProduct.pageProduct (baseProductMaps_isOver π) r (by omega) hR (zero_add q) ∘ₗ
    baseClass k B r hr s

variable {π}

theorem baseProduct_mem {r s p R n N : ℕ} (hR : s + p = R) (hN : s + n = N)
    (a : normalizedCocycles B kk s) (x : filteredCochains k π r p n) :
    baseProduct π s n N hN a.1 x.1 ∈ filteredCochains k π r R N :=
  PairProduct.cochain_mem_filteredCochains (baseProductMaps_isOver π) hR hN
    (baseCochain k B r s a).2 x.2

/-- The product with the class of a normalized cocycle `a` maps the element represented by `x` to
the element represented by `π^* a ⌣ x`. -/
theorem baseAction_filteredPageClass (r : ℕ) (hr : 2 ≤ r) {s p R q n N : ℕ} (hR : s + p = R)
    (h : p + q = n) (hN : s + n = N) (hN' : R + q = N) (a : normalizedCocycles B kk s)
    (x : filteredCochains k π r p n) :
    baseAction k π r hr hR q (normalizedClass B kk s a)
        (filteredPageClass k π r (by omega) p q n h x) =
      filteredPageClass k π r (by omega) R q N hN' ⟨_, baseProduct_mem hR hN a x⟩ := by
  refine (congrArg (fun u ↦ PairProduct.pageProduct (baseProductMaps_isOver π) r _ hR (zero_add q)
    u _) (baseClass_normalizedClass r hr s a)).trans ?_
  exact PairProduct.pageProduct_filteredPageClass (baseProductMaps_isOver π) r _ hR _ _ h hN hN' _ x

/-- **The differentials are linear** over the cohomology of the base up to sign:
`d_r (a · u) = (-1)^s a · d_r u` for `a ∈ H^s(B; k)`. -/
theorem page_d_baseAction (r : ℕ) (hr : 2 ≤ r) {s p R q p₁ q₁ R₁ : ℕ} (hR : s + p = R)
    (hp₁ : p + r = p₁) (hq₁ : q₁ + r = q + 1) (hR₁ : s + p₁ = R₁)
    (a : (moduleCochains B kk).homology s)
    (u : ((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    ((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).d ((R : ℤ), (q : ℤ))
        ((R₁ : ℤ), (q₁ : ℤ)) (baseAction k π r hr hR q a u) =
      (-1 : ℤ) ^ s • baseAction k π r hr hR₁ q₁ a
        (((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).d
          ((p : ℤ), (q : ℤ)) ((p₁ : ℤ), (q₁ : ℤ)) u) :=
  PairProduct.page_d_pageProduct_of_lt_left (baseProductMaps_isOver π) r _ hR (zero_add q)
    (by omega) hp₁ hq₁ (by omega) hq₁ _ u

variable (Φ : P ⟶ P') (hΦ : Φ.right ≫ π' = π)

/-- **The morphisms of spectral sequences are linear** over the cohomology of the base. -/
theorem skeletalSequenceMap_baseAction (r : ℕ) (hr : 2 ≤ r) {s p R q : ℕ} (hR : s + p = R)
    (a : (moduleCochains B kk).homology s)
    (u : ((skeletalTower k π').spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    ((skeletalSequenceMap k Φ hΦ).hom r (one_le_cast hr)).f ((R : ℤ), (q : ℤ))
        (baseAction k π' r hr hR q a u) =
      baseAction k π r hr hR q a
        (((skeletalSequenceMap k Φ hΦ).hom r (one_le_cast hr)).f ((p : ℤ), (q : ℤ)) u) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π' r (by omega) p q _ rfl u
  rw [baseAction_filteredPageClass r hr hR rfl rfl (by omega) a x,
    skeletalSequenceMap_filteredPageClass Φ hΦ r _ R q _ _ _,
    skeletalSequenceMap_filteredPageClass Φ hΦ r _ p q _ _ x,
    baseAction_filteredPageClass r hr hR rfl rfl (by omega) a _]
  refine congrArg _ (Subtype.ext (funext fun ρ ↦ ?_))
  subst hΦ
  refine congrArg₂ (fun σ τ ↦ a.1 σ * x.1 τ) ?_ ?_
  · exact congrArg _ (simplexFront_app Φ.right s (by omega) ρ)
  · exact (NatTrans.naturality_apply Φ.right
      (SimplexCategory.subinterval s (p + q) (by omega)).op ρ).symm

end Action

/-! ### Associativity and unit -/

section Module

variable {P : SSetPair.{0}} {Y : TopCat.{0}} {π : P.right ⟶ TopCat.toSSet.obj Y}

/-- The products of cochains by front and back faces for the identity of a simplicial set. -/
def diagonalProduct (B : SSet.{0}) : PairProduct B.pair B.pair B.pair := baseProductMaps (𝟙 B)

/-- **Associativity**: `(a ⌣ b) · u = a · (b · u)` for `a`, `b` in the cohomology of the base. -/
theorem baseAction_singularCup (r : ℕ) (hr : 2 ≤ r) {s s' t p R₁ R q : ℕ} (hs : s + s' = t)
    (hR₁ : s' + p = R₁) (hR : t + p = R) (a : Y.singularCohomology kk k kk s)
    (b : Y.singularCohomology kk k kk s')
    (u : ((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    baseAction k π r hr hR q (Y.singularCup k (λ_ kk).inv (λ_ kk).hom s s' t hs a b) u =
      baseAction k π r hr (by omega : s + R₁ = R) q a (baseAction k π r hr hR₁ q b u) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  obtain ⟨b, rfl⟩ := surjective_normalizedClass b
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π r (by omega) p q _ rfl u
  rw [singularCup_normalizedClass (M := kk) (N := kk) (L := kk) (λ_ kk).hom hs a b,
    baseAction_filteredPageClass r hr hR rfl rfl (by omega) _ x,
    baseAction_filteredPageClass r hr hR₁ rfl rfl (by omega) b x,
    baseAction_filteredPageClass r hr _ _ (by omega : s + (s' + (p + q)) = t + (p + q)) (by omega)
      a _]
  refine congrArg _ (Subtype.ext ?_)
  have h : (cocycleCup (λ_ kk).hom hs a b).1 = (diagonalProduct _).cochain (k := k) hs a.1 b.1 :=
    funext fun σ ↦ ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _
  refine (congrArg (fun c : (TopCat.toSSet.obj Y) _⦋t⦌ → k ↦ baseProduct π t (p + q) _ rfl c x.1)
    h).trans ?_
  exact PairProduct.cochain_assoc (l := baseProductMaps π) (l' := baseProductMaps π)
    (m₁₂ := diagonalProduct _) (m₂₃ := baseProductMaps π) (Category.comp_id π)
    ((Category.comp_id π).trans (Category.id_comp π).symm) (Category.id_comp _).symm hs rfl
    rfl (by omega) a.1 b.1 x.1

variable (k Y) in
/-- The constant cocycle `1`. -/
def oneCocycle : normalizedCocycles (TopCat.toSSet.obj Y) kk 0 :=
  ⟨fun _ ↦ (1 : k), fun σ hσ ↦ by
    rw [SSet.degenerate_zero] at hσ
    exact hσ.elim, by
    funext σ
    rw [moduleCobd_apply, Fin.sum_univ_two]
    change (-1 : ℤ) ^ 0 • (1 : k) + (-1 : ℤ) ^ 1 • (1 : k) = 0
    simp⟩

theorem normalizedClass_oneCocycle : normalizedClass _ kk 0 (oneCocycle k Y) =
    (Y.singularCochainComplex kk k kk).homologyπ 0 (Y.constSingularCocycle k (𝟙 kk)) := by
  have hd : (Y.singularCochainComplex kk k kk).d 0 1
      ((Y.singularCochainComplex kk k kk).iCycles 0 (Y.constSingularCocycle k (𝟙 kk))) = 0 :=
    ConcreteCategory.congr_hom ((Y.singularCochainComplex kk k kk).iCycles_d 0 1) _
  refine Eq.trans (kerClass_congr ?_ _) (homologyπ_eq_kerClass _ hd).symm
  refine (moduleValues _ kk 0).injective ((LinearEquiv.apply_symm_apply _ _).trans ?_)
  refine Eq.trans ?_ (moduleValues_eq _).symm
  funext σ
  refine Eq.trans ?_ (cochainValuesEquiv_apply k kk _ 0 _ σ).symm
  rw [TopCat.iCycles_constSingularCocycle]
  exact (congrArg (fun u : kk ⟶ kk ↦ u (1 : k))
    ((TopCat.toSSet.obj Y).ιChainComplex_constCochain (𝟙 kk) σ)).symm

/-- **The unit**: the class of the constant cocycle `1` operates as the identity. -/
theorem baseAction_one (r : ℕ) (hr : 2 ≤ r) {p q : ℕ}
    (u : ((skeletalTower k π).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) :
    baseAction k π r hr (zero_add p) q ((Y.singularCochainComplex kk k kk).homologyπ 0
      (Y.constSingularCocycle k (𝟙 kk))) u = u := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π r (by omega) p q _ rfl u
  rw [← normalizedClass_oneCocycle]
  refine (baseAction_filteredPageClass r hr (zero_add p) rfl (zero_add _) rfl (oneCocycle k Y)
    x).trans (congrArg _ (Subtype.ext (funext fun ρ ↦ ?_)))
  refine (one_mul _).trans (congrArg x.1 ?_)
  rw [simplexBack, SimplexCategory.subinterval_zero_eq_id, op_id, Functor.map_id_apply]

end Module

/-! ### The action on the second page for trivial action on the cohomology of the fibres -/

section SecondPage

theorem shuffleSum_right_zero (p : ℕ) (h : p + 0 = p) (φ : (Δ[p] ⊗ Δ[0] : SSet.{0}) _⦋p⦌ → k) :
    shuffleSum p 0 p h φ = φ (SSet.yonedaEquiv (𝟙 _), stdSimplex.const 0 0 _) := by
  induction p with
  | zero => exact shuffleSum_eq_of_zero 0 0 0 h rfl φ _
  | succ p ih =>
    rw [shuffleSum_succ]
    change shuffleSum p 0 p (by omega) (φ ∘ stepLeft) + (-1 : ℤ) ^ (p + 1) • (0 : k) = _
    rw [smul_zero, add_zero, ih]
    refine congrArg φ (Prod.ext (stdSimplex.cone_δ_zero_yonedaEquiv_id p) ?_)
    exact SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

variable {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B}

/-- The chart of the identity of the base over a simplex `σ`, with a point as fibre. -/
def baseChart {s : ℕ} (σ : B _⦋s⦌) :
    SimplexChart (P := B.pair) (SSet.pair (𝟙_ SSet.{0})) (𝟙 B) σ where
  toHom := CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm σ
  over _ _ := rfl
  mem _ z hz := (notMem_pairSub_pair z.2 hz).elim

/-- The products of the cochains of a point with the cochains of a pair. -/
def pointProduct (Q : SSetPair.{0}) : PairProduct (SSet.pair (𝟙_ SSet.{0})) Q Q where
  fst := CartesianMonoidalCategory.toUnit _
  snd := 𝟙 _
  mem _ h := Or.inr h

/-- The product with the class of a normalized cocycle `a` of the base over a simplex `σ` is the
multiplication by `a(σ)`. -/
theorem relProduct_valueClass_baseChart {s q : ℕ} (σ : B _⦋s⦌) (a : normalizedCocycles B kk s)
    (w : (relCochains k Q).homology q) :
    (pointProduct Q).relProduct (zero_add q)
        ((baseChart σ).valueClass (add_zero s) (baseCochain k B 1 s a)) w = (a.1 σ : k) • w := by
  obtain ⟨z, rfl⟩ := surjective_relClass w
  refine (PairProduct.relProduct_relClass _ _ ⟨_, (baseChart σ).shuffleValue_pull_mem (add_zero s)
    (baseCochain k B 1 s a).2⟩ z).trans (Eq.trans ?_ (map_smul (relClass k Q q) _ z))
  have h (v : (𝟙_ SSet.{0}) _⦋0⦌) : shuffleValue s 0 s (add_zero s) ((baseChart σ).pull a.1) v =
      a.1 σ := by
    refine (shuffleSum_right_zero s (add_zero s) _).trans (congrArg a.1 ?_)
    exact ConcreteCategory.congr_hom (B.map_id (op ⦋s⦌)) σ
  refine congrArg _ (Subtype.ext (funext fun ρ ↦ ?_))
  refine congrArg₂ (· * ·) (h _) (congrArg z.1 ?_)
  · refine (congrArg (fun f : ⦋q⦌ ⟶ ⦋q⦌ ↦ Q.right.map f.op ρ)
      (SimplexCategory.subinterval_zero_eq_id (zero_add q).le)).trans ?_
    exact ConcreteCategory.congr_hom (Q.right.map_id (op ⦋q⦌)) ρ

namespace ChartSystem

variable {G : Type} {act : G → (Q ⟶ Q)}

/-- The chart system restricts to the charts of the base over the front faces. -/
theorem isProduct_baseChart (S : ChartSystem k π act) {s p R : ℕ} (hR : s + p = R)
    (e : S.total _⦋R⦌) : SimplexChart.IsProduct (baseProductMaps π) (pointProduct Q) hR (S.chart e)
      (baseChart (simplexFront s (by omega) (S.proj.app _ e)))
      (S.chart (simplexBack s p hR.le e)) where
  front := by
    ext n z
    refine ((S.chart e).over _ _).trans ?_
    exact (yonedaEquiv_symm_map_app _ _ _).symm
  back := by
    rw [simplexBack, S.chart_map]
    rfl

/-- The class of the product `π^* a ⌣ x` for a chart over a `(s + p)`-simplex is the product of the
value of `a` on the front face with the class of `x` over the back face. -/
theorem valueClass_baseAction (S : ChartSystem k π act) {s p R q n N : ℕ} (hR : s + p = R)
    (hn : p + q = n) (hN : s + n = N) (hN' : R + q = N) (e : S.total _⦋R⦌)
    (a : normalizedCocycles B kk s) (x : filteredCochains k π 1 p n) :
    (S.chart e).valueClass hN' ⟨_, baseProduct_mem hR hN a x⟩ =
      (a.1 (simplexFront s (by omega) (S.proj.app _ e)) : k) •
        (S.chart (simplexBack s p hR.le e)).valueClass hn x := by
  refine (SimplexChart.valueClass_filteredProduct (baseProductMaps_isOver π)
    (S.isProduct_baseChart hR e) (add_zero s) hn (zero_add q) hN hN' (baseCochain k B 1 s a)
      x).trans ?_
  rw [zero_mul, pow_zero, one_smul]
  exact relProduct_valueClass_baseChart _ a _

/-- **The module structure on the second page for trivial action.** The isomorphism
`E₂^{p,q} ≅ Hᵖ(Y; H^q(Q; k))` maps the product of `a ∈ H^s(Y; k)` and `u` to the cup product of `a`
with the image of `u`, for the scalar multiplication of the coefficients. -/
theorem moduleSecondPageEquiv_baseAction {Y : TopCat.{0}} {π : P.right ⟶ TopCat.toSSet.obj Y}
    (S : ChartSystem k π act) {s p R q : ℕ} (hR : s + p = R) (hact : invariants act k q = ⊤)
    (a : Y.singularCohomology kk k kk s)
    (u : ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    S.moduleSecondPageEquiv R q hact (baseAction k π 2 le_rfl hR q a u) =
      Y.singularCup k (λ_ kk).inv (λ_ ((relCochains k Q).homology q)).hom s p R hR a
        (S.moduleSecondPageEquiv p q hact u) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π 2 one_le_two p q _ rfl u
  have h := baseAction_filteredPageClass 2 le_rfl hR rfl rfl (by omega) a x
  refine (congrArg _ h).trans ?_
  rw [moduleSecondPageEquiv_filteredPageClass, moduleSecondPageEquiv_filteredPageClass]
  refine Eq.trans ?_ (singularCup_normalizedClass (M := kk) _ hR a _).symm
  refine congrArg _ (Subtype.ext (funext fun σ ↦ ?_))
  refine (S.valueClass_baseAction hR rfl rfl _ (S.lift σ) a (toOne one_le_two x)).trans ?_
  refine Eq.trans ?_ (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).symm
  refine congrArg₂ (fun (c : k) (w : (relCochains k Q).homology q) ↦ c • w) ?_ ?_
  · rw [S.proj_lift]
  · refine (S.valueFunction_proj rfl hact (toOne one_le_two x) _).symm.trans (congrArg _ ?_)
    refine (NatTrans.naturality_apply S.proj (SimplexCategory.subinterval s p hR.le).op _).trans ?_
    rw [S.proj_lift]
    rfl

end ChartSystem

end SecondPage

end TopComb
