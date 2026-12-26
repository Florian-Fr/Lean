module

public import TopComb.BaseBordism.Nonvanishing
public import TopComb.BaseBordism.SectionCharts
public import TopComb.BorelGeneralGroups.ExcisiveProducts

@[expose] public section

/-!
# Linearity of the products of relative classes

For open sets `U`, `V` of a space `X` the product `Hᵖ(X, U) × H^q(X, V) → Hⁿ(X, U ∪ V)` is linear
over the cohomology of `X`: `(c ⌣ a) ⌣ b = c ⌣ (a ⌣ b)`. The file gives this rule for the products
`TopComb.BaseBordism.relCup`, `TopComb.BaseBordism.relCup_cupRel`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits HomologicalComplex Set Topology TauCeti
open TopComb.FramedManifolds

namespace TopComb.BaseBordism

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} {X : TopCat.{w}}

/-- The two diagonals on the chains relative to the simplices in `U` or in `V` agree. -/
theorem relativeDiagonal_eq_familyDiagonal (U V : Set X) (u : T ⟶ R ⊗ S) :
    TopCat.relativeAlexanderWhitneyDiagonal U V u =
      familyDiagonal ![U, V] (vanishOn_pair U V) u := by
  have := epi_chainComplexπ (T := T) ![U, V]
  refine (cancel_epi ((smallPair ![U, V]).chainComplexπ T)).1 ?_
  exact (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U V u).trans
    (familyDiagonal_comp ![U, V] (vanishOn_pair U V) u).symm

/-- **Two descriptions of the relative cup product** of open sets agree. -/
theorem singularRelativeCup_eq_excisiveCup (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C] [Projective T] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (h : IsExcisiveFamily T ![U, V] (U ∪ V)) (p q n : ℕ) (hn : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopCat.singularRelativeCup k u μ U V hU hV p q n hn a b =
      excisiveCup k u μ h p q n hn a b := by
  apply injective_toSmallCohomology k L h n
  rw [toSmallCohomology_excisiveCup, ← relativeDiagonal_eq_familyDiagonal]
  refine Eq.trans ?_ (TopCat.homologyMap_cochainComplexMap_singularRelativeCup k u μ U V hU hV p q n
    hn a b)
  rw [toSmallCohomology, smallPairTo_pair U V h.1]
  rfl

end General

variable {k : Type} [CommRing k] {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

/-- Open sets form an excisive triad with their union. -/
theorem isExcisiveFamily_union {X : TopCat.{0}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    IsExcisiveFamily (ModuleCat.of k k) ![U, V] (U ∪ V) :=
  (isExcisiveFamily_pair_iff _ U V).2 (EquivHopf.isExcisiveTriad_of_isOpen _ hU hV)

/-- **Linearity over the cohomology of the space**: `(c ⌣ a) ⌣ f^*b = c ⌣ (a ⌣ f^*b)`. -/
theorem relCup_cupRel {U Z : Set X} (hU : IsOpen U) {f : C(X, M)} {A : Set M} (hA : IsOpen A)
    (hZ : ∀ x ∈ Z, ContinuousMap.id X x ∈ U ∨ f x ∈ A) {p q r m m' n : ℕ} (hpq : p + q = m)
    (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n) (c : AbsH k X p) (a : PairH k X U q)
    (b : PairH k M A r) :
    relCup (ContinuousMap.id X) f hU hA hZ hmr (cupRel U hpq a c) b =
      cupRel Z hpm (relCup (ContinuousMap.id X) f hU hA hZ hqr a b) c := by
  let W : Set X := f ⁻¹' A
  have hW : IsOpen W := hA.preimage f.continuous
  have hE := isExcisiveFamily_union (k := k) (X := TopCat.of X) hU hW
  have hid : MapsTo (ContinuousMap.id X) Z (U ∪ W) := hZ
  let b' : PairH k X W r := pairPull f (mapsTo_preimage f A) r b
  let e {i j : ℕ} (hij : i + r = j) (a : PairH k X U i) : PairH k X (U ∪ W) j :=
    excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom hE i r j hij a b'
  have key {i j : ℕ} (hij : i + r = j) (a : PairH k X U i) :
      relCup (ContinuousMap.id X) f hU hA hZ hij a b =
        pairPull (ContinuousMap.id X) hid j (e hij a) := by
    have h₁ : pairPull (ContinuousMap.id X) (fun _ hx => hx) i a = a := pairPull_id _ i a
    refine (TopCat.singularRelativeCupPullback_apply k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
      (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom (ContinuousMap.id X)) (TopCat.ofHom f) hU hA
      hZ i r j hij a b).trans ?_
    refine congrArg (pairPull (ContinuousMap.id X) hid j) ?_
    refine (singularRelativeCup_eq_excisiveCup k _ _ (X := TopCat.of X) U W _ _ hE i r j hij _
      b').trans ?_
    exact congrArg (e hij) h₁
  have hc : absPull (ContinuousMap.id X) p c = c := absPull_id p c
  have hcup {B : Set X} {i j : ℕ} (hij : p + i = j) (a : PairH k X B i) : cupRel B hij a c =
      (TopPair.ofSubset (X := TopCat.of X) B).singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p i j hij c a :=
    (TopPair.pullbackCup_apply (TopPair.ofSubset (X := TopCat.of X) B)
      (TopCat.ofHom (ContinuousMap.id X)) hij a c).trans
        (congrArg (fun c => (TopPair.ofSubset (X := TopCat.of X) B).singularCup k
          (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p i j hij c a) hc)
  have h₂ : e hmr (cupRel U hpq a c) = cupRel (U ∪ W) hpm (e hqr a) c := by
    rw [hcup, hcup]
    exact singularCup_excisiveCup k (by monoidal) (by monoidal) hE hE hpq hmr hqr hpm c a b'
  rw [key, key, h₂, pairPull_cupRel, hc]

/-- Naturality of the products in the first class. -/
theorem relCup_pairPull_left {N N' : Type} [TopologicalSpace N] [TopologicalSpace N'] {p q n : ℕ}
    {f₁ : C(X, N')} {f₂ : C(X, M)} {A₁' : Set N'} {A₁ : Set N} {A₂ : Set M} (h₁' : IsOpen A₁')
    (h₁ : IsOpen A₁) (h₂ : IsOpen A₂) (g : C(N', N)) (hg : MapsTo g A₁' A₁) {Z : Set X}
    (hZ' : ∀ x ∈ Z, f₁ x ∈ A₁' ∨ f₂ x ∈ A₂) (h : p + q = n) (a : PairH k N A₁ p)
    (b : PairH k M A₂ q) :
    relCup f₁ f₂ h₁' h₂ hZ' h (pairPull g hg p a) b =
      relCup (g.comp f₁) f₂ h₁ h₂ (fun x hx => (hZ' x hx).imp_left fun h => hg h) h a b := by
  have h₃ := TopCat.singularRelativeCupPullback_singularCohomologyMap k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom f₁)
    (TopCat.ofHom f₂) (TopCat.ofHom g) (TopCat.ofHom (ContinuousMap.id M)) h₁ h₂ h₁' h₂
    hg (fun _ hx => hx) (Z := Z) hZ' (fun x hx => (hZ' x hx).imp_left fun h => hg h) p q n h a b
  have h₄ := pairPull_id (k := k) (A := A₂) (fun _ hx => hx) q b
  refine Eq.trans ?_ h₃
  exact congrArg (fun b' => relCup f₁ f₂ h₁' h₂ hZ' h (pairPull g hg p a) b') h₄.symm

/-- Equal maps give equal products. -/
theorem relCup_congr {N : Type} [TopologicalSpace N] {p q n : ℕ} {f₁ g₁ : C(X, N)} {f₂ g₂ : C(X, M)}
    {A₁ : Set N} {A₂ : Set M} (h₁ : IsOpen A₁) (h₂ : IsOpen A₂) (e₁ : f₁ = g₁) (e₂ : f₂ = g₂)
    {Z : Set X} (hZ : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂) (hZ' : ∀ x ∈ Z, g₁ x ∈ A₁ ∨ g₂ x ∈ A₂)
    (h : p + q = n) (a : PairH k N A₁ p) (b : PairH k M A₂ q) :
    relCup f₁ f₂ h₁ h₂ hZ h a b = relCup g₁ g₂ h₁ h₂ hZ' h a b := by
  subst e₁ e₂
  rfl

/-- **Linearity**: `f₁^*(c ⌣ a) ⌣ f₂^*b = f₁^*c ⌣ (f₁^*a ⌣ f₂^*b)`. -/
theorem relCup_cupRel_left {N : Type} [TopologicalSpace N] {f₁ : C(X, N)} {f₂ : C(X, M)}
    {A₁ : Set N} {A₂ : Set M} (h₁ : IsOpen A₁) (h₂ : IsOpen A₂) {Z : Set X}
    (hZ : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂) {p q r m m' n : ℕ} (hpq : p + q = m)
    (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n) (c : AbsH k N p) (a : PairH k N A₁ q)
    (b : PairH k M A₂ r) :
    relCup f₁ f₂ h₁ h₂ hZ hmr (cupRel A₁ hpq a c) b =
      cupRel Z hpm (relCup f₁ f₂ h₁ h₂ hZ hqr a b) (absPull f₁ p c) := by
  have h₃ : IsOpen (f₁ ⁻¹' A₁) := h₁.preimage f₁.continuous
  have h₄ {i j : ℕ} (hij : i + r = j) (a : PairH k N A₁ i) : relCup f₁ f₂ h₁ h₂ hZ hij a b =
      relCup (ContinuousMap.id X) f₂ h₃ h₂ hZ hij (pairPull f₁ (mapsTo_preimage f₁ A₁) i a) b :=
    (relCup_pairPull_left (f₁ := ContinuousMap.id X) (f₂ := f₂) h₃ h₁ h₂ f₁
      (mapsTo_preimage f₁ A₁) hZ hij a b).symm
  rw [h₄, h₄, pairPull_cupRel, relCup_cupRel h₃ h₂ hZ hpq hmr hqr hpm]

section Euclidean

variable {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

theorem forall_mem_compl_zero {G F : Type} [Zero F] (a : G) (z : G × F)
    (hz : z ∈ ({(a, 0)}ᶜ : Set (G × F))) :
    z.1 ∈ ({a}ᶜ : Set G) ∨ z.2 ∈ ({0}ᶜ : Set F) := by
  by_contra h
  push Not at h
  exact hz (Prod.ext (not_not.1 h.1) (not_not.1 h.2))

/-- **The product of nonzero classes** of `(G, G ∖ a)` and `(F, F ∖ 0)` in the degrees of the
dimensions is not zero in the cohomology of `(G × F, G × F ∖ (a, 0))`. -/
theorem relCup_fst_snd_ne_zero (hG : 2 ≤ Module.finrank ℝ G) (hF : 2 ≤ Module.finrank ℝ F) {a : G}
    {s : PairH ℝ G {a}ᶜ (Module.finrank ℝ G)} (hs : s ≠ 0)
    {u : PairH ℝ F {0}ᶜ (Module.finrank ℝ F)} (hu : u ≠ 0)
    (h : Module.finrank ℝ G + Module.finrank ℝ F = n) :
    relCup (ContinuousMap.fst : C(G × F, G)) ContinuousMap.snd isOpen_compl_singleton
      isOpen_compl_singleton (forall_mem_compl_zero a) h s u ≠ 0 := by
  obtain ⟨u₀, -, -, hu₀⟩ := exists_generator F
  have hspan : Submodule.span ℝ {u} = ⊤ := by
    obtain ⟨c, hc⟩ := hu₀ u
    have hc₀ : c ≠ 0 := fun h => hu (by rw [hc, h, zero_smul])
    refine Submodule.eq_top_iff'.2 fun v => Submodule.mem_span_singleton.2 ?_
    obtain ⟨c', hc'⟩ := hu₀ v
    exact ⟨c' * c⁻¹, by rw [hc, hc', smul_smul, inv_mul_cancel_right₀ hc₀]⟩
  -- the class of the sphere
  let i : C(G, OnePoint G) :=
    ⟨fun x => ((x - a : G) : OnePoint G), OnePoint.continuous_coe.comp (by fun_prop)⟩
  have hie : IsOpenEmbedding i :=
    OnePoint.isOpenEmbedding_coe.comp (Homeomorph.subRight a).isOpenEmbedding
  have hi (x : G) : i x = ((0 : G) : OnePoint G) ↔ x = a :=
    OnePoint.coe_injective.eq_iff.trans sub_eq_zero
  have hi' : MapsTo i {a}ᶜ {((0 : G) : OnePoint G)}ᶜ := fun x hx h => hx ((hi x).1 h)
  obtain ⟨s', rfl⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℝ) hie isClosed_singleton
    (by rintro _ rfl; exact ⟨a, (hi a).2 rfl⟩) hi' (fun x hx h => hx ((hi x).2 h)) _).2 s
  have hs' : s' ≠ 0 := fun h => hs (by rw [h, map_zero])
  let c : C(G × F, OnePoint G) :=
    ⟨fun z => (z.1 : OnePoint G), OnePoint.continuous_coe.comp continuous_fst⟩
  let σ : C(G × F, G × F) := ⟨fun z => (z.1 + a, z.2), by fun_prop⟩
  have hσ : MapsTo σ {(0, 0)}ᶜ {(a, 0)}ᶜ := fun z hz h => hz (Prod.ext
    (add_eq_right.1 (congrArg Prod.fst h : z.1 + a = a)) (congrArg Prod.snd h : z.2 = 0))
  have hc : ∀ z ∈ ({0}ᶜ : Set (G × F)), c z ∈ ({((0 : G) : OnePoint G)}ᶜ : Set _) ∨
      z.2 ∈ ({0}ᶜ : Set F) := fun z hz =>
    (forall_mem_compl_zero 0 z hz).imp_left fun h h' => h (OnePoint.coe_injective h')
  have h₁ := relCup_ne_zero hG hF hs' hspan h hc
  refine fun h₂ => h₁ ?_
  have h₃ := relCup_pairPull_left (f₁ := (ContinuousMap.fst : C(G × F, G)))
    (f₂ := ContinuousMap.snd) (A₂ := {0}ᶜ) isOpen_compl_singleton isOpen_compl_singleton
    isOpen_compl_singleton i hi' (forall_mem_compl_zero a) h s' u
  have h₄ := (congrArg (pairPull σ hσ n) (h₃.symm.trans h₂)).trans (map_zero _)
  rw [pairPull_relCup] at h₄
  refine (relCup_congr _ _ (ContinuousMap.ext fun z => ?_) rfl _ _ h s' u).trans h₄
  exact congrArg _ (add_sub_cancel_right z.1 a).symm

end Euclidean

end TopComb.BaseBordism
