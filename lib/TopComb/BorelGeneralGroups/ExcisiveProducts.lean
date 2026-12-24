module

public import TopComb.BorelGeneralGroups.FamilyDiagonals

/-!
# Relative cup products for excisive triads

Let `U`, `V ⊆ S` be subsets of a space `X` such that the sum of the chains of `U` and of `V` has in
`X` the relative homology of `(X, S)` (`TopComb.IsExcisiveFamily`); for `S = U ∪ V` this is the
condition that `(X; U, V)` is an excisive triad. The relative cup product is a bilinear map

`Hᵖ(X, U) × H^q(X, V) → H^{p+q}(X, S)`.

* `TopComb.excisiveCup`: the product;
* `TopComb.excisiveCup_naturality`: naturality;
* `TopComb.singularCohomologyMap_excisiveCup_eq_singularCup`: the restriction to `(X, V)` is the
  product of an absolute and a relative class;
* `TopComb.singularCohomologyπ_excisiveCup`: the image in absolute cohomology is the cup product;
* `TopComb.excisiveCup_assoc`: associativity;
* `TopComb.singularCup_excisiveCup`: linearity over the cohomology of `X`;
* `TopComb.excisiveCup_gradedComm`: graded commutativity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopCat Set

universe w v u

namespace TopComb

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  {R S T M N L : C} {X Y : TopCat.{w}} {ι κ : Type}

/-- The quotient maps to the chains of `(X, U)` and of `(X, V)` satisfy the condition
`TopComb.VanishOn` for the family `U`, `V`. -/
theorem vanishOn_pair (U V : Set X) :
    VanishOn ![U, V] ((TopPair.ofSubset U).singularChainComplexπ R)
      ((TopPair.ofSubset V).singularChainComplexπ S) :=
  Fin.forall_fin_two.2
    ⟨.inl (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset U) R),
      .inr (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset V) S)⟩

section Pull

variable (k : Type*) [CommRing k] [Linear k C]

/-- The cohomology of the relative chains of a family. -/
abbrev smallCohomology (T : C) (L : C) (F : ι → Set X) (n : ℕ) : ModuleCat k :=
  (((smallPair F).chainComplex T).linearYonedaObj k L).homology n

/-- The map from the cohomology of `(X, S)` to the cohomology of the relative chains of a family of
subsets of `S`. -/
def toSmallCohomology (T L : C) (F : ι → Set X) {Z : Set X} (hZ : ∀ i, F i ⊆ Z) (n : ℕ) :
    (TopPair.ofSubset Z).singularCohomology T k L n ⟶ smallCohomology k T L F n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
    (SSetPair.chainComplexMap (smallPairTo F hZ) T).op) n

/-- For an excisive family the map from the cohomology of `(X, Z)` to that of the relative chains of
the family is an isomorphism. -/
theorem isIso_toSmallCohomology [Projective T] (L : C) {F : ι → Set X} {Z : Set X}
    (h : IsExcisiveFamily T F Z) (n : ℕ) : IsIso (toSmallCohomology k T L F h.1 n) :=
  isIso_homologyMap_of_isExcisiveFamily h k L n

/-- For an excisive family the map from the cohomology of `(X, Z)` to that of the relative chains of
the family is injective. -/
theorem injective_toSmallCohomology [Projective T] (L : C) {F : ι → Set X} {Z : Set X}
    (h : IsExcisiveFamily T F Z) (n : ℕ) :
    Function.Injective (toSmallCohomology k T L F h.1 n) := by
  have := isIso_toSmallCohomology k L h n
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The map on the cohomology of the relative chains of families induced by a map of spaces. -/
def smallCohomologyMap (T L : C) (F : ι → Set X) (F' : κ → Set Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (F i) (F' (r i))) (n : ℕ) :
    smallCohomology k T L F' n ⟶ smallCohomology k T L F n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
    (SSetPair.chainComplexMap (smallPairMap F F' f r hf) T).op) n

/-- Naturality of `TopComb.toSmallCohomology` for maps of spaces. -/
theorem toSmallCohomology_naturality (T L : C) (F : ι → Set X) (F' : κ → Set Y) (f : X ⟶ Y)
    (r : ι → κ) (hf : ∀ i, MapsTo f (F i) (F' (r i))) {Z : Set X} (hZ : ∀ i, F i ⊆ Z) {Z' : Set Y}
    (hZ' : ∀ i, F' i ⊆ Z') (h : MapsTo f Z Z') (n : ℕ)
    (x : (TopPair.ofSubset Z').singularCohomology T k L n) :
    toSmallCohomology k T L F hZ n (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f h) n x) =
      smallCohomologyMap k T L F F' f r hf n (toSmallCohomology k T L F' hZ' n x) := by
  have h1 := congrArg (SSetPair.chainComplexMap · T)
    (smallPairMap_comp_smallPairTo F F' f r hf hZ hZ' h)
  have h2 : SSetPair.chainComplexMap (smallPairMap F F' f r hf) T ≫
      SSetPair.chainComplexMap (smallPairTo F' hZ') T =
      SSetPair.chainComplexMap (smallPairTo F hZ) T ≫
        SSetPair.chainComplexMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap f h)) T :=
    (Functor.map_comp _ _ _).symm.trans (h1.trans (Functor.map_comp _ _ _))
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n x).symm.trans
    (Eq.trans ?_ (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n x))
  exact congrArg (fun φ : (smallPair F).chainComplex T ⟶
    (TopPair.toSSetPair.obj (TopPair.ofSubset Z')).chainComplex T ↦
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map φ.op) n x)
    h2.symm

/-- Compatibility of `TopComb.toSmallCohomology` with refinements of families. -/
theorem toSmallCohomology_refine (T L : C) (F : ι → Set X) (F' : κ → Set X) (r : ι → κ)
    (hf : ∀ i, MapsTo (𝟙 X) (F i) (F' (r i))) {Z : Set X} (hZ : ∀ i, F i ⊆ Z)
    (hZ' : ∀ i, F' i ⊆ Z) (n : ℕ) (x : (TopPair.ofSubset Z).singularCohomology T k L n) :
    toSmallCohomology k T L F hZ n x =
      smallCohomologyMap k T L F F' (𝟙 X) r hf n (toSmallCohomology k T L F' hZ' n x) := by
  have h2 : SSetPair.chainComplexMap (smallPairMap F F' (𝟙 X) r hf) T ≫
      SSetPair.chainComplexMap (smallPairTo F' hZ') T =
      SSetPair.chainComplexMap (smallPairTo F hZ) T :=
    (Functor.map_comp _ _ _).symm.trans (congrArg (SSetPair.chainComplexMap · T)
      (smallPairMap_id_comp_smallPairTo F F' r hf hZ hZ'))
  refine Eq.trans ?_ (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n x)
  exact congrArg (fun φ : (smallPair F).chainComplex T ⟶
    (TopPair.toSSetPair.obj (TopPair.ofSubset Z)).chainComplex T ↦
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map φ.op) n x)
    h2.symm

omit [HasCoproducts.{w} C] in
/-- The identity of a chain complex induces the identity in cohomology. -/
theorem homologyMap_linearYoneda_id (L : C) (K : ChainComplex C ℕ) (n : ℕ)
    (x : (K.linearYonedaObj k L).homology n) :
    HomologicalComplex.homologyMap (K := K.linearYonedaObj k L) (L := K.linearYonedaObj k L)
      ((TauCeti.ChainComplex.linearYonedaFunctor k L).map (𝟙 K).op) n x = x :=
  ConcreteCategory.congr_hom ((congrArg (HomologicalComplex.homologyMap · n)
    ((TauCeti.ChainComplex.linearYonedaFunctor k L).map_id _)).trans
      (HomologicalComplex.homologyMap_id _ n)) x

end Pull

section Product

variable [MonoidalCategory C] [MonoidalPreadditive C]
  (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- **The relative cup product** `Hᵖ(X, U) × H^q(X, V) → Hⁿ(X, Z)`, `p + q = n`, for subsets
`U`, `V` of `Z` such that the sum of their chains computes the homology of `(X, Z)`. -/
def excisiveCup [Projective T] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V Z : Set X}
    (h : IsExcisiveFamily T ![U, V] Z) (p q n : ℕ) (hn : p + q = n) :
    (TopPair.ofSubset U).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset V).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset Z).singularCohomology T k L n :=
  have := isIso_toSmallCohomology k L h n
  (TauCeti.ChainComplex.cup k (familyDiagonal ![U, V] (vanishOn_pair U V) u) μ p q n hn).compr₂
    (inv (toSmallCohomology k T L ![U, V] h.1 n)).hom

variable [Projective T]

/-- The relative cup product is characterized by its image in the cohomology of the relative
chains of the two sets. -/
theorem toSmallCohomology_excisiveCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V Z : Set X}
    (h : IsExcisiveFamily T ![U, V] Z) (p q n : ℕ) (hn : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    toSmallCohomology k T L ![U, V] h.1 n (excisiveCup k u μ h p q n hn a b) =
      TauCeti.ChainComplex.cup k (familyDiagonal ![U, V] (vanishOn_pair U V) u) μ p q n hn a b := by
  have := isIso_toSmallCohomology k L h n
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (toSmallCohomology k T L ![U, V] h.1 n)) _

/-- **Naturality of the relative cup product.** -/
theorem excisiveCup_naturality (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V Z : Set X} {U' V' Z' : Set Y}
    (h : IsExcisiveFamily T ![U, V] Z) (h' : IsExcisiveFamily T ![U', V'] Z') (f : X ⟶ Y)
    (hU : MapsTo f U U') (hV : MapsTo f V V') (hZ : MapsTo f Z Z') (p q n : ℕ) (hn : p + q = n)
    (a : (TopPair.ofSubset U').singularCohomology R k M p)
    (b : (TopPair.ofSubset V').singularCohomology S k N q) :
    excisiveCup k u μ h p q n hn (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hU) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hV) q b) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hZ) n
        (excisiveCup k u μ h' p q n hn a b) := by
  apply injective_toSmallCohomology k L h n
  rw [toSmallCohomology_excisiveCup, toSmallCohomology_naturality k T L ![U, V] ![U', V'] f id
    (Fin.forall_fin_two.2 ⟨hU, hV⟩) h.1 h'.1 hZ, toSmallCohomology_excisiveCup]
  have hU' := TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap f hU) R
  have hV' := TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap f hV) S
  rw [TopPair.ofSubsetMap_fst] at hU' hV'
  exact TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _
    (familyDiagonal_naturality (vanishOn_pair U V) (vanishOn_pair U' V') u f id
      (Fin.forall_fin_two.2 ⟨hU, hV⟩) _ _ hU'.symm hV'.symm) p q n hn a b

/-- **Restriction to one of the two sets**: the restriction of `a ⌣ b` to `(X, V)` is the product
of the image of `a` in the cohomology of `X` and the relative class `b`. -/
theorem singularCohomologyMap_excisiveCup_eq_singularCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    {U V Z : Set X} (h : IsExcisiveFamily T ![U, V] Z) (hV : MapsTo (𝟙 X) V Z) (p q n : ℕ)
    (hn : p + q = n) (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hV) n
        (excisiveCup k u μ h p q n hn a b) =
      (TopPair.ofSubset V).singularCup k u μ p q n hn
        ((TopPair.ofSubset U).singularCohomologyπ R k M p a) b := by
  let j := pairToSmall ![U, V] (i := 1) (Subset.refl V)
  have h1 : SSetPair.chainComplexMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) hV)) T =
      SSetPair.chainComplexMap j T ≫ SSetPair.chainComplexMap (smallPairTo ![U, V] h.1) T :=
    (congrArg (SSetPair.chainComplexMap · T)
      (pairToSmall_comp_smallPairTo ![U, V] (i := 1) (Subset.refl V) h.1 hV)).symm.trans
      (Functor.map_comp _ _ _)
  have h2 : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hV) n
        (excisiveCup k u μ h p q n hn a b) =
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
        (SSetPair.chainComplexMap j T).op) n
        (toSmallCohomology k T L ![U, V] h.1 n (excisiveCup k u μ h p q n hn a b)) := by
    refine Eq.trans ?_
      (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n _)
    exact congrArg (fun φ : (TopPair.toSSetPair.obj (TopPair.ofSubset V)).chainComplex T ⟶
      (TopPair.toSSetPair.obj (TopPair.ofSubset Z)).chainComplex T ↦
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map φ.op) n
        (excisiveCup k u μ h p q n hn a b)) h1
  rw [h2, toSmallCohomology_excisiveCup, TopPair.singularCup_def, TopPair.singularCohomologyπ,
    TopPair.singularCochainComplexShortComplex_f_eq]
  have h3 := pairToSmall_comp_familyDiagonal U V u (vanishOn_pair (R := R) (S := S) U V)
  have h4 := TauCeti.ChainComplex.cup_naturality (k := k) _ μ _ _ _ _ h3 p q n hn a b
  refine h4.symm.trans (congrArg (TauCeti.ChainComplex.cup k _ μ p q n hn _) ?_)
  exact homologyMap_linearYoneda_id k N _ q b

/-- **Compatibility with the absolute cup product.** -/
theorem singularCohomologyπ_excisiveCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V Z : Set X}
    (h : IsExcisiveFamily T ![U, V] Z) (p q n : ℕ) (hn : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    (TopPair.ofSubset Z).singularCohomologyπ T k L n (excisiveCup k u μ h p q n hn a b) =
      X.singularCup k u μ p q n hn ((TopPair.ofSubset U).singularCohomologyπ R k M p a)
        ((TopPair.ofSubset V).singularCohomologyπ S k N q b) := by
  have hV : MapsTo (𝟙 X) V Z := h.1 1
  refine Eq.trans ?_ ((congrArg ((TopPair.ofSubset V).singularCohomologyπ T k L n)
    (singularCohomologyMap_excisiveCup_eq_singularCup k u μ h hV p q n hn a b)).trans
      ((TopPair.ofSubset V).singularCohomologyπ_singularCup k u μ p q n hn _ b))
  have h1 := TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (R := T) (k := k)
    (M := L) (𝟙 X) hV n (excisiveCup k u μ h p q n hn a b)
  rw [TopCat.singularCohomologyMap_id] at h1
  exact h1.symm

/-- **Associativity of relative cup products.** The hypotheses are those needed for the four
products and that the sum of the chains of the three sets computes the homology of `(X, Z)`. -/
theorem excisiveCup_assoc {R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C} [Projective T₁₂] [Projective T₂₃]
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {U V W Z₁₂ Z₂₃ Z : Set X} (h₁₂ : IsExcisiveFamily T₁₂ ![U, V] Z₁₂)
    (h₁ : IsExcisiveFamily T ![Z₁₂, W] Z) (h₂₃ : IsExcisiveFamily T₂₃ ![V, W] Z₂₃)
    (h₂ : IsExcisiveFamily T ![U, Z₂₃] Z) (h₃ : IsExcisiveFamily T ![U, V, W] Z)
    {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (a : (TopPair.ofSubset U).singularCohomology R₁ k M₁ p)
    (b : (TopPair.ofSubset V).singularCohomology R₂ k M₂ q)
    (c : (TopPair.ofSubset W).singularCohomology R₃ k M₃ r) :
    excisiveCup k u μ h₁ m r n hmr (excisiveCup k u₁₂ μ₁₂ h₁₂ p q m hpq a b) c =
      excisiveCup k u' μ' h₂ p m' n hpm a (excisiveCup k u₂₃ μ₂₃ h₂₃ q r m' hqr b c) := by
  apply injective_toSmallCohomology k L h₃ n
  have r₁ : ∀ i, MapsTo (𝟙 X) (![U, V, W] i) (![Z₁₂, W] (![0, 0, 1] i)) :=
    Fin.forall_fin_succ.2 ⟨h₁₂.1 0, Fin.forall_fin_two.2 ⟨h₁₂.1 1, mapsTo_id W⟩⟩
  have r₂ : ∀ i, MapsTo (𝟙 X) (![U, V, W] i) (![U, Z₂₃] (![0, 1, 1] i)) :=
    Fin.forall_fin_succ.2 ⟨mapsTo_id U, Fin.forall_fin_two.2 ⟨h₂₃.1 0, h₂₃.1 1⟩⟩
  have v₁ : VanishOn ![U, V, W] ((smallPair ![U, V]).chainComplexπ T₁₂)
      ((TopPair.ofSubset W).singularChainComplexπ R₃) := Fin.forall_fin_succ.2
    ⟨.inl (chainComplexMap_comp_chainComplexπ_eq_zero ![U, V] (i := 0) (Subset.refl U)),
      Fin.forall_fin_two.2
        ⟨.inl (chainComplexMap_comp_chainComplexπ_eq_zero ![U, V] (i := 1) (Subset.refl V)),
          .inr (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset W) R₃)⟩⟩
  have v₂ : VanishOn ![U, V, W] ((TopPair.ofSubset U).singularChainComplexπ R₁)
      ((smallPair ![V, W]).chainComplexπ T₂₃) := Fin.forall_fin_succ.2
    ⟨.inl (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset U) R₁),
      Fin.forall_fin_two.2
        ⟨.inr (chainComplexMap_comp_chainComplexπ_eq_zero ![V, W] (i := 0) (Subset.refl V)),
          .inr (chainComplexMap_comp_chainComplexπ_eq_zero ![V, W] (i := 1) (Subset.refl W))⟩⟩
  have e₁ := familyDiagonal_naturality v₁ (vanishOn_pair Z₁₂ W) u (𝟙 X) ![0, 0, 1] r₁
    (SSetPair.chainComplexMap (smallPairTo ![U, V] h₁₂.1) T₁₂) (𝟙 _)
    ((chainComplexπ_comp_smallPairTo ![U, V] h₁₂.1 T₁₂).trans (chainComplexMap_map_id_comp _).symm)
    ((Category.comp_id _).trans (chainComplexMap_map_id_comp _).symm)
  have e₂ := familyDiagonal_naturality v₂ (vanishOn_pair U Z₂₃) u' (𝟙 X) ![0, 1, 1] r₂ (𝟙 _)
    (SSetPair.chainComplexMap (smallPairTo ![V, W] h₂₃.1) T₂₃)
    ((Category.comp_id _).trans (chainComplexMap_map_id_comp _).symm)
    ((chainComplexπ_comp_smallPairTo ![V, W] h₂₃.1 T₂₃).trans (chainComplexMap_map_id_comp _).symm)
  rw [toSmallCohomology_refine k T L ![U, V, W] ![Z₁₂, W] ![0, 0, 1] r₁ h₃.1 h₁.1,
    toSmallCohomology_refine k T L ![U, V, W] ![U, Z₂₃] ![0, 1, 1] r₂ h₃.1 h₂.1,
    toSmallCohomology_excisiveCup, toSmallCohomology_excisiveCup]
  refine (TauCeti.ChainComplex.cup_naturality (k := k) _ μ _ _ _ _ e₁ m r n hmr _ c).symm.trans ?_
  refine Eq.trans ?_ (TauCeti.ChainComplex.cup_naturality (k := k) _ μ' _ _ _ _ e₂ p m' n hpm a _)
  rw [homologyMap_linearYoneda_id, homologyMap_linearYoneda_id]
  have q₁ := toSmallCohomology_excisiveCup k u₁₂ μ₁₂ h₁₂ p q m hpq a b
  have q₂ := toSmallCohomology_excisiveCup k u₂₃ μ₂₃ h₂₃ q r m' hqr b c
  refine (congrArg (fun x ↦ TauCeti.ChainComplex.cup k _ μ m r n hmr x c) q₁).trans ?_
  refine Eq.trans ?_ (congrArg (TauCeti.ChainComplex.cup k _ μ' p m' n hpm a) q₂).symm
  have := epi_chainComplexπ (T := T) ![U, V, W]
  exact cup_assoc_of_comp_diagonal X k hu hμ
    (familyDiagonal_comp ![U, V] (vanishOn_pair U V) u₁₂) (familyDiagonal_comp ![U, V, W] v₁ u)
    (familyDiagonal_comp ![V, W] (vanishOn_pair V W) u₂₃) (familyDiagonal_comp ![U, V, W] v₂ u')
    hpq hmr hqr hpm a b c

/-- **Linearity over the cohomology of `X`**: `c ⌣ (a ⌣ b) = (c ⌣ a) ⌣ b` for a class `c` in the
cohomology of `X`. -/
theorem singularCup_excisiveCup {R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C} [Projective T₂₃]
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ L} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ L}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {U V Z : Set X} (h : IsExcisiveFamily T ![U, V] Z) (h' : IsExcisiveFamily T₂₃ ![U, V] Z)
    {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (c : X.singularCohomology R₁ k M₁ p) (a : (TopPair.ofSubset U).singularCohomology R₂ k M₂ q)
    (b : (TopPair.ofSubset V).singularCohomology R₃ k M₃ r) :
    excisiveCup k u μ h m r n hmr ((TopPair.ofSubset U).singularCup k u₁₂ μ₁₂ p q m hpq c a) b =
      (TopPair.ofSubset Z).singularCup k u' μ' p m' n hpm c
        (excisiveCup k u₂₃ μ₂₃ h' q r m' hqr a b) := by
  apply injective_toSmallCohomology k L h n
  rw [toSmallCohomology_excisiveCup, TopPair.singularCup_def, TopPair.singularCup_def]
  have e₁ := smallPairTo_comp_rightDiagonal ![U, V] h.1 u'
  refine Eq.trans ?_ (TauCeti.ChainComplex.cup_naturality (k := k) _ μ' _ _ _ _ e₁ p m' n hpm c _)
  have q₂ := toSmallCohomology_excisiveCup k u₂₃ μ₂₃ h' q r m' hqr a b
  refine Eq.trans ?_ (congrArg₂ (fun x y ↦ TauCeti.ChainComplex.cup k _ μ' p m' n hpm x y)
    (homologyMap_linearYoneda_id k M₁ _ p c) q₂).symm
  have := epi_chainComplexπ (T := T) ![U, V]
  refine cup_assoc_of_comp_diagonal X k hu hμ (g₁ := 𝟙 _)
    (singularChainComplexπ_comp_rightDiagonal U u₁₂)
    (familyDiagonal_comp ![U, V] (vanishOn_pair U V) u)
    (familyDiagonal_comp ![U, V] (vanishOn_pair U V) u₂₃)
    (familyDiagonal_comp ![U, V] (vanishOn_id_chainComplexπ ![U, V]) u') hpq hmr hqr hpm c a b

/-- **Graded commutativity of relative cup products.** -/
theorem excisiveCup_gradedComm [BraidedCategory C]
    [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
    [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]
    {u : T ⟶ R ⊗ S} {u' : T ⟶ S ⊗ R} (hu : u ≫ (β_ R S).hom = u') {μ : M ⊗ N ⟶ L}
    {μ' : N ⊗ M ⟶ L} (hμ : (β_ M N).hom ≫ μ' = μ) {U V Z : Set X}
    (h : IsExcisiveFamily T ![U, V] Z) (h' : IsExcisiveFamily T ![V, U] Z)
    {p q n : ℕ} (hn : p + q = n) (hn' : q + p = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    excisiveCup k u' μ' h' q p n hn' b a =
      ((-1 : ℤ) ^ (p * q)) • excisiveCup k u μ h p q n hn a b := by
  subst hu hμ
  apply injective_toSmallCohomology k L h n
  have r : ∀ i, MapsTo (𝟙 X) (![U, V] i) (![V, U] (![1, 0] i)) :=
    Fin.forall_fin_two.2 ⟨mapsTo_id U, mapsTo_id V⟩
  have e := familyDiagonal_naturality (vanishOn_pair (R := R) (S := S) U V).symm
    (vanishOn_pair V U) (u ≫ (β_ R S).hom) (𝟙 X) ![1, 0] r (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (chainComplexMap_map_id_comp _).symm)
    ((Category.comp_id _).trans (chainComplexMap_map_id_comp _).symm)
  rw [toSmallCohomology_refine k T L ![U, V] ![V, U] ![1, 0] r h.1 h'.1, map_zsmul,
    toSmallCohomology_excisiveCup, toSmallCohomology_excisiveCup]
  refine (TauCeti.ChainComplex.cup_naturality (k := k) _ μ' _ _ _ _ e q p n hn' b a).symm.trans ?_
  rw [homologyMap_linearYoneda_id, homologyMap_linearYoneda_id,
    ← TauCeti.ChainComplex.cup_eq_of_homotopy
      (H := familyDiagonalHomotopy (vanishOn_pair (R := R) (S := S) U V) u)]
  exact TauCeti.NatChainComplex.cup_koszulBraidingHom _ _ k _ μ' hn a b

end Product

end TopComb
