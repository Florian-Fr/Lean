module

public import TopComb.BorelGeneralGroups.SmallFamilies

/-!
# Diagonals on the relative chains of a family of subspaces

Let `F` be a family of subsets of `X` and let `g₁ : C(X) ⟶ K₁`, `g₂ : C(X) ⟶ K₂` be chain maps such
that for each member of `F` one of the two maps vanishes on its chains. The Alexander–Whitney
diagonal of `X` followed by `g₁ ⊗ g₂` then vanishes on the sum of the chains of the members and
gives a diagonal on the relative chains of the family.

* `TopComb.familyDiagonal`: the diagonal, with `TopComb.familyDiagonal_comp`;
* `TopComb.familyDiagonalHomotopy`: the interchange of the two factors, up to chain homotopy;
* `TopComb.cup_assoc_of_comp_diagonal`: associativity of the cup products along diagonals that are
  induced by the diagonal of `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopCat Set

universe w v u

namespace TopComb

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Diagonals

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T : C} {X Y : TopCat.{w}} {ι κ : Type}

/-- The condition that for each member of the family one of two chain maps vanishes on its
chains. -/
def VanishOn (F : ι → Set X) {K₁ K₂ : ChainComplex C ℕ} (g₁ : (toSSet.obj X).chainComplex R ⟶ K₁)
    (g₂ : (toSSet.obj X).chainComplex S ⟶ K₂) : Prop :=
  ∀ i, SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (F i)))) R ≫ g₁ = 0 ∨
    SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (F i)))) S ≫ g₂ = 0

/-- The composite of the diagonal with `g₁ ⊗ g₂` vanishes on the simplices contained in a member of
the family. -/
theorem VanishOn.comp_diagonal_eq_zero {F : ι → Set X} {K₁ K₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    (h : VanishOn F g₁ g₂) (u : T ⟶ R ⊗ S) :
    SSet.chainComplexMap (X.smallSingularSubcomplex F).ι T ≫ X.alexanderWhitneyDiagonal u ≫
      (g₁ ⊗ₘ g₂) = 0 := by
  refine chainComplexMap_smallSingularSubcomplex_ι_comp_eq_zero F _ fun i ↦ ?_
  rw [alexanderWhitneyDiagonal_naturality_assoc, tensorHom_comp_tensorHom]
  rcases h i with h | h
  · rw [h]
    exact (congrArg _ (HomologicalComplex.mapBifunctorMap_zero_left _ _ _ _ _)).trans comp_zero
  · rw [h]
    exact (congrArg _ (HomologicalComplex.mapBifunctorMap_zero_right _ _ _ _ _)).trans comp_zero

/-- The diagonal on the relative chains of a family, with values in the tensor product of two
quotients of the chains of `X`. -/
def familyDiagonal (F : ι → Set X) {K₁ K₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    (h : VanishOn F g₁ g₂) (u : T ⟶ R ⊗ S) : (smallPair F).chainComplex T ⟶ K₁ ⊗ K₂ :=
  (CokernelCofork.IsColimit.desc' ((smallPair F).isColimitCokernelCoforkChainComplex T)
    (X.alexanderWhitneyDiagonal u ≫ (g₁ ⊗ₘ g₂)) (h.comp_diagonal_eq_zero u)).1

/-- The diagonal on the relative chains of a family is induced by the diagonal of `X`. -/
@[reassoc]
theorem familyDiagonal_comp (F : ι → Set X) {K₁ K₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    (h : VanishOn F g₁ g₂) (u : T ⟶ R ⊗ S) :
    (smallPair F).chainComplexπ T ≫ familyDiagonal F h u =
      X.alexanderWhitneyDiagonal u ≫ (g₁ ⊗ₘ g₂) :=
  (CokernelCofork.IsColimit.desc' ((smallPair F).isColimitCokernelCoforkChainComplex T) _
    (h.comp_diagonal_eq_zero u)).2

/-- Naturality of the diagonals for maps of spaces and of the quotients of their chains. -/
theorem familyDiagonal_naturality {F : ι → Set X} {F' : κ → Set Y} {K₁ K₂ L₁ L₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    {l₁ : (toSSet.obj Y).chainComplex R ⟶ L₁} {l₂ : (toSSet.obj Y).chainComplex S ⟶ L₂}
    (h : VanishOn F g₁ g₂) (h' : VanishOn F' l₁ l₂) (u : T ⟶ R ⊗ S)
    (f : X ⟶ Y) (r : ι → κ) (hf : ∀ i, MapsTo f (F i) (F' (r i))) (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (h₁ : g₁ ≫ φ₁ = SSet.chainComplexMap (toSSet.map f) R ≫ l₁)
    (h₂ : g₂ ≫ φ₂ = SSet.chainComplexMap (toSSet.map f) S ≫ l₂) :
    SSetPair.chainComplexMap (smallPairMap F F' f r hf) T ≫ familyDiagonal F' h' u =
      familyDiagonal F h u ≫ (φ₁ ⊗ₘ φ₂) := by
  rw [← cancel_epi ((smallPair F).chainComplexπ T), ← SSetPair.chainComplexπ_naturality_assoc,
    familyDiagonal_comp_assoc, familyDiagonal_comp, smallPairMap_right]
  refine (alexanderWhitneyDiagonal_naturality_assoc f u _).trans <|
    (congrArg (_ ≫ ·) ((tensorHom_comp_tensorHom (SSet.chainComplexMap (toSSet.map f) R)
      (SSet.chainComplexMap (toSSet.map f) S) l₁ l₂).trans ?_)).trans (Category.assoc _ _ _).symm
  exact (congrArg₂ (· ⊗ₘ ·) h₁.symm h₂.symm).trans (tensorHom_comp_tensorHom _ _ _ _).symm

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The chain map of the identity of a simplicial set, followed by another chain map. -/
theorem chainComplexMap_id_comp (K : SSet.{w}) {D : ChainComplex C ℕ} (φ : K.chainComplex T ⟶ D) :
    SSet.chainComplexMap (𝟙 K) T ≫ φ = φ :=
  (congrArg (· ≫ φ) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The chain map of the identity of a space, followed by another chain map. -/
theorem chainComplexMap_map_id_comp {D : ChainComplex C ℕ} (φ : (toSSet.obj X).chainComplex T ⟶ D) :
    SSet.chainComplexMap (toSSet.map (𝟙 X)) T ≫ φ = φ := by
  rw [CategoryTheory.Functor.map_id, chainComplexMap_id_comp]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The quotient map to the relative chains of a family factors through the chains relative to a
subset of a member. -/
@[reassoc]
theorem chainComplexπ_comp_pairToSmall (F : ι → Set X) {A : Set X} {i : ι} (hA : A ⊆ F i) (T : C) :
    (TopPair.ofSubset A).singularChainComplexπ T ≫ SSetPair.chainComplexMap (pairToSmall F hA) T =
      (smallPair F).chainComplexπ T := by
  have h := SSetPair.chainComplexπ_naturality T (pairToSmall F hA)
  rw [pairToSmall_right] at h
  exact h.symm.trans (chainComplexMap_id_comp _ _)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The quotient map to the chains relative to a set which contains the members of a family factors
through the relative chains of the family. -/
@[reassoc]
theorem chainComplexπ_comp_smallPairTo (F : ι → Set X) {Z : Set X} (hZ : ∀ i, F i ⊆ Z) (T : C) :
    (smallPair F).chainComplexπ T ≫ SSetPair.chainComplexMap (smallPairTo F hZ) T =
      (TopPair.ofSubset Z).singularChainComplexπ T := by
  have h := SSetPair.chainComplexπ_naturality T (smallPairTo F hZ)
  rw [smallPairTo_right] at h
  exact h.symm.trans (chainComplexMap_id_comp _ _)

/-- The restriction of the diagonal of the family `{U, V}` to the chains of `(X, V)` is the diagonal
`C(X, V) → C(X) ⊗ C(X, V)`, followed by the quotient map to the chains of `(X, U)`. -/
theorem pairToSmall_comp_familyDiagonal (U V : Set X) (u : T ⟶ R ⊗ S)
    (h : VanishOn ![U, V] ((TopPair.ofSubset U).singularChainComplexπ R)
      ((TopPair.ofSubset V).singularChainComplexπ S)) :
    SSetPair.chainComplexMap (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T ≫
        familyDiagonal ![U, V] h u =
      (TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u ≫
        ((TopPair.ofSubset U).singularChainComplexπ R ⊗ₘ 𝟙 _) := by
  rw [← cancel_epi ((TopPair.ofSubset V).singularChainComplexπ T)]
  refine (chainComplexπ_comp_pairToSmall_assoc ![U, V] (i := 1) (Subset.refl V) T _).trans ?_
  refine (familyDiagonal_comp ![U, V] h u).trans ?_
  refine Eq.trans ?_ (TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal_assoc
    (TopPair.ofSubset V) u ((TopPair.ofSubset U).singularChainComplexπ R ⊗ₘ 𝟙 _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (X.alexanderWhitneyDiagonal u ≫ ·) ?_
  exact ((whiskerLeft_comp_tensorHom _ _ _).trans
    (congrArg (_ ⊗ₘ ·) (Category.comp_id _))).symm

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The quotient by the chains of the members of the family is a quotient that vanishes on the
chains of the members. -/
theorem vanishOn_id_chainComplexπ (F : ι → Set X) :
    VanishOn F (𝟙 ((toSSet.obj X).chainComplex R)) ((smallPair F).chainComplexπ S) := by
  refine fun i ↦ .inr ?_
  have h := congrArg (SSet.chainComplexMap · S) (toSmallSingularSubcomplex_ι F (Subset.refl (F i)))
  refine (congrArg (· ≫ _) (h.symm.trans (CategoryTheory.Functor.map_comp _ _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) ((smallPair F).chainComplex_condition S)).trans comp_zero

/-- The diagonal `C(X, U) → C(X) ⊗ C(X, U)` is induced by the diagonal of `X`. -/
theorem singularChainComplexπ_comp_rightDiagonal (U : Set X) (u : T ⟶ R ⊗ S) :
    (TopPair.ofSubset U).singularChainComplexπ T ≫
        (TopPair.ofSubset U).rightAlexanderWhitneyDiagonal u =
      X.alexanderWhitneyDiagonal u ≫ HomologicalComplex.tensorHom (𝟙 _)
        ((TopPair.ofSubset U).singularChainComplexπ S) :=
  (TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal (TopPair.ofSubset U) u).trans
    (congrArg (X.alexanderWhitneyDiagonal u ≫ ·) (id_tensorHom ((toSSet.obj X).chainComplex R)
      ((TopPair.ofSubset U).singularChainComplexπ S)).symm)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The quotient map to the relative chains of a family is an epimorphism. -/
theorem epi_chainComplexπ (F : ι → Set X) :
    Epi (X := (toSSet.obj X).chainComplex T) ((smallPair F).chainComplexπ T) :=
  inferInstanceAs (Epi ((smallPair F).chainComplexπ T))

/-- The diagonal `C(X, Z) → C(X) ⊗ C(X, Z)` corresponds to a diagonal on the relative chains of a
family of subsets of `Z`. -/
theorem smallPairTo_comp_rightDiagonal (F : ι → Set X) {Z : Set X} (hZ : ∀ i, F i ⊆ Z)
    (u : T ⟶ R ⊗ S) :
    SSetPair.chainComplexMap (smallPairTo F hZ) T ≫
        (TopPair.ofSubset Z).rightAlexanderWhitneyDiagonal u =
      familyDiagonal F (vanishOn_id_chainComplexπ F) u ≫
        (𝟙 _ ⊗ₘ SSetPair.chainComplexMap (smallPairTo F hZ) S) := by
  refine (cancel_epi ((smallPair F).chainComplexπ T)).1 ?_
  refine (chainComplexπ_comp_smallPairTo_assoc F hZ T _).trans ?_
  refine (TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal (TopPair.ofSubset Z)
    u).trans ?_
  refine Eq.trans ?_ (familyDiagonal_comp_assoc F (vanishOn_id_chainComplexπ F) u
    (𝟙 _ ⊗ₘ SSetPair.chainComplexMap (smallPairTo F hZ) S)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (X.alexanderWhitneyDiagonal u ≫ ·) ?_
  exact ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _)
    (chainComplexπ_comp_smallPairTo F hZ S))).symm

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The relative chains of a family vanish on the chains of a subset of a member. -/
theorem chainComplexMap_comp_chainComplexπ_eq_zero (F : ι → Set X) {A : Set X} {i : ι}
    (hA : A ⊆ F i) :
    SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) R ≫
      (smallPair F).chainComplexπ R = 0 := by
  have h := congrArg (SSet.chainComplexMap · R) (toSmallSingularSubcomplex_ι F hA)
  refine (congrArg (· ≫ _) (h.symm.trans (CategoryTheory.Functor.map_comp _ _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) ((smallPair F).chainComplex_condition R)).trans comp_zero

section Braiding

variable [BraidedCategory C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

omit [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)] in
/-- The condition `TopComb.VanishOn` is symmetric in the two chain maps. -/
theorem VanishOn.symm {F : ι → Set X} {K₁ K₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    (h : VanishOn F g₁ g₂) : VanishOn F g₂ g₁ := fun i ↦ (h i).symm

/-- The homotopy between the diagonal of `X` and its composite with the interchange of the factors,
followed by `g₂ ⊗ g₁`, vanishes on the simplices contained in a member of the family. -/
theorem comp_koszulHomotopy_comp_eq_zero {F : ι → Set X} {K₁ K₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    (h : VanishOn F g₁ g₂) (u : T ⟶ R ⊗ S) (a b : ℕ) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι T).f a ≫
      (X.alexanderWhitneyDiagonalKoszulBraidingHomotopy u).hom a b ≫ (g₂ ⊗ₘ g₁).f b = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X F σ.1).1 σ.2
  obtain ⟨τ, hτ⟩ := (mem_range_toSSet_subtypeVal_iff (F i) _ σ.1).2 hi
  have h0 : (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (F i)))) S ⊗ₘ
      SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (F i)))) R) ≫
        (g₂ ⊗ₘ g₁) = 0 := by
    rw [tensorHom_comp_tensorHom]
    rcases h i with h | h
    · rw [h]
      exact HomologicalComplex.mapBifunctorMap_zero_right _ _ _ _ _
    · rw [h]
      exact HomologicalComplex.mapBifunctorMap_zero_left _ _ _ _ _
  have h1 : (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal (F i)))) T).f a ≫
      (X.alexanderWhitneyDiagonalKoszulBraidingHomotopy u).hom a b ≫ (g₂ ⊗ₘ g₁).f b = 0 :=
    (alexanderWhitneyDiagonalKoszulBraidingHomotopy_hom_naturality_assoc _ u a b _).trans <|
      (congrArg (_ ≫ ·) <| (HomologicalComplex.comp_f _ _ b).symm.trans <|
        (congrArg (fun φ ↦ φ.f b) h0).trans (HomologicalComplex.zero_f _ _ b)).trans comp_zero
  have h2 := congrArg ((toSSet.obj (of (F i))).ιChainComplex (R := T) τ ≫ ·) h1
  simp only [comp_zero] at h2
  rw [SSet.ι_chainComplexMap_f_assoc, hτ] at h2
  rw [comp_zero, SSet.ι_chainComplexMap_f_assoc]
  exact h2

/-- The diagonals of a family for `(g₁, g₂)` and for `(g₂, g₁)` agree up to the interchange of the
factors with the usual sign, up to chain homotopy. -/
def familyDiagonalHomotopy {F : ι → Set X} {K₁ K₂ : ChainComplex C ℕ}
    {g₁ : (toSSet.obj X).chainComplex R ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex S ⟶ K₂}
    (h : VanishOn F g₁ g₂) (u : T ⟶ R ⊗ S) :
    _root_.Homotopy (familyDiagonal F h u ≫ TauCeti.NatChainComplex.koszulBraidingHom K₁ K₂)
      (familyDiagonal F h.symm (u ≫ (β_ R S).hom)) :=
  _root_.Homotopy.descCokernel (X.alexanderWhitneyDiagonalKoszulBraidingHomotopy u)
    (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι T) ((smallPair F).chainComplexπ T)
    (g₂ ⊗ₘ g₁) (fun n ↦ (smallPair F).chainComplex_condition_f T n)
    (fun n ↦ (smallPair F).isColimitCokernelCoforkChainComplexX T n)
    (comp_koszulHomotopy_comp_eq_zero h u)
    ((familyDiagonal_comp_assoc F h u _).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (X.alexanderWhitneyDiagonal u ≫ ·)
      (TauCeti.NatChainComplex.koszulBraidingHom_naturality _ _ g₁ g₂)).trans
        (Category.assoc _ _ _).symm)
    (familyDiagonal_comp F h.symm _)

end Braiding

end Diagonals

section Assoc

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {T R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ P : C}

/-- The associativity of `TopComb.cup_assoc_of_comp_diagonal` for cochains. -/
theorem cupCochain_assoc_of_comp_diagonal (X : TopCat.{w}) (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C]
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ P} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ P}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {E E₁₂ E₂₃ K₁ K₂ K₃ : ChainComplex C ℕ}
    {e : (toSSet.obj X).chainComplex T ⟶ E} [Epi e]
    {e₁₂ : (toSSet.obj X).chainComplex T₁₂ ⟶ E₁₂} {e₂₃ : (toSSet.obj X).chainComplex T₂₃ ⟶ E₂₃}
    {g₁ : (toSSet.obj X).chainComplex R₁ ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex R₂ ⟶ K₂}
    {g₃ : (toSSet.obj X).chainComplex R₃ ⟶ K₃}
    {D₁₂ : E₁₂ ⟶ HomologicalComplex.tensorObj K₁ K₂}
    {D : E ⟶ HomologicalComplex.tensorObj E₁₂ K₃}
    {D₂₃ : E₂₃ ⟶ HomologicalComplex.tensorObj K₂ K₃}
    {D' : E ⟶ HomologicalComplex.tensorObj K₁ E₂₃}
    (h₁₂ : e₁₂ ≫ D₁₂ = X.alexanderWhitneyDiagonal u₁₂ ≫ HomologicalComplex.tensorHom g₁ g₂)
    (h₁ : e ≫ D = X.alexanderWhitneyDiagonal u ≫ HomologicalComplex.tensorHom e₁₂ g₃)
    (h₂₃ : e₂₃ ≫ D₂₃ = X.alexanderWhitneyDiagonal u₂₃ ≫ HomologicalComplex.tensorHom g₂ g₃)
    (h₂ : e ≫ D' = X.alexanderWhitneyDiagonal u' ≫ HomologicalComplex.tensorHom g₁ e₂₃)
    {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (a : K₁.X p ⟶ M₁) (b : K₂.X q ⟶ M₂) (c : K₃.X r ⟶ M₃) :
    TauCeti.ChainComplex.cupCochain k D μ m r n hmr
        (TauCeti.ChainComplex.cupCochain k D₁₂ μ₁₂ p q m hpq a b) c =
      TauCeti.ChainComplex.cupCochain k D' μ' p m' n hpm a
        (TauCeti.ChainComplex.cupCochain k D₂₃ μ₂₃ q r m' hqr b c) := by
  have : Epi (e.f n) := inferInstance
  rw [← cancel_epi (e.f n), ← TauCeti.ChainComplex.cupCochain_naturality D μ _ e _ _ h₁,
    ← TauCeti.ChainComplex.cupCochain_naturality D' μ' _ e _ _ h₂,
    ← TauCeti.ChainComplex.cupCochain_naturality D₁₂ μ₁₂ _ e₁₂ _ _ h₁₂,
    ← TauCeti.ChainComplex.cupCochain_naturality D₂₃ μ₂₃ _ e₂₃ _ _ h₂₃]
  exact cupCochain_alexanderWhitneyDiagonal_assoc X hu hμ hpq hmr hqr hpm _ _ _

/-- **Associativity of cup products along induced diagonals.** Let `E`, `E₁₂`, `E₂₃`, `K₁`, `K₂`,
`K₃` be quotients of the singular chains of `X` with diagonals that are induced by the
Alexander–Whitney diagonal of `X`. Then `(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)` for the four products
along these diagonals. -/
theorem cup_assoc_of_comp_diagonal (X : TopCat.{w}) (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C]
    {u₁₂ : T₁₂ ⟶ R₁ ⊗ R₂} {u : T ⟶ T₁₂ ⊗ R₃} {u₂₃ : T₂₃ ⟶ R₂ ⊗ R₃} {u' : T ⟶ R₁ ⊗ T₂₃}
    (hu : u ≫ u₁₂ ▷ R₃ ≫ (α_ R₁ R₂ R₃).hom = u' ≫ R₁ ◁ u₂₃)
    {μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂} {μ : M₁₂ ⊗ M₃ ⟶ P} {μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃} {μ' : M₁ ⊗ M₂₃ ⟶ P}
    (hμ : μ₁₂ ▷ M₃ ≫ μ = (α_ M₁ M₂ M₃).hom ≫ M₁ ◁ μ₂₃ ≫ μ')
    {E E₁₂ E₂₃ K₁ K₂ K₃ : ChainComplex C ℕ}
    {e : (toSSet.obj X).chainComplex T ⟶ E} [Epi e]
    {e₁₂ : (toSSet.obj X).chainComplex T₁₂ ⟶ E₁₂} {e₂₃ : (toSSet.obj X).chainComplex T₂₃ ⟶ E₂₃}
    {g₁ : (toSSet.obj X).chainComplex R₁ ⟶ K₁} {g₂ : (toSSet.obj X).chainComplex R₂ ⟶ K₂}
    {g₃ : (toSSet.obj X).chainComplex R₃ ⟶ K₃}
    {D₁₂ : E₁₂ ⟶ HomologicalComplex.tensorObj K₁ K₂}
    {D : E ⟶ HomologicalComplex.tensorObj E₁₂ K₃}
    {D₂₃ : E₂₃ ⟶ HomologicalComplex.tensorObj K₂ K₃}
    {D' : E ⟶ HomologicalComplex.tensorObj K₁ E₂₃}
    (h₁₂ : e₁₂ ≫ D₁₂ = X.alexanderWhitneyDiagonal u₁₂ ≫ HomologicalComplex.tensorHom g₁ g₂)
    (h₁ : e ≫ D = X.alexanderWhitneyDiagonal u ≫ HomologicalComplex.tensorHom e₁₂ g₃)
    (h₂₃ : e₂₃ ≫ D₂₃ = X.alexanderWhitneyDiagonal u₂₃ ≫ HomologicalComplex.tensorHom g₂ g₃)
    (h₂ : e ≫ D' = X.alexanderWhitneyDiagonal u' ≫ HomologicalComplex.tensorHom g₁ e₂₃)
    {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (a : (K₁.linearYonedaObj k M₁).homology p) (b : (K₂.linearYonedaObj k M₂).homology q)
    (c : (K₃.linearYonedaObj k M₃).homology r) :
    TauCeti.ChainComplex.cup k D μ m r n hmr
        (TauCeti.ChainComplex.cup k D₁₂ μ₁₂ p q m hpq a b) c =
      TauCeti.ChainComplex.cup k D' μ' p m' n hpm a
        (TauCeti.ChainComplex.cup k D₂₃ μ₂₃ q r m' hqr b c) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ r c
  simp only [TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  simp only [TauCeti.ChainComplex.iCycles_cupCycles]
  exact cupCochain_assoc_of_comp_diagonal X k hu hμ h₁₂ h₁ h₂₃ h₂ hpq hmr hqr hpm _ _ _

end Assoc

end TopComb
