module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TopComb.Index.EquivHopf.TriadCap

/-!
# Relative chains of a family of subspaces

Let `F` be a family of subsets of a space `X`, all contained in a subset `S`. The singular chains
of `X` modulo the sum of the chains of the members of `F` map to the chains of `(X, S)`. The family
is called **excisive** for `S` if this map is an isomorphism in homology. For two sets `U`, `V` and
`S = U ∪ V` these are the excisive triads; the condition for three sets is used for the
associativity of relative cup products.

* `TopComb.smallPair`, `TopComb.smallPairMap`, `TopComb.smallPairTo`: the chains and their maps;
* `TopComb.IsExcisiveFamily`: excisive families;
* `TopComb.isExcisiveFamily_of_isOpen`: families of open subsets of their union are excisive;
* `TopComb.isExcisiveFamily_pair_iff`: the comparison with excisive triads;
* `TopComb.isIso_homologyMap_of_isExcisiveFamily`: the isomorphism in cohomology with arbitrary
  coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopCat Set

universe w v u

namespace TopComb

section Pairs

variable {X Y Z : TopCat.{w}} {ι κ ν : Type}

/-- The pair of the singular simplices of `X` and of those contained in a member of the family. -/
abbrev smallPair (F : ι → Set X) : SSetPair.{w} := (X.smallSingularSubcomplex F).pair

/-- A map into a pair of simplicial sets is determined by its component on the ambient simplicial
sets. -/
theorem SSetPair.hom_ext_right {P Q : SSetPair.{w}} {f g : P ⟶ Q} (h : f.right = g.right) :
    f = g := by
  refine MorphismProperty.Arrow.Hom.ext ?_ h
  rw [← cancel_mono Q.hom]
  exact f.w.trans ((congrArg (P.hom ≫ ·) h).trans g.w.symm)

/-- The map of pairs of a map of spaces which carries each member of a family into a member of
another family. -/
def smallPairMap (F : ι → Set X) (F' : κ → Set Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (F i) (F' (r i))) : smallPair F ⟶ smallPair F' :=
  SSetPair.homMk (X.smallSingularSubcomplexMap F F' f r hf) (toSSet.map f)
    (smallSingularSubcomplexMap_ι _ _ _ _ _)

/-- The ambient component of `TopComb.smallPairMap`. -/
@[simp] theorem smallPairMap_right (F : ι → Set X) (F' : κ → Set Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (F i) (F' (r i))) : (smallPairMap F F' f r hf).right = toSSet.map f := rfl

/-- The singular simplices of a subspace are singular simplices of the space. -/
theorem mono_subtypeVal (S : Set X) :
    Mono (toSSet.map (ofHom (ContinuousMap.subtypeVal S))) := by
  have : Mono (ofHom (ContinuousMap.subtypeVal S)) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  exact Functor.map_mono _ _

/-- If the members of a family lie in `S`, then the simplices contained in a member are simplices of
`S`. -/
theorem smallSingularSubcomplex_le_range (F : ι → Set X) {S : Set X} (hS : ∀ i, F i ⊆ S) :
    X.smallSingularSubcomplex F ≤
      SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal S))) := by
  intro n σ hσ
  obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X F σ).1 hσ
  exact (mem_range_toSSet_subtypeVal_iff S n σ).2 (hi.trans (hS i))

/-- The singular simplices contained in a member of a family are simplices of a set which contains
the members. -/
def smallSubcomplexTo (F : ι → Set X) {S : Set X} (hS : ∀ i, F i ⊆ S) :
    (X.smallSingularSubcomplex F : SSet) ⟶ toSSet.obj (TopCat.of S) :=
  have := mono_subtypeVal S
  SSet.Subcomplex.homOfLE (smallSingularSubcomplex_le_range F hS) ≫
    inv (SSet.Subcomplex.toRange (toSSet.map (ofHom (ContinuousMap.subtypeVal S))))

/-- The map `TopComb.smallSubcomplexTo`, followed by the inclusion of `S`, is the inclusion of the
simplices contained in a member of the family. -/
theorem smallSubcomplexTo_comp (F : ι → Set X) {S : Set X} (hS : ∀ i, F i ⊆ S) :
    smallSubcomplexTo F hS ≫ toSSet.map (ofHom (ContinuousMap.subtypeVal S)) =
      (X.smallSingularSubcomplex F).ι := by
  have := mono_subtypeVal S
  have h : inv (SSet.Subcomplex.toRange (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))) ≫
      toSSet.map (ofHom (ContinuousMap.subtypeVal S)) =
      (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))).ι := by
    rw [IsIso.inv_comp_eq, SSet.Subcomplex.toRange_ι]
  rw [smallSubcomplexTo, Category.assoc, h, SSet.Subcomplex.homOfLE_ι]

/-- The map from the pair of a family to the pair of a set which contains its members. -/
def smallPairTo (F : ι → Set X) {S : Set X} (hS : ∀ i, F i ⊆ S) :
    smallPair F ⟶ TopPair.toSSetPair.obj (TopPair.ofSubset S) :=
  SSetPair.homMk (smallSubcomplexTo F hS) (𝟙 _)
    ((smallSubcomplexTo_comp F hS).trans (Category.comp_id _).symm)

/-- The ambient component of `TopComb.smallPairTo` is the identity. -/
@[simp] theorem smallPairTo_right (F : ι → Set X) {S : Set X} (hS : ∀ i, F i ⊆ S) :
    (smallPairTo F hS).right = 𝟙 (toSSet.obj X) := rfl

/-- Naturality of `TopComb.smallPairTo` for maps of spaces. -/
theorem smallPairMap_comp_smallPairTo (F : ι → Set X) (F' : κ → Set Y) (f : X ⟶ Y) (r : ι → κ)
    (hf : ∀ i, MapsTo f (F i) (F' (r i))) {S : Set X} (hS : ∀ i, F i ⊆ S) {S' : Set Y}
    (hS' : ∀ i, F' i ⊆ S') (h : MapsTo f S S') :
    smallPairMap F F' f r hf ≫ smallPairTo F' hS' =
      smallPairTo F hS ≫ TopPair.toSSetPair.map (TopPair.ofSubsetMap f h) :=
  SSetPair.hom_ext_right <| (Category.comp_id (toSSet.map f)).trans
    ((congrArg toSSet.map (TopPair.ofSubsetMap_fst f h)).symm.trans (Category.id_comp _).symm)

/-- The chains relative to a subset of a member of the family map to the relative chains of the
family. -/
def pairToSmall (F : ι → Set X) {A : Set X} {i : ι} (hA : A ⊆ F i) :
    TopPair.toSSetPair.obj (TopPair.ofSubset A) ⟶ smallPair F :=
  SSetPair.homMk (toSmallSingularSubcomplex F hA) (𝟙 _)
    ((toSmallSingularSubcomplex_ι F hA).trans (Category.comp_id _).symm)

/-- The ambient component of `TopComb.pairToSmall` is the identity. -/
@[simp] theorem pairToSmall_right (F : ι → Set X) {A : Set X} {i : ι} (hA : A ⊆ F i) :
    (pairToSmall F hA).right = 𝟙 (toSSet.obj X) := rfl

/-- The composite of `TopComb.pairToSmall` and `TopComb.smallPairTo` is the map of pairs
`(X, A) → (X, S)`. -/
theorem pairToSmall_comp_smallPairTo (F : ι → Set X) {A : Set X} {i : ι} (hA : A ⊆ F i) {S : Set X}
    (hS : ∀ i, F i ⊆ S) (h : MapsTo (𝟙 X) A S) :
    pairToSmall F hA ≫ smallPairTo F hS = TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X) h) :=
  SSetPair.hom_ext_right <| (Category.comp_id (𝟙 (toSSet.obj X))).trans
    ((toSSet.map_id X).symm.trans (congrArg toSSet.map (TopPair.ofSubsetMap_fst (𝟙 X) h)).symm)

/-- Compatibility of `TopComb.smallPairTo` with refinements of families. -/
theorem smallPairMap_id_comp_smallPairTo (F : ι → Set X) (F' : κ → Set X) (r : ι → κ)
    (hf : ∀ i, MapsTo (𝟙 X) (F i) (F' (r i))) {S : Set X} (hS : ∀ i, F i ⊆ S)
    (hS' : ∀ i, F' i ⊆ S) :
    smallPairMap F F' (𝟙 X) r hf ≫ smallPairTo F' hS' = smallPairTo F hS :=
  SSetPair.hom_ext_right <| (Category.comp_id (toSSet.map (𝟙 X))).trans (toSSet.map_id X)

/-- If each of two families refines the other, then the map of their pairs is an isomorphism. -/
theorem isIso_smallPairMap_id (F : ι → Set X) (F' : κ → Set X) (r : ι → κ)
    (hf : ∀ i, MapsTo (𝟙 X) (F i) (F' (r i))) (s : κ → ι)
    (hs : ∀ j, MapsTo (𝟙 X) (F' j) (F (s j))) : IsIso (smallPairMap F F' (𝟙 X) r hf) :=
  ⟨smallPairMap F' F (𝟙 X) s hs, SSetPair.hom_ext_right <|
      (congrArg₂ (· ≫ ·) (toSSet.map_id X) (toSSet.map_id X)).trans (Category.comp_id _),
    SSetPair.hom_ext_right <|
      (congrArg₂ (· ≫ ·) (toSSet.map_id X) (toSSet.map_id X)).trans (Category.comp_id _)⟩

/-- For two sets and their union the map `TopComb.smallPairTo` is the map that occurs in the
definition of an excisive triad. -/
theorem smallPairTo_pair (U V : Set X) (h : ∀ i, ![U, V] i ⊆ U ∪ V) :
    smallPairTo ![U, V] h = smallSingularSubcomplexPairToUnion U V :=
  SSetPair.hom_ext_right ((smallPairTo_right _ h).trans
    (smallSingularSubcomplexPairToUnion_right U V).symm)

end Pairs

section Excisive

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  {X Y : TopCat.{w}} {ι κ : Type}

/-- A family `F` of subsets of `S ⊆ X` is **excisive** for `S`, with coefficients in `T`, if the
chains of `X` modulo the sum of the chains of the members of `F` have the homology of `(X, S)`. -/
def IsExcisiveFamily (T : C) (F : ι → Set X) (S : Set X) : Prop :=
  ∃ hS : ∀ i, F i ⊆ S, ∀ n : ℕ, IsIso (SSetPair.homologyMap (smallPairTo F hS) T n)

/-- For two sets and their union this is the condition for an excisive triad. -/
theorem isExcisiveFamily_pair_iff (T : C) (U V : Set X) :
    IsExcisiveFamily T ![U, V] (U ∪ V) ↔ EquivHopf.IsExcisiveTriad T U V := by
  have h : ∀ i, ![U, V] i ⊆ U ∪ V := Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩
  refine ⟨fun ⟨_, h'⟩ n ↦ ?_, fun h' ↦ ⟨h, fun n ↦ ?_⟩⟩
  · rw [← smallPairTo_pair U V h]
    exact h' n
  · rw [smallPairTo_pair U V h]
    exact h' n

/-- Excisiveness depends only on the collection of the members of the family. -/
theorem IsExcisiveFamily.reindex {T : C} {F : ι → Set X} {S : Set X}
    (h : IsExcisiveFamily T F S) (F' : κ → Set X) (r : ι → κ) (hr : ∀ i, F i ⊆ F' (r i))
    (s : κ → ι) (hs : ∀ j, F' j ⊆ F (s j)) : IsExcisiveFamily T F' S := by
  have hS : ∀ j, F' j ⊆ S := fun j ↦ (hs j).trans (h.1 _)
  refine ⟨hS, fun n ↦ ?_⟩
  have := isIso_smallPairMap_id F F' r hr s hs
  have h1 := h.2 n
  rw [← smallPairMap_id_comp_smallPairTo F F' r hr h.1 hS, SSetPair.homologyMap_comp] at h1
  have : IsIso (SSetPair.homologyMap (smallPairMap F F' (𝟙 X) r hr) T n) := by
    unfold SSetPair.homologyMap
    infer_instance
  exact IsIso.of_isIso_comp_left (SSetPair.homologyMap (smallPairMap F F' (𝟙 X) r hr) T n) _

/-- The condition for an excisive triad is symmetric. -/
theorem IsExcisiveFamily.pair_symm {T : C} {U V S : Set X} (h : IsExcisiveFamily T ![U, V] S) :
    IsExcisiveFamily T ![V, U] S :=
  h.reindex _ ![1, 0] (Fin.forall_fin_two.2 ⟨Subset.rfl, Subset.rfl⟩) ![1, 0]
    (Fin.forall_fin_two.2 ⟨Subset.rfl, Subset.rfl⟩)

/-- A family of sets which are open in their union is excisive. -/
theorem isExcisiveFamily_of_isOpen (T : C) (F : ι → Set X) {S : Set X} (hS : S = ⋃ i, F i)
    (hF : ∀ i, IsOpen ((↑) ⁻¹' F i : Set S)) : IsExcisiveFamily T F S := by
  have hS' : ∀ i, F i ⊆ S := fun i ↦ hS ▸ subset_iUnion F i
  refine ⟨hS', fun n ↦ ?_⟩
  have hl : QuasiIso (SSet.chainComplexMap (smallSubcomplexTo F hS') T) := by
    let j := toSSet.map (ofHom (ContinuousMap.subtypeVal S))
    have hj : Mono j := mono_subtypeVal S
    let F₀ : ι → Set (TopCat.of S) := fun i ↦ ofHom (ContinuousMap.subtypeVal S) ⁻¹' F i
    let e₀ := (TopCat.of S).smallSingularSubcomplexMap F₀ F (ofHom (ContinuousMap.subtypeVal S)) id
      fun _ _ h ↦ h
    have h₀ : e₀ ≫ (X.smallSingularSubcomplex F).ι =
        ((TopCat.of S).smallSingularSubcomplex F₀).ι ≫ j := smallSingularSubcomplexMap_ι _ _ _ _ _
    have he : e₀ ≫ smallSubcomplexTo F hS' = ((TopCat.of S).smallSingularSubcomplex F₀).ι := by
      rw [← cancel_mono j, Category.assoc, smallSubcomplexTo_comp, h₀]
    have hiso : IsIso e₀ := by
      have (n : SimplexCategoryᵒᵖ) : IsIso (e₀.app n) := by
        have hinj : Function.Injective (j.app n) := (mono_iff_injective (j.app n)).1 inferInstance
        have hval (x : ((TopCat.of S).smallSingularSubcomplex F₀ : SSet).obj n) :
            ((e₀.app n) x).1 = j.app n x.1 := by
          have h := congrArg (fun φ : ((TopCat.of S).smallSingularSubcomplex F₀ : SSet) ⟶
            toSSet.obj X ↦ φ.app n) h₀
          rw [NatTrans.comp_app, NatTrans.comp_app] at h
          exact ConcreteCategory.congr_hom h x
        refine (isIso_iff_bijective _).2 ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
        · exact hinj ((hval x).symm.trans ((congrArg Subtype.val hxy).trans (hval y)))
        · obtain ⟨x, hx⟩ := smallSingularSubcomplex_le_range F hS' n y.2
          have hm : x ∈ ((X.smallSingularSubcomplex F).preimage j).obj n :=
            show j.app n x ∈ (X.smallSingularSubcomplex F).obj n from hx ▸ y.2
          rw [X.preimage_smallSingularSubcomplex F (ofHom (ContinuousMap.subtypeVal S))] at hm
          exact ⟨⟨x, hm⟩, Subtype.ext ((hval _).trans hx)⟩
      exact NatIso.isIso_of_isIso_app _
    have hq : QuasiIso (SSet.chainComplexMap ((TopCat.of S).smallSingularSubcomplex F₀).ι T) :=
      ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2
        (TauCeti.isIso_homologyMap_smallSingularChainι T F₀ hF (by
          refine eq_univ_of_forall fun x ↦ ?_
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.subset x.2)
          exact mem_iUnion.2 ⟨i, hi⟩) n)⟩
    have hc : SSet.chainComplexMap (e₀ ≫ smallSubcomplexTo F hS') T =
      SSet.chainComplexMap e₀ T ≫ SSet.chainComplexMap (smallSubcomplexTo F hS') T :=
      Functor.map_comp _ _ _
    rw [← he, hc] at hq
    have : IsIso (SSet.chainComplexMap e₀ T) := Functor.map_isIso _ _
    exact quasiIso_of_comp_left (SSet.chainComplexMap e₀ T) _
  have hl' : QuasiIso (SSet.chainComplexMap (smallPairTo F hS').left T) := hl
  have hi : IsIso (SSet.chainComplexMap (smallPairTo F hS').right T) := by
    have : IsIso (smallPairTo F hS').right := inferInstanceAs (IsIso (𝟙 (toSSet.obj X)))
    exact Functor.map_isIso _ _
  have hr : QuasiIso (SSet.chainComplexMap (smallPairTo F hS').right T) := quasiIso_of_isIso _
  exact SSetPair.isIso_homologyMap_of_quasiIso _ T n

/-- The chain map of an excisive family is a quasi-isomorphism. -/
theorem quasiIso_of_isExcisiveFamily {T : C} {F : ι → Set X} {S : Set X}
    (h : IsExcisiveFamily T F S) :
    QuasiIso (SSetPair.chainComplexMap (smallPairTo F h.1) T) :=
  ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 (h.2 n)⟩

/-- The chains of an excisive family compute the cohomology of `(X, S)` with arbitrary
coefficients, if the chain coefficients are projective. -/
theorem isIso_homologyMap_of_isExcisiveFamily {T : C} [Projective T] {F : ι → Set X} {S : Set X}
    (h : IsExcisiveFamily T F S) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
      (SSetPair.chainComplexMap (smallPairTo F h.1) T).op) n) := by
  have := quasiIso_of_isExcisiveFamily h
  have : ∀ n, Projective (((smallPair F).chainComplex T).X n) := fun n ↦ inferInstance
  have : ∀ n, Projective (((TopPair.toSSetPair.obj (TopPair.ofSubset S)).chainComplex T).X n) :=
    fun n ↦ inferInstance
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (SSetPair.chainComplexMap (smallPairTo F h.1) T) k M
  infer_instance

end Excisive

end TopComb
