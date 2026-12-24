module

public import TopComb.BorelGeneralGroups.ExcisiveProducts
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting

/-!
# The connecting homomorphism and relative cup products

Let `U`, `V ⊆ Z` be subsets of a space `X` such that the sum of the chains of `U` and `V` has the
homology of `(X, Z)`, let `a ∈ Hᵖ(U)` and `b ∈ H^q(X, V)`. If a class `c ∈ Hⁿ(Z, V)`, `p + q = n`,
restricts to `a ⌣ b|(U, U ∩ V)` in `Hⁿ(U, U ∩ V)`, then

`δ (c|Z) = δ a ⌣ b ∈ Hⁿ⁺¹(X, Z)`

(`TopComb.delta_eq_excisiveCup`). If the inclusion `(U, U ∩ V) → (Z, V)` is an excision, there is
exactly one such class `c`, and the statement is the compatibility of the relative cup products with
the boundary operator.

The proof works with the pair of the simplices of `U` and of `V` modulo those of `V`
(`TopComb.smallModSecond`), whose relative chains are the chains of `(U, U ∩ V)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopCat Set Opposite

universe w v u

namespace TopComb

section Pairs

/-- A map from the ambient simplicial set of a pair `P` to that of a pair `Q` which carries the
simplices of the subobject of `P` to simplices of the subobject of `Q`, as a map of pairs. -/
def pairLift {P Q : SSetPair.{w}} (f : P.right ⟶ Q.right)
    (h : ∀ n (σ : P.left.obj n), f.app n (P.hom.app n σ) ∈ range (Q.hom.app n)) : P ⟶ Q :=
  have h' : SSet.Subcomplex.range (P.hom ≫ f) ≤ SSet.Subcomplex.range Q.hom := by
    rintro n _ ⟨σ, rfl⟩
    exact h n σ
  SSetPair.homMk (SSet.Subcomplex.toRange (P.hom ≫ f) ≫ SSet.Subcomplex.homOfLE h' ≫
    inv (SSet.Subcomplex.toRange Q.hom)) f (by
      have h₁ : inv (SSet.Subcomplex.toRange Q.hom) ≫ Q.hom =
          (SSet.Subcomplex.range Q.hom).ι := by
        rw [IsIso.inv_comp_eq, SSet.Subcomplex.toRange_ι]
      rw [Category.assoc, Category.assoc, h₁, SSet.Subcomplex.homOfLE_ι,
        SSet.Subcomplex.toRange_ι])

/-- The ambient component of `TopComb.pairLift`. -/
@[simp] theorem pairLift_right {P Q : SSetPair.{w}} (f : P.right ⟶ Q.right)
    (h : ∀ n (σ : P.left.obj n), f.app n (P.hom.app n σ) ∈ range (Q.hom.app n)) :
    (pairLift f h).right = f := rfl

variable {X : TopCat.{w}} (U V : Set X)

/-- The pair of the singular simplices of `X` contained in `U` or in `V` and of those contained in
`V`. -/
def smallModSecond : SSetPair.{w} :=
  ((SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal V)))).preimage
    (X.smallSingularSubcomplex ![U, V]).ι).pair

/-- The pair `(U, U ∩ V)`. -/
abbrev firstPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of U) ((↑) ⁻¹' V : Set U)

/-- The inclusion `(U, U ∩ V) → (X, V)`. -/
abbrev firstPairIncl : firstPair U V ⟶ TopPair.ofSubset V :=
  TopPair.ofSubsetMap (X := TopCat.of U) (ofHom (ContinuousMap.subtypeVal U)) fun _ hx ↦ hx

variable {U V}

/-- The inclusion `(U, U ∩ V) → (Z, V)` for `U ⊆ Z`. -/
abbrev firstPairInclusion {Z : Set X} (hU : U ⊆ Z) : firstPair U V ⟶ firstPair Z V :=
  TopPair.ofSubsetMap (X := TopCat.of U) (Y := TopCat.of Z)
    (ofHom ⟨Set.inclusion hU, continuous_inclusion hU⟩) fun _ hx ↦ hx

/-- A singular simplex of `U` lies in `U ∩ V` if and only if it lies in `V` as a simplex of `X`. -/
theorem mem_range_firstPair_iff {n : SimplexCategoryᵒᵖ} (σ : (toSSet.obj (TopCat.of U)).obj n) :
    σ ∈ range ((TopPair.toSSetPair.obj (firstPair U V)).hom.app n) ↔
      (toSSet.map (ofHom (ContinuousMap.subtypeVal U))).app n σ ∈
        (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal V)))).obj n := by
  refine (mem_range_toSSet_subtypeVal_iff (X := TopCat.of U) ((↑) ⁻¹' V : Set U) n σ).trans ?_
  rw [mem_range_toSSet_subtypeVal_iff, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    ContinuousMap.coe_comp, range_comp]
  exact image_subset_iff.symm

/-- The singular simplices of `(U, U ∩ V)` as simplices of the pair `TopComb.smallModSecond`. -/
def firstToSmall : TopPair.toSSetPair.obj (firstPair U V) ⟶ smallModSecond U V :=
  pairLift (Q := smallModSecond U V)
    (toSmallSingularSubcomplex ![U, V] (i := 0) (Subset.refl U)) fun n σ ↦
      ⟨⟨_, by
        refine (congrArg (· ∈ (SSet.Subcomplex.range (toSSet.map (ofHom
          (ContinuousMap.subtypeVal V)))).obj n) (toSmallSingularSubcomplex_app_coe ![U, V]
            (i := 0) (Subset.refl U) _)).mpr ?_
        exact (mem_range_firstPair_iff _).1 ⟨σ, rfl⟩⟩, rfl⟩

variable (U V) in
/-- The map from the pair `TopComb.smallModSecond` to `(X, V)`. -/
def smallModIncl : smallModSecond U V ⟶ TopPair.toSSetPair.obj (TopPair.ofSubset V) :=
  pairLift (P := smallModSecond U V) (X.smallSingularSubcomplex ![U, V]).ι fun _ σ ↦ σ.2

/-- The map from the pair `TopComb.smallModSecond` to `(Z, V)`, for `U`, `V ⊆ Z`. -/
def smallModTo {Z : Set X} (hZ : ∀ i, ![U, V] i ⊆ Z) :
    smallModSecond U V ⟶ TopPair.toSSetPair.obj (firstPair Z V) :=
  pairLift (P := smallModSecond U V) (smallSubcomplexTo ![U, V] hZ) fun n σ ↦
    (mem_range_firstPair_iff _).2 (by
      have h := congrArg (fun f ↦ f.app n σ.1) (smallSubcomplexTo_comp ![U, V] hZ)
      exact (congrArg (· ∈ (SSet.Subcomplex.range
        (toSSet.map (ofHom (ContinuousMap.subtypeVal V)))).obj n) h).mpr σ.2)

/-- The ambient component of the map of pairs of a map of spaces. -/
theorem toSSetPair_map_ofSubsetMap_right {X Y : TopCat.{w}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (h : MapsTo f A B) : (TopPair.toSSetPair.map (TopPair.ofSubsetMap f h)).right =
      toSSet.map f := congrArg toSSet.map (TopPair.ofSubsetMap_fst f h)

/-- The inclusion `(U, U ∩ V) → (X, V)` factors through `TopComb.smallModSecond`. -/
theorem firstToSmall_comp_smallModIncl :
    firstToSmall ≫ smallModIncl U V = TopPair.toSSetPair.map (firstPairIncl U V) := by
  refine SSetPair.hom_ext_right ?_
  refine Eq.trans ?_ (toSSetPair_map_ofSubsetMap_right _ _).symm
  exact toSmallSingularSubcomplex_ι ![U, V] (i := 0) (Subset.refl U)

/-- The inclusion `(U, U ∩ V) → (Z, V)` factors through `TopComb.smallModSecond`. -/
theorem firstToSmall_comp_smallModTo {Z : Set X} (hZ : ∀ i, ![U, V] i ⊆ Z) (hU : U ⊆ Z) :
    firstToSmall ≫ smallModTo hZ = TopPair.toSSetPair.map (firstPairInclusion hU) := by
  have := mono_subtypeVal Z
  refine SSetPair.hom_ext_right ?_
  refine Eq.trans ?_ (toSSetPair_map_ofSubsetMap_right _ _).symm
  refine (cancel_mono (toSSet.map (ofHom (ContinuousMap.subtypeVal Z)))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (smallSubcomplexTo_comp ![U, V] hZ)).trans ?_)
  refine (toSmallSingularSubcomplex_ι ![U, V] (i := 0) (Subset.refl U)).trans ?_
  exact toSSet.map_comp (ofHom ⟨Set.inclusion hU, continuous_inclusion hU⟩)
    (ofHom (ContinuousMap.subtypeVal Z))

/-- The simplices of `U` outside `V` are the simplices of the pair `TopComb.smallModSecond` outside
its subobject. -/
theorem exists_relativeSimplex_equiv :
    ∃ e : ∀ n, (TopPair.toSSetPair.obj (firstPair U V)).RelativeSimplex n ≃
        (smallModSecond U V).RelativeSimplex n,
      ∀ n x, (e n x).1 =
        (firstToSmall (U := U) (V := V)).right.app (op (SimplexCategory.mk n)) x.1 := by
  let j := toSSet.map (ofHom (ContinuousMap.subtypeVal U))
  have hj : Mono j := mono_subtypeVal U
  let f := toSmallSingularSubcomplex (X := X) ![U, V] (i := 0) (Subset.refl U)
  have hf (n) (σ : (toSSet.obj (TopCat.of U)).obj n) : (f.app n σ).1 = j.app n σ :=
    toSmallSingularSubcomplex_app_coe ![U, V] (i := 0) (Subset.refl U) σ
  have hr (n) (σ : (X.smallSingularSubcomplex ![U, V] : SSet).obj n) :
      σ ∈ range ((smallModSecond U V).hom.app n) ↔ σ.1 ∈
        (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal V)))).obj n :=
    ⟨by rintro ⟨τ, rfl⟩; exact τ.2, fun h ↦ ⟨⟨σ, h⟩, rfl⟩⟩
  have hinj (n) : Function.Injective (j.app n) := by
    have : Mono (j.app n) := inferInstance
    exact (CategoryTheory.mono_iff_injective _).1 this
  refine ⟨fun n ↦ Equiv.ofBijective (fun x ↦ ⟨f.app _ x.1, fun h ↦ x.2
    ((mem_range_firstPair_iff _).2 (hf _ x.1 ▸ (hr _ _).1 h))⟩) ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩,
    fun _ _ ↦ rfl⟩
  · exact Subtype.ext (hinj _ ((hf _ x.1).symm.trans
      ((congrArg (fun z ↦ z.1.1) hxy).trans (hf _ y.1))))
  · obtain ⟨⟨τ, hτ⟩, hy⟩ := y
    have hV := mt (hr _ _).2 hy
    rw [mem_range_toSSet_subtypeVal_iff] at hV
    obtain ⟨i, hi⟩ := (mem_smallSingularSubcomplex_iff X ![U, V] τ).1 hτ
    have hU : Set.range (X.toSSetObjEquiv _ τ) ⊆ U := by
      fin_cases i
      · exact hi
      · exact absurd hi hV
    obtain ⟨σ, hσ⟩ := (mem_range_toSSet_subtypeVal_iff U _ τ).2 hU
    have hfσ : f.app _ σ = ⟨τ, hτ⟩ := Subtype.ext ((hf _ σ).trans hσ)
    exact ⟨⟨σ, fun h ↦ hy (hfσ ▸ (hr _ _).2 ((hf _ σ).symm ▸ (mem_range_firstPair_iff _).1 h))⟩,
      Subtype.ext hfσ⟩

end Pairs

section Connecting

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  (k : Type*) [CommRing k] [Linear k C]

/-- The short exact sequence of cochains of a pair of simplicial sets. -/
theorem shortExact_pairCochains (P : SSetPair.{w}) (R M : C) :
    ((P.chainComplexShortComplex R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).ShortExact :=
  TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
    (P.shortExact_chainComplexShortComplex R)

variable {X : TopCat.{w}} {U V Z : Set X} (R M : C)

/-- The connecting homomorphism of the pair of a family of subsets. -/
def smallDelta {ι : Type} (F : ι → Set X) (n : ℕ) :
    (((X.smallSingularSubcomplex F : SSet).chainComplex R).linearYonedaObj k M).homology n ⟶
      smallCohomology k R M F (n + 1) :=
  (shortExact_pairCochains k (smallPair F) R M).δ n (n + 1) rfl

/-- Naturality of the connecting homomorphism for the map from the relative chains of a family of
subsets of `Z` to the relative chains of `(X, Z)`. -/
theorem toSmallCohomology_delta {ι : Type} (F : ι → Set X) (hZ : ∀ i, F i ⊆ Z) (n : ℕ)
    (c : (TopCat.of Z).singularCohomology R k M n) :
    toSmallCohomology k R M F hZ (n + 1)
        ((TopPair.ofSubset Z).singularCohomologyδ R k M n (n + 1) rfl c) =
      smallDelta k R M F n (HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
          (SSet.chainComplexMap (smallSubcomplexTo F hZ) R).op) n c) := by
  let φ := (TauCeti.ChainComplex.linearYonedaFunctor k M).mapShortComplex.map
    (ShortComplex.opMap (SSetPair.chainComplexShortComplexMap (smallPairTo F hZ) R))
  have h := HomologicalComplex.HomologySequence.δ_naturality φ
    (shortExact_pairCochains k (TopPair.toSSetPair.obj (TopPair.ofSubset Z)) R M)
    (shortExact_pairCochains k (smallPair F) R M) n (n + 1) rfl
  have h₁ : φ.τ₁ = (TauCeti.ChainComplex.linearYonedaFunctor k M).map
      (SSetPair.chainComplexMap (smallPairTo F hZ) R).op := by
    rw [Functor.mapShortComplex_map_τ₁, ShortComplex.opMap_τ₁,
      SSetPair.chainComplexShortComplexMap_τ₃]
  have h₃ : φ.τ₃ = (TauCeti.ChainComplex.linearYonedaFunctor k M).map
      (SSet.chainComplexMap (smallSubcomplexTo F hZ) R).op := by
    rw [Functor.mapShortComplex_map_τ₃, ShortComplex.opMap_τ₃,
      SSetPair.chainComplexShortComplexMap_τ₁]
    rfl
  rw [h₁, h₃] at h
  exact ConcreteCategory.congr_hom h c

/-- The relative chains of `(U, U ∩ V)` are those of the pair `TopComb.smallModSecond`. -/
theorem injective_firstToSmall (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (R := R)
      (k := k) (M := M) (firstToSmall (U := U) (V := V))) n) := by
  obtain ⟨e, he⟩ := exists_relativeSimplex_equiv (U := U) (V := V)
  have := SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv (R := R) (k := k) (M := M)
    (firstToSmall (U := U) (V := V)) e he
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The simplices of `V` are the simplices of the subobject of `TopComb.smallModSecond`. -/
theorem isIso_smallModTo_left (hZ : ∀ i, ![U, V] i ⊆ Z) :
    IsIso (smallModTo hZ).left := by
  have hw : (smallModTo hZ).left ≫ (TopPair.toSSetPair.obj (firstPair Z V)).hom =
      (smallModSecond U V).hom ≫ smallSubcomplexTo ![U, V] hZ := (smallModTo hZ).w
  have hj : Mono (toSSet.map (ofHom (ContinuousMap.subtypeVal Z))) := mono_subtypeVal Z
  have hc : ((smallModTo hZ).left ≫ (TopPair.toSSetPair.obj (firstPair Z V)).hom) ≫
      toSSet.map (ofHom (ContinuousMap.subtypeVal Z)) =
        (smallModSecond U V).hom ≫ (X.smallSingularSubcomplex ![U, V]).ι := by
    rw [hw]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (smallSubcomplexTo_comp ![U, V] hZ))
  have hm : Mono (smallModTo hZ).left := by
    have h₁ : Mono (((smallModTo hZ).left ≫ (TopPair.toSSetPair.obj (firstPair Z V)).hom) ≫
        toSSet.map (ofHom (ContinuousMap.subtypeVal Z))) := by
      have h₀ : Mono (X.smallSingularSubcomplex ![U, V]).ι :=
        inferInstanceAs (Mono (smallPair ![U, V]).hom)
      rw [hc]
      exact mono_comp' (smallModSecond U V).prop h₀
    have h₂ := mono_of_mono ((smallModTo hZ).left ≫ (TopPair.toSSetPair.obj (firstPair Z V)).hom)
      (toSSet.map (ofHom (ContinuousMap.subtypeVal Z)))
    exact mono_of_mono _ (TopPair.toSSetPair.obj (firstPair Z V)).hom
  have hi (n) : Function.Injective ((toSSet.map (ofHom (ContinuousMap.subtypeVal Z))).app n) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  have hq (n) : Function.Injective ((TopPair.toSSetPair.obj (firstPair Z V)).hom.app n) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  have : ∀ n, IsIso ((smallModTo hZ).left.app n) := fun n ↦ by
    refine (CategoryTheory.isIso_iff_bijective _).2
      ⟨(CategoryTheory.mono_iff_injective _).1 inferInstance, fun τ ↦ ?_⟩
    let σ := (toSSet.map (ofHom (ContinuousMap.subtypeVal Z))).app n
      ((TopPair.toSSetPair.obj (firstPair Z V)).hom.app n τ)
    have hσ : σ ∈ (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal V)))).obj n :=
      (mem_range_firstPair_iff _).1 ⟨τ, rfl⟩
    have hσ' : σ ∈ (X.smallSingularSubcomplex ![U, V]).obj n :=
      (mem_smallSingularSubcomplex_iff X ![U, V] σ).2
        ⟨1, (mem_range_toSSet_subtypeVal_iff V n σ).1 hσ⟩
    exact ⟨⟨⟨σ, hσ'⟩, hσ⟩, hq n (hi n (congrArg (fun f ↦ f.app n ⟨⟨σ, hσ'⟩, hσ⟩) hc))⟩
  exact NatIso.isIso_of_isIso_app _

/-- **Excision for excisive families.** If the sum of the chains of `U` and `V` has the homology of
`(X, Z)`, then the inclusion `(U, U ∩ V) → (Z, V)` induces isomorphisms in cohomology. -/
theorem isIso_firstPairInclusion {T : C} [Projective T] (h : IsExcisiveFamily T ![U, V] Z)
    (hU : U ⊆ Z) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := T) (k := k) (M := M)
      (firstPairInclusion (V := V) hU) n) := by
  let φ := (TauCeti.ChainComplex.linearYonedaFunctor k M).mapShortComplex.map
    (ShortComplex.opMap (SSetPair.chainComplexShortComplexMap (smallPairTo ![U, V] h.1) T))
  have h₁ : φ.τ₁ = (TauCeti.ChainComplex.linearYonedaFunctor k M).map
      (SSetPair.chainComplexMap (smallPairTo ![U, V] h.1) T).op := by
    rw [Functor.mapShortComplex_map_τ₁, ShortComplex.opMap_τ₁,
      SSetPair.chainComplexShortComplexMap_τ₃]
  have h₂ : φ.τ₂ = SSet.cochainComplexMap (R := T) (k := k) (M := M)
      (𝟙 (toSSet.obj X)) := by
    rw [Functor.mapShortComplex_map_τ₂, ShortComplex.opMap_τ₂,
      SSetPair.chainComplexShortComplexMap_τ₂]
    rfl
  have h₃ : φ.τ₃ = SSet.cochainComplexMap (R := T) (k := k) (M := M)
      (smallModTo h.1).right := by
    rw [Functor.mapShortComplex_map_τ₃, ShortComplex.opMap_τ₃,
      SSetPair.chainComplexShortComplexMap_τ₁]
    rfl
  have q₁ : QuasiIso φ.τ₁ := by
    rw [h₁, quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_homologyMap_of_isExcisiveFamily h k M i
  have q₂ : QuasiIso φ.τ₂ := by
    have : IsIso (SSet.chainComplexMap (𝟙 (toSSet.obj X)) T) :=
      CategoryTheory.Functor.map_isIso _ _
    have : IsIso (SSet.cochainComplexMap (R := T) (k := k) (M := M) (𝟙 (toSSet.obj X))) :=
      CategoryTheory.Functor.map_isIso (TauCeti.ChainComplex.linearYonedaFunctor k M) _
    have h : QuasiIso (SSet.cochainComplexMap (R := T) (k := k) (M := M) (𝟙 (toSSet.obj X))) :=
      inferInstance
    rw [h₂]
    exact h
  have q₃ : QuasiIso φ.τ₃ := HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (shortExact_pairCochains k (TopPair.toSSetPair.obj (TopPair.ofSubset Z)) T M)
    (shortExact_pairCochains k (smallPair ![U, V]) T M) q₁ q₂
  have q₃' : QuasiIso (SSet.cochainComplexMap (R := T) (k := k) (M := M)
      (smallModTo h.1).right) := by
    rw [h₃] at q₃
    exact q₃
  have q₄ : QuasiIso (SSet.cochainComplexMap (R := T) (k := k) (M := M) (smallModTo h.1).left) := by
    have := isIso_smallModTo_left h.1
    have : IsIso (SSet.chainComplexMap (smallModTo h.1).left T) := Functor.map_isIso _ _
    have : IsIso (SSet.cochainComplexMap (R := T) (k := k) (M := M) (smallModTo h.1).left) :=
      Functor.map_isIso (TauCeti.ChainComplex.linearYonedaFunctor k M) _
    infer_instance
  have q₅ := SSetPair.quasiIso_cochainComplexMap (R := T) (k := k) (M := M) (smallModTo h.1)
  obtain ⟨e, he⟩ := exists_relativeSimplex_equiv (U := U) (V := V)
  have := SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv (R := T) (k := k) (M := M)
    (firstToSmall (U := U) (V := V)) e he
  have e₁ : SSetPair.cochainComplexMap (R := T) (k := k) (M := M)
      (TopPair.toSSetPair.map (firstPairInclusion (V := V) hU)) =
      SSetPair.cochainComplexMap (smallModTo h.1) ≫ SSetPair.cochainComplexMap firstToSmall := by
    rw [← firstToSmall_comp_smallModTo h.1 hU]
    exact SSetPair.cochainComplexMap_comp _ _
  have q₆ : QuasiIso (SSetPair.cochainComplexMap (R := T) (k := k) (M := M)
      (TopPair.toSSetPair.map (firstPairInclusion (V := V) hU))) := by
    rw [e₁]
    infer_instance
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

end Connecting

section Cup

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N L : C} {X : TopCat.{w}} {U V Z : Set X}

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The coboundary of the product `x ⌣ β` of a cochain `x` of `X`, whose coboundary comes from a
cochain `ζ` of `(X, U)`, and a cocycle `β` of `(X, V)` is the product `ζ ⌣ β` on the relative chains
of `U` and `V`. -/
theorem d_cupCochain_eq (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {p q n : ℕ} (hn : p + q = n)
    (h' : p + 1 + q = n + 1) (x : ((toSSet.obj X).chainComplex R).X p ⟶ M)
    (ζ : ((TopPair.ofSubset U).singularChainComplex R).X (p + 1) ⟶ M)
    (hx : ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ x =
      ((TopPair.ofSubset U).singularChainComplexπ R).f (p + 1) ≫ ζ)
    (β : ((TopPair.ofSubset V).singularChainComplex S).X q ⟶ N)
    (hβ : ((TopPair.ofSubset V).singularChainComplex S).d (q + 1) q ≫ β = 0) :
    ((TopPair.ofSubset V).singularChainComplex T).d (n + 1) n ≫
        TauCeti.ChainComplex.cupCochain k ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u) μ
          p q n hn x β =
      (SSetPair.chainComplexMap (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T).f (n + 1) ≫
        TauCeti.ChainComplex.cupCochain k (familyDiagonal ![U, V] (vanishOn_pair U V) u) μ
          (p + 1) q (n + 1) h' ζ β := by
  refine (TopPair.d_comp_cupCochain_rightAlexanderWhitneyDiagonal (TopPair.ofSubset V) u μ hn h'
    x β hβ).trans ?_
  have h₁ := TauCeti.ChainComplex.cupCochain_naturality (k := k)
    (familyDiagonal ![U, V] (vanishOn_pair U V) u) μ
    ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u)
    (SSetPair.chainComplexMap (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T)
    ((TopPair.ofSubset U).singularChainComplexπ R) (𝟙 _)
    (pairToSmall_comp_familyDiagonal U V u (vanishOn_pair U V)) (p + 1) q (n + 1) h' ζ β
  refine Eq.trans ?_ h₁
  refine congrArg₂ (fun a b ↦ TauCeti.ChainComplex.cupCochain k
    ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u) μ (p + 1) q (n + 1) h' a b) hx ?_
  exact (Category.id_comp β).symm

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The simplices of `U` and of `V` have trivial image in the chains relative to `U` and `V`. -/
theorem smallModIncl_comp_pairToSmall (T : C) :
    SSetPair.chainComplexMap (smallModIncl U V) T ≫
      SSetPair.chainComplexMap (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T = 0 := by
  rw [← cancel_epi ((smallModSecond U V).chainComplexπ T), comp_zero,
    ← SSetPair.chainComplexπ_naturality_assoc]
  exact (congrArg (_ ≫ ·) (chainComplexπ_comp_pairToSmall ![U, V] (i := 1) (Subset.refl V) T)).trans
    ((smallPair ![U, V]).chainComplexShortComplex T).zero

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The image of a class of `(Z, V)` in the cohomology of the simplices of `U` and `V` can be
computed in the pair `TopComb.smallModSecond`. -/
theorem smallSubcomplexTo_singularCohomologyπ (hZ : ∀ i, ![U, V] i ⊆ Z) (n : ℕ)
    (c : (firstPair Z V).singularCohomology T k L n) :
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
      (SSet.chainComplexMap (smallSubcomplexTo ![U, V] hZ) T).op) n
        ((firstPair Z V).singularCohomologyπ T k L n c) =
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
        ((smallModSecond U V).chainComplexπ T).op) n
          (HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
            (SSetPair.chainComplexMap (smallModTo hZ) T).op) n c) := by
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n c).symm.trans
    (Eq.trans ?_ (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n c))
  exact congrArg (fun φ : (smallModSecond U V).right.chainComplex T ⟶
    (TopPair.toSSetPair.obj (firstPair Z V)).chainComplex T ↦
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map φ.op) n c)
    (SSetPair.chainComplexπ_naturality T (smallModTo hZ))

/-- **The boundary operator and relative cup products.** Let `U`, `V ⊆ Z ⊆ X` be such that the sum
of the chains of `U` and `V` has the homology of `(X, Z)`, let `a ∈ Hᵖ(U)` and `b ∈ H^q(X, V)`. If
`c ∈ Hⁿ(Z, V)` restricts to `a ⌣ b|(U, U ∩ V)` in `Hⁿ(U, U ∩ V)`, then the boundary
`Hⁿ(Z) → Hⁿ⁺¹(X, Z)` of the image of `c` in `Hⁿ(Z)` is `δ a ⌣ b`, where `δ a ∈ Hᵖ⁺¹(X, U)`. -/
theorem delta_eq_excisiveCup [Projective T] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (h : IsExcisiveFamily T ![U, V] Z) (hU : U ⊆ Z) {p q n : ℕ} (hn : p + q = n)
    (h' : p + 1 + q = n + 1) (a : (TopPair.ofSubset U).snd.singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q)
    (c : (firstPair Z V).singularCohomology T k L n)
    (hc : TopPair.singularCohomologyMap (firstPairInclusion hU) n c =
      (firstPair U V).singularCup k u μ p q n hn a
        (TopPair.singularCohomologyMap (firstPairIncl U V) q b)) :
    (TopPair.ofSubset Z).singularCohomologyδ T k L n (n + 1) rfl
        ((firstPair Z V).singularCohomologyπ T k L n c) =
      excisiveCup k u μ h (p + 1) q (n + 1) h'
        ((TopPair.ofSubset U).singularCohomologyδ R k M p (p + 1) rfl a) b := by
  obtain ⟨β, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  obtain ⟨ζ, hζ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (p + 1)
    ((TopPair.ofSubset U).singularCohomologyδ R k M p (p + 1) rfl a)
  obtain ⟨x, α, hdx, hgx, rfl⟩ :=
    ((TopPair.ofSubset U).shortExact_singularCochainComplexShortComplex R k
      M).moduleCat_exists_d_eq_of_δ_eq p (p + 1) rfl a ζ hζ.symm
  apply injective_toSmallCohomology k L h (n + 1)
  rw [toSmallCohomology_excisiveCup, ← hζ, TauCeti.ChainComplex.cup_homologyπ]
  refine (toSmallCohomology_delta k T L ![U, V] h.1 n _).trans ?_
  let βi := ((TopPair.ofSubset V).singularCochainComplex S k N).iCycles q β
  let ζi := ((TopPair.ofSubset U).singularCochainComplex R k M).iCycles (p + 1) ζ
  let y : ((TopPair.ofSubset V).singularChainComplex T).X n ⟶ L :=
    TauCeti.ChainComplex.cupCochain k ((TopPair.ofSubset V).rightAlexanderWhitneyDiagonal u) μ
      p q n hn x βi
  let w := TauCeti.ChainComplex.cupCochain k (familyDiagonal ![U, V] (vanishOn_pair U V) u) μ
    (p + 1) q (n + 1) h' ζi βi
  have hy : ((TopPair.ofSubset V).singularChainComplex T).d (n + 1) n ≫ y =
      (SSetPair.chainComplexMap (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T).f (n + 1) ≫ w :=
    d_cupCochain_eq k u μ hn h' x ζi hdx βi
      (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles _ _ _)
  -- The restriction of `y` to the simplices of `U` and `V` is a cocycle.
  let j := SSetPair.chainComplexMap (smallModIncl U V) T
  have hj : j ≫ SSetPair.chainComplexMap (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T = 0 :=
    smallModIncl_comp_pairToSmall T
  have hyS : ((smallModSecond U V).chainComplex T).d (n + 1) n ≫ j.f n ≫ y = 0 := by
    rw [← j.comm_assoc, hy, ← Category.assoc, ← HomologicalComplex.comp_f, hj,
      HomologicalComplex.zero_f, zero_comp]
  let K := ((smallModSecond U V).chainComplex T).linearYonedaObj k L
  let y' : K.cycles n := K.cyclesMk (j.f n ≫ y) (n + 1) (by simp) hyS
  have hy' : K.iCycles n y' = j.f n ≫ y :=
    HomologicalComplex.i_cyclesMk (C := ModuleCat k) K _ (n + 1) _ hyS
  -- Its class is the image of `c`.
  have hcy : HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
      (smallModTo h.1)) n c = K.homologyπ n y' := by
    apply injective_firstToSmall k T L n
    have e₁ : SSetPair.chainComplexMap firstToSmall T ≫ SSetPair.chainComplexMap (smallModTo h.1) T
        = SSetPair.chainComplexMap (TopPair.toSSetPair.map (firstPairInclusion (V := V) hU)) T :=
      (Functor.map_comp _ _ _).symm.trans (congrArg (SSetPair.chainComplexMap · T)
        (firstToSmall_comp_smallModTo h.1 hU))
    have e₂ : SSetPair.chainComplexMap firstToSmall T ≫ j =
        SSetPair.chainComplexMap (TopPair.toSSetPair.map (firstPairIncl U V)) T :=
      (Functor.map_comp _ _ _).symm.trans (congrArg (SSetPair.chainComplexMap · T)
        firstToSmall_comp_smallModIncl)
    refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n
      c).symm.trans ?_
    refine Eq.trans ?_ (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _
      n y').symm
    refine (congrArg (fun φ : (TopPair.toSSetPair.obj (firstPair U V)).chainComplex T ⟶
      (TopPair.toSSetPair.obj (firstPair Z V)).chainComplex T ↦ HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor k L).map φ.op) n c) e₁).trans (hc.trans ?_)
    refine (congrArg ((firstPair U V).singularCup k u μ p q n hn _)
      (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ q β)).trans ?_
    refine (TopPair.singularCup_homologyπ k (firstPair U V) u μ p q n hn α _).trans ?_
    refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ n ?_)
    refine (TauCeti.ChainComplex.iCycles_cupCycles _ μ p q n hn _ _).trans ?_
    refine Eq.trans ?_ (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ n
      y').symm
    rw [hy']
    have e₃ := TopPair.singularChainComplexMap_f_cupCochain_rightAlexanderWhitneyDiagonal (k := k)
      (firstPairIncl U V) u μ p q n hn x βi
    refine Eq.trans ?_ (e₃.symm.trans ?_)
    · refine congrArg₂ (fun a b ↦ TauCeti.ChainComplex.cupCochain k
        ((firstPair U V).rightAlexanderWhitneyDiagonal u) μ p q n hn a b) (hgx.symm.trans ?_)
        (TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply _ q β)
      exact congrArg (fun φ : TopCat.of U ⟶ X ↦ (SSet.chainComplexMap (toSSet.map φ) R).f p ≫ x)
        (TopPair.ofSubsetMap_fst (X := TopCat.of U) (ofHom (ContinuousMap.subtypeVal U)) _).symm
    · exact (congrArg (fun φ : (TopPair.toSSetPair.obj (firstPair U V)).chainComplex T ⟶
        (TopPair.toSSetPair.obj (TopPair.ofSubset V)).chainComplex T ↦ φ.f n ≫ y) e₂).symm.trans
          (Category.assoc _ _ _)
  have hπ : HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
      (SSet.chainComplexMap (smallSubcomplexTo ![U, V] h.1) T).op) n
        ((firstPair Z V).singularCohomologyπ T k L n c) =
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
        ((smallModSecond U V).chainComplexπ T).op) n (K.homologyπ n y') := by
    rw [← hcy]
    exact smallSubcomplexTo_singularCohomologyπ k h.1 n c
  refine (congrArg (smallDelta k T L ![U, V] n) (hπ.trans
    (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ n y'))).trans ?_
  refine (shortExact_pairCochains k (smallPair ![U, V]) T L).moduleCat_δ_homologyπ n (n + 1) rfl _
    (((TopPair.ofSubset V).singularChainComplexπ T).f n ≫ y) ?_ _ ?_
  · have e₀ := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply (k := k)
      ((smallModSecond U V).chainComplexπ T) n y'
    refine Eq.trans ?_ e₀.symm
    rw [hy']
    have e := congrArg (fun φ ↦ φ.f n ≫ y) (SSetPair.chainComplexπ_naturality T (smallModIncl U V))
    refine Eq.trans ?_ (e.trans ?_)
    · exact (Category.assoc _ _ _).symm
    · exact Category.assoc _ _ _
  · refine (congrArg _ (TauCeti.ChainComplex.iCycles_cupCycles _ μ (p + 1) q (n + 1) h' ζ
      β)).trans ?_
    have e₁ : (smallPair ![U, V]).chainComplexπ T =
        (TopPair.ofSubset V).singularChainComplexπ T ≫ SSetPair.chainComplexMap
          (pairToSmall ![U, V] (i := 1) (Subset.refl V)) T :=
      (chainComplexπ_comp_pairToSmall ![U, V] (i := 1) (Subset.refl V) T).symm
    have e₂ := congrArg (fun φ : (toSSet.obj X).chainComplex T ⟶
      (smallPair ![U, V]).chainComplex T ↦ φ.f (n + 1) ≫ w) e₁
    refine e₂.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hy.symm).trans ?_))
    exact ((TopPair.ofSubset V).singularChainComplexπ T).comm_assoc (n + 1) n y

end Cup

end TopComb
