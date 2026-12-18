module

public import TopComb.Cohomology.DualityOverlapChains
public import TopComb.Cohomology.SmallPairExcision
public import TopComb.Cohomology.SingularComplementPairComparison

@[expose] public section

/-! # Small relative overlap representatives -/

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial TopCat

universe w v u

namespace TopComb

private theorem smallPair_quotient_kills_cover_member
    {k : Type u} [Ring k] {X : TopCat.{w}} (R : ModuleCat.{max w v} k) (A B : Set X)
    {i : Fin 2} {D : Set X} (h : D ⊆ ![A, B] i) (n : ℕ) :
    (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal D))) R).f n ≫
        ((X.smallSingularSubcomplex ![A, B]).pair.chainComplexπ R).f n = 0 := by
  have h' := congrArg (fun f => (SSet.chainComplexMap f R).f n) (toSmallSingularSubcomplex_ι ![A, B] h)
  rw [← h', ← SSet.chainComplexMap_f_comp]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((X.smallSingularSubcomplex ![A, B]).pair.chainComplex_condition_f R n)).trans comp_zero)

/-- The overlap chain from a split relative representative is already a cycle
modulo the small chains of the two complements pulled back to the overlap. -/
theorem exists_overlap_small_relative_cycle_of_split
    {k : Type u} [Ring k] {X : TopCat.{w}} (R : ModuleCat.{max w v} k)
    (K L W : Set X) (n : ℕ)
    (x : ((toSSet.obj (of ↥(Kᶜ))).chainComplex R).X n)
    (y : ((toSSet.obj (of ↥(Lᶜ))).chainComplex R).X n)
    (s : ((toSSet.obj (of W)).chainComplex R).X n)
    (z : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).cycles n)
    (hz : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplexπ R).f n
      ((SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Kᶜ))) R).f n x +
        (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Lᶜ))) R).f n y +
        (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal W))) R).f n s) =
      ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).iCycles n z) :
    let Q := ((of W).smallSingularSubcomplex ![(Subtype.val ⁻¹' Kᶜ : Set W), Subtype.val ⁻¹' Lᶜ]).pair
    ∃ s' : (Q.chainComplex R).cycles n,
      (Q.chainComplex R).iCycles n s' = (Q.chainComplexπ R).f n s := by
  intro Q
  let P := TopPair.toSSetPair.obj (TopPair.ofSubset (K ∪ L)ᶜ)
  let P' := (X.smallSingularSubcomplex ![Kᶜ, Lᶜ]).pair
  let j := ofHom (ContinuousMap.subtypeVal W)
  let f : Q ⟶ P' := smallSingularPairPreimageMap j Kᶜ Lᶜ
  let g : P ⟶ P' := singularSmallComplementPairInclusion Kᶜ Lᶜ (i := 0)
    ((Set.compl_subset_compl.2 Set.subset_union_left).trans (Matrix.cons_val_zero _ _).superset)
  let F := SSetPair.chainComplexMap f R
  let G := SSetPair.chainComplexMap g R
  have hmono : Mono j := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have hinj := isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f j Kᶜ Lᶜ R
    ((ComplexShape.down ℕ).next n)
  have hf : (Q.chainComplexπ R).f n ≫ F.f n = (SSet.chainComplexMap (toSSet.map j) R).f n ≫
      (P'.chainComplexπ R).f n := by
    have hrf : f.right = toSSet.map j := smallSingularSubcomplexPairMap_right j _ _
    have hπ := congrArg (fun m => m.f n) (SSetPair.chainComplexπ_naturality R f)
    exact hπ.symm.trans (congrArg (fun m => (SSet.chainComplexMap m R).f n ≫ (P'.chainComplexπ R).f n) hrf)
  have hg : (P.chainComplexπ R).f n ≫ G.f n = (P'.chainComplexπ R).f n := by
    have hπ := congrArg (fun m => m.f n) (SSetPair.chainComplexπ_naturality R g)
    have hi : SSet.chainComplexMap g.right R = 𝟙 ((toSSet.obj X).chainComplex R) :=
      CategoryTheory.Functor.map_id _ _
    exact hπ.symm.trans ((congrArg (fun m => (m ≫ P'.chainComplexπ R).f n) hi).trans
      (congrArg (fun m : ((toSSet.obj X).chainComplex R) ⟶ P'.chainComplex R => m.f n)
        (Category.id_comp _)))
  let q : ((toSSet.obj X).chainComplex R).X n ⟶ _ := (P'.chainComplexπ R).f n
  let a := (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Kᶜ))) R).f n
  let b := (SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal Lᶜ))) R).f n
  let c := (SSet.chainComplexMap (toSSet.map j) R).f n
  have hqa : q (a x) = 0 := by
    exact (ConcreteCategory.congr_hom (smallPair_quotient_kills_cover_member R Kᶜ Lᶜ
      (i := 0) (Matrix.cons_val_zero Kᶜ ![Lᶜ]).superset n) x).trans (by rfl)
  have hqb : q (b y) = 0 := by
    exact (ConcreteCategory.congr_hom (smallPair_quotient_kills_cover_member R Kᶜ Lᶜ (i := 1)
      ((Matrix.cons_val_one Kᶜ ![Lᶜ]).trans (Matrix.cons_val_zero Lᶜ ![])).superset n) y).trans (by rfl)
  have hq : q (a x + b y + c s) = G.f n ((P.chainComplex R).iCycles n z) :=
    (ConcreteCategory.congr_hom hg (a x + b y + c s)).symm.trans (congrArg (fun a => G.f n a) hz)
  have hgz : q (c s) = G.f n ((P.chainComplex R).iCycles n z) := by
    simpa only [map_add, hqa, hqb, zero_add] using hq
  let s₀ := (Q.chainComplexπ R).f n s
  have hs : F.f n s₀ = G.f n ((P.chainComplex R).iCycles n z) := (ConcreteCategory.congr_hom hf s).trans hgz
  have hzero : (Q.chainComplex R).d n ((ComplexShape.down ℕ).next n) s₀ = 0 :=
    (ModuleCat.mono_iff_injective _).1 hinj.mono (by
      change F.f ((ComplexShape.down ℕ).next n) ((Q.chainComplex R).d n _ s₀) = F.f _ 0
      rw [← Hom.comm_apply, hs, Hom.comm_apply, moduleCat_d_iCycles_apply, map_zero, map_zero])
  exact ⟨(Q.chainComplex R).moduleCatCyclesMk s₀ _ rfl hzero,
    (Q.chainComplex R).iCycles_moduleCatCyclesMk n s₀ _ rfl hzero⟩



/-- The small relative quotient followed by comparison to all complement
chains is the ordinary quotient to the complement pair. -/
theorem chainComplexπ_smallSingularPairToComplement
    {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
    {X : TopCat.{0}} {A B K : Set X} (h : A ∪ B ⊆ Kᶜ) (R : C) :
    (X.smallSingularSubcomplex ![A, B]).pair.chainComplexπ R ≫
      SSetPair.chainComplexMap (smallSingularPairToComplement h) R =
      (TopPair.ofSubset Kᶜ).singularChainComplexπ R := by
  let f := TopPair.ofSubsetMap (𝟙 X) (fun _ hx => h hx)
  let g := smallSingularSubcomplexPairToUnion A B
  have h₀ : (TopPair.toSSetPair.map f).right = 𝟙 (toSSet.obj X) :=
    singularComplementPairInclusion_right h
  have hg : (g ≫ TopPair.toSSetPair.map f).right = 𝟙 (toSSet.obj X) := by
    rw [MorphismProperty.Comma.comp_right, smallSingularSubcomplexPairToUnion_right, h₀]
    exact Category.id_comp (𝟙 (toSSet.obj X))
  have hmap : SSet.chainComplexMap (smallSingularPairToComplement h).right R = 𝟙 _ :=
    (congrArg (SSet.chainComplexMap · R) hg).trans (CategoryTheory.Functor.map_id _ _)
  rw [← SSetPair.chainComplexπ_naturality, hmap]
  exact Category.id_comp _

/-- Relative cycles in the small and ordinary complement pairs represent
the same class after comparison if they have the same absolute lift. -/
theorem homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift
    {k : Type u} [Ring k] {X : TopCat.{0}} {A B K : Set X} (h : A ∪ B ⊆ Kᶜ)
    (R : ModuleCat.{v} k) (n : ℕ)
    (s : ((toSSet.obj X).chainComplex R).X n)
    (z : (((X.smallSingularSubcomplex ![A, B]).pair).chainComplex R).cycles n)
    (z' : ((TopPair.ofSubset Kᶜ).singularChainComplex R).cycles n)
    (hz : ((X.smallSingularSubcomplex ![A, B]).pair.chainComplex R).iCycles n z =
      ((X.smallSingularSubcomplex ![A, B]).pair.chainComplexπ R).f n s)
    (hz' : ((TopPair.ofSubset Kᶜ).singularChainComplex R).iCycles n z' =
      ((TopPair.ofSubset Kᶜ).singularChainComplexπ R).f n s) :
    SSetPair.homologyMap (smallSingularPairToComplement h) R n
        (((X.smallSingularSubcomplex ![A, B]).pair.chainComplex R).homologyπ n z) =
      ((TopPair.ofSubset Kᶜ).singularChainComplex R).homologyπ n z' := by
  let P := (X.smallSingularSubcomplex ![A, B]).pair
  let Q := TopPair.toSSetPair.obj (TopPair.ofSubset Kᶜ)
  let f := SSetPair.chainComplexMap (smallSingularPairToComplement h) R
  have hπ : (P.chainComplexπ R).f n ≫ f.f n = (Q.chainComplexπ R).f n :=
    congrArg (fun m => m.f n) (chainComplexπ_smallSingularPairToComplement h R)
  have hc : cyclesMap f n z = z' := (Q.chainComplex R).moduleCat_iCycles_injective n
    (((P.chainComplex R).moduleCat_iCycles_cyclesMap_apply n f z).trans
      ((congrArg (f.f n ·) hz).trans ((ConcreteCategory.congr_hom hπ s).trans hz'.symm)))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f n) z).trans
    (congrArg (fun t => (Q.chainComplex R).homologyπ n t) hc)

end TopComb
