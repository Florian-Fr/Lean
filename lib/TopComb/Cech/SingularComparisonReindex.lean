module

public import TopComb.Cech.SingularComparison
public import TauCeti.CategoryTheory.ConcreteCategory.Basic

@[expose] public section

/-!
# Čech and singular cohomology: reindexing families of open sets

For families `U : ι → Opens X` and `V : κ → Opens Y` indexed by linearly ordered types, an order
embedding `φ : ι ↪o κ` and a map `f : X → Y` carrying `U i` into `V (φ i)` induce a map of the
ordered Čech double complexes of singular chains, which sends the summand `C(U_s)` to the summand
`C(V_{φ(s)})` by `f` (`Cech.reindexDoubleComplexMap`). It is compatible with the augmentations onto
the singular chains (`Cech.reindexTotalMap_comp_cechTotalAugmentation`) and onto the chains of the
nerves (`Cech.reindexTotalMap_comp_familyAugmentation`), so the comparison maps of coverings are
natural for such maps (`Cech.familyComparison_reindex`).
-/

noncomputable section

open CategoryTheory Limits Opposite Finset TopologicalSpace AbstractSimplicialComplex
open scoped Simplicial

namespace TopComb.Cech

variable {X Y : TopCat.{0}} {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  (U : ι → Opens X) (V : κ → Opens Y) (φ : ι ↪o κ) (f : X ⟶ Y)
  (hf : ∀ i, Set.MapsTo f (U i) (V (φ i))) (R : Type) [CommRing R]

/-- The image of a finite set of indices. -/
abbrev imageIndex {p : ℕ} (s : {s : Finset ι // #s = p + 1}) : {t : Finset κ // #t = p + 1} :=
  ⟨s.1.map φ.toEmbedding, by rw [Finset.card_map, s.2]⟩

include hf in
/-- `f` carries `U_s` into `V_{φ(s)}`. -/
theorem mapsTo_inf_map (s : Finset ι) :
    Set.MapsTo f ((s.inf U : Opens X) : Set X)
      (((s.map φ.toEmbedding).inf V : Opens Y) : Set Y) := by
  intro y hy
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf] at hy ⊢
  simp only [Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply, Finset.mem_map] at hy ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hf i (hy i hi)

/-- The restriction `U_s → V_{φ(s)}` of `f`. -/
def reindexInfMap (s : Finset ι) :
    (Opens.toTopCat X).obj (s.inf U) ⟶ (Opens.toTopCat Y).obj ((s.map φ.toEmbedding).inf V) :=
  TopCat.ofHom ⟨fun y => ⟨f y.1, mapsTo_inf_map U V φ f hf s y.2⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable {V} in
/-- The summand inclusions of the Čech double complex, after a restriction, depend only on the
underlying finite set. -/
theorem map_cechDoubleComplexι_congr {p : ℕ} {u t t' : Finset κ} (h : t ⊆ u) (h' : t' ⊆ u)
    (ht : #t = p + 1) (ht' : #t' = p + 1) (e : t = t') :
    (TauCeti.cechSingularChains V (ModuleCat.of R R)).map (homOfLE h).op ≫
        TauCeti.cechDoubleComplexι V (ModuleCat.of R R) ⟨t, ht⟩ =
      (TauCeti.cechSingularChains V (ModuleCat.of R R)).map (homOfLE h').op ≫
        TauCeti.cechDoubleComplexι V (ModuleCat.of R R) ⟨t', ht'⟩ := by
  subst e
  rfl

/-- The restrictions of `f` commute with the restrictions to smaller intersections. -/
@[reassoc]
theorem reindexInfMap_comp_map {s t : Finset ι} (hts : t ⊆ s)
    (h : t.map φ.toEmbedding ⊆ s.map φ.toEmbedding) :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).map (reindexInfMap U V φ f hf s) ≫
      (TauCeti.cechSingularChains V (ModuleCat.of R R)).map (homOfLE h).op =
    (TauCeti.cechSingularChains U (ModuleCat.of R R)).map (homOfLE hts).op ≫
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).map (reindexInfMap U V φ f hf t) :=
  (Functor.map_comp_eq_of_apply_eq _ _ _
      ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono hts)) ≫ reindexInfMap U V φ f hf t)
      fun _ => rfl).trans
    (Functor.map_comp_eq_of_apply_eq _ _ _ _ fun _ => rfl).symm

/-- The term of the horizontal differential of the image of a summand. -/
theorem reindex_d_term {p : ℕ} (s : {s : Finset ι // #s = p + 1 + 1}) (i : s.1) :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).map (reindexInfMap U V φ f hf s.1) ≫
      (TauCeti.cechSingularChains V (ModuleCat.of R R)).map
        (homOfLE ((s.1.map φ.toEmbedding).erase_subset (φ.toEmbedding i.1))).op ≫
      TauCeti.cechDoubleComplexι V (ModuleCat.of R R)
        ⟨(s.1.map φ.toEmbedding).erase (φ.toEmbedding i.1), by
          rw [Finset.card_erase_of_mem (Finset.mem_map_of_mem _ i.2), Finset.card_map, s.2,
            Nat.add_sub_cancel]⟩ =
    (TauCeti.cechSingularChains U (ModuleCat.of R R)).map (homOfLE (s.1.erase_subset i.1)).op ≫
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).map (reindexInfMap U V φ f hf (s.1.erase i.1)) ≫
      TauCeti.cechDoubleComplexι V (ModuleCat.of R R) (imageIndex φ
        (⟨s.1.erase i.1, by rw [Finset.card_erase_of_mem i.2, s.2, Nat.add_sub_cancel]⟩ :
          {t : Finset ι // #t = p + 1})) := by
  have h : (s.1.erase i.1).map φ.toEmbedding ⊆ s.1.map φ.toEmbedding :=
    Finset.map_subset_map.2 (s.1.erase_subset i.1)
  refine (congrArg (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).map (reindexInfMap U V φ f hf s.1) ≫ ·)
    (map_cechDoubleComplexι_congr R (V := V) (u := s.1.map φ.toEmbedding) _ h _
      (by rw [Finset.card_map, Finset.card_erase_of_mem i.2, s.2, Nat.add_sub_cancel])
      (Finset.map_erase φ.toEmbedding s.1 i.1).symm)).trans ?_
  exact reindexInfMap_comp_map_assoc U V φ f hf R (s.1.erase_subset i.1) h _

/-- The map of a column of the Čech double complexes: on the summand `C(U_s)` it is the map to
`C(V_{φ(s)})` induced by `f`. -/
def reindexColumnMap (p : ℕ) : (familyDoubleComplex U R).X p ⟶ (familyDoubleComplex V R).X p :=
  TauCeti.cechDoubleComplexDesc U (ModuleCat.of R R) fun s =>
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).map (reindexInfMap U V φ f hf s.1) ≫
        TauCeti.cechDoubleComplexι V (ModuleCat.of R R) (imageIndex φ s)

/-- On the summand `C(U_s)`, the map of a column is the map to `C(V_{φ(s)})` induced by `f`. -/
@[reassoc]
theorem ι_reindexColumnMap {p : ℕ} (s : {s : Finset ι // #s = p + 1}) :
    TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s ≫ reindexColumnMap U V φ f hf R p =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).map (reindexInfMap U V φ f hf s.1) ≫
          TauCeti.cechDoubleComplexι V (ModuleCat.of R R) (imageIndex φ s) :=
  TauCeti.ι_cechDoubleComplexDesc _ _ _ s

/-- `φ` preserves the number of elements of `s` below `i`. -/
theorem card_filter_lt_map (s : Finset ι) (i : ι) :
    #((s.map φ.toEmbedding).filter (· < φ i)) = #(s.filter (· < i)) := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext j
  simp

/-- **The map of the Čech double complexes** induced by `φ` and `f`. -/
def reindexDoubleComplexMap : familyDoubleComplex U R ⟶ familyDoubleComplex V R where
  f p := reindexColumnMap U V φ f hf R p
  comm' := by
    rintro _ p rfl
    refine TauCeti.cechDoubleComplex_hom_ext U (ModuleCat.of R R) fun s => ?_
    rw [ι_reindexColumnMap_assoc, TauCeti.ι_cechDoubleComplex_d V (ModuleCat.of R R)
      (imageIndex φ s), TauCeti.ι_cechDoubleComplex_d_assoc U (ModuleCat.of R R) s,
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine (Fintype.sum_bijective (fun i : s.1 => (⟨φ.toEmbedding i, Finset.mem_map_of_mem _ i.2⟩ :
      (s.1.map φ.toEmbedding : Set κ))) ⟨fun i j h => Subtype.ext (φ.injective
        (congrArg Subtype.val h)), fun j => ?_⟩ _ _ fun i => ?_).symm
    · obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
      exact ⟨⟨i, hi⟩, Subtype.ext hij⟩
    · rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc, ι_reindexColumnMap]
      refine congrArg₂ (fun (a : ℤ) b => a • b) (congrArg _ (card_filter_lt_map φ s.1 i.1).symm) ?_
      exact (reindex_d_term U V φ f hf R s i).symm


/-- The columns of the map of the Čech double complexes. -/
@[simp]
theorem reindexDoubleComplexMap_f (p : ℕ) :
    (reindexDoubleComplexMap U V φ f hf R).f p = reindexColumnMap U V φ f hf R p :=
  rfl

/-- On the column `0`, the map of the Čech double complexes commutes with the augmentations onto
the singular chains of `X` and `Y`. -/
theorem reindexColumnMap_zero_comp_cechAugmentation :
    reindexColumnMap U V φ f hf R 0 ≫ TauCeti.cechAugmentation V (ModuleCat.of R R) =
      TauCeti.cechAugmentation U (ModuleCat.of R R) ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map f := by
  refine TauCeti.cechDoubleComplex_hom_ext U (ModuleCat.of R R) fun s => ?_
  rw [ι_reindexColumnMap_assoc, TauCeti.ι_cechAugmentation, TauCeti.ι_cechAugmentation_assoc]
  exact (Functor.map_comp_eq_of_apply_eq _ _ _
      (Opens.inclusion' (s.1.inf U) ≫ f) fun _ => rfl).trans
    (Functor.map_comp_eq_of_apply_eq _ _ _ _ fun _ => rfl).symm

/-- **The map of the total complexes** of the Čech double complexes induced by `φ` and `f`. -/
def reindexTotalMap :
    (familyDoubleComplex U R).total (ComplexShape.down ℕ) ⟶
      (familyDoubleComplex V R).total (ComplexShape.down ℕ) :=
  HomologicalComplex₂.total.map (reindexDoubleComplexMap U V φ f hf R) (ComplexShape.down ℕ)

/-- **The map of the total complexes commutes with the augmentations** onto the singular chains
of `X` and `Y`. -/
theorem reindexTotalMap_comp_cechTotalAugmentation :
    reindexTotalMap U V φ f hf R ≫ TauCeti.cechTotalAugmentation V (ModuleCat.of R R) =
      TauCeti.cechTotalAugmentation U (ModuleCat.of R R) ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map f := by
  simp only [reindexTotalMap, TauCeti.cechTotalAugmentation_def,
    HomologicalComplex₂.total_map_totalAugmentation, HomologicalComplex₂.totalAugmentation_comp,
    reindexDoubleComplexMap_f, reindexColumnMap_zero_comp_cechAugmentation]

/-- The nerve of `U` maps to the nerve of `V`: the vertex `i` goes to `φ(i)`. -/
theorem reindexNerveMap_mem {t : Finset (FamilyVertex U)} (ht : t ∈ familyNerve U) :
    t.image (fun i => (⟨φ i.1, (i.2.image f).mono (Set.image_subset_iff.2 (hf i.1))⟩ :
      FamilyVertex V)) ∈ familyNerve V := by
  obtain ⟨hne, x, hx⟩ := ht
  refine ⟨hne.image _, f x, ?_⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hf i.1 (hx i hi)

/-- **The simplicial map of nerves induced by `φ` and `f`**: the vertex `i` goes to `φ(i)`. -/
def reindexNerveMap : PreAbstractSimplicialComplex.SimplicialMap
    (familyNerve U).toPreAbstractSimplicialComplex (familyNerve V).toPreAbstractSimplicialComplex
    where
  toFun i := ⟨φ i.1, (i.2.image f).mono (Set.image_subset_iff.2 (hf i.1))⟩
  map_face' _ ht := reindexNerveMap_mem U V φ f hf ht

/-- The map of nerves is increasing. -/
theorem reindexNerveMap_strictMono : StrictMono (reindexNerveMap U V φ f hf) :=
  fun _ _ h => φ.strictMono h

omit [LinearOrder ι] [LinearOrder κ] in
variable {U V} in
/-- A map of intersections sends the summand of a singular `0`-simplex to the summand of its
image. -/
@[reassoc]
theorem cechι_map_of' {s : Finset ι} {t : Finset κ}
    (g : (Opens.toTopCat X).obj (s.inf U) ⟶ (Opens.toTopCat Y).obj (t.inf V))
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋0⦌) :
    cechι U R x ≫
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map g).f 0 =
      cechι V R ((TopCat.toSSet.map g).app _ x) :=
  SSet.ι_chainComplexMap_f _ _ _ _ x

/-- **The map of the total complexes commutes with the augmentations onto the nerve chains**. -/
theorem reindexTotalMap_comp_familyAugmentation :
    reindexTotalMap U V φ f hf R ≫ familyAugmentation V R =
      familyAugmentation U R ≫
        Smith.relChainComplexMap R (reindexNerveMap U V φ f hf) (fun _ h => (h : False).elim) := by
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  rcases q with _ | q
  · obtain rfl : p = n := h
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reindexTotalMap,
      HomologicalComplex₂.ιTotal_map_assoc, ιTotal_familyAugmentation_f_zero,
      ιTotal_familyAugmentation_f_zero_assoc]
    refine TauCeti.cechDoubleComplex_X_X_hom_ext U (ModuleCat.of R R) (fun s => ?_)
    refine cechι_hom_ext (s := s.1) R (fun x => ?_)
    have hι := congrArg (fun φ => φ.f 0) (ι_reindexColumnMap U V φ f hf R s)
    simp only [HomologicalComplex.comp_f] at hι
    rw [reindexDoubleComplexMap_f, reassoc_of% hι, cechι_map_of'_assoc, ι_nerveAugmentationF,
      cechι_nerveAugmentationSummand, ι_nerveAugmentationF_assoc,
      cechι_nerveAugmentationSummand'_assoc]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change _ = Smith.RelChain.map R (reindexNerveMap U V φ f hf) (fun _ h => (h : False).elim) p
      (Finsupp.single (familyCell _ _ _) 1)
    rw [Smith.RelChain.map_single_of_strictMonoOn _ _ _
      ((reindexNerveMap_strictMono U V φ f hf).strictMonoOn _),
      Smith.RelChain.proj_single_of_notMem (fun h => h)]
    refine congrArg (Finsupp.single · (1 : R)) ?_
    refine Smith.RelCell.ext (Subtype.ext (Subtype.ext ?_))
    rw [AbstractSimplicialComplex.RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    ext w
    simp only [familyCell_val, familyFace, Finset.mem_subtype, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, haw⟩
      refine ⟨⟨a, nonempty_of_mem (nonempty_iInter_of_simplex x) ha⟩, ha, Subtype.ext haw⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1, ha, rfl⟩
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reindexTotalMap,
      HomologicalComplex₂.ιTotal_map_assoc, ιTotal_familyAugmentation_f_succ,
      ιTotal_familyAugmentation_f_succ_assoc, comp_zero, zero_comp]

variable (M : ModuleCat.{0} R) (n : ℕ)

/-- **Naturality of the comparison maps of coverings**: for families `U` of `X` and `V` of `Y`
covering the spaces, an order embedding `φ` of the indices and a map `f : X → Y` carrying `U i`
into `V (φ i)`, the comparison maps intertwine the map of nerves and the singular cohomology map
of `f`. -/
theorem familyComparison_reindex (hU : ⋃ i, (U i : Set X) = Set.univ)
    (hV : ⋃ i, (V i : Set Y) = Set.univ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (reindexNerveMap U V φ f hf)
        (fun _ h => (h : False).elim)) M n ≫ familyComparison U R M n hU =
      familyComparison V R M n hV ≫ Smith.cohomologyMap
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map f) M n := by
  have := isIso_cohomologyMap_cechTotalAugmentation U R M n hU
  have := isIso_cohomologyMap_cechTotalAugmentation V R M n hV
  have h1 := congrArg (fun φ => Smith.cohomologyMap φ M n)
    (reindexTotalMap_comp_familyAugmentation U V φ f hf R)
  have h2 := congrArg (fun φ => Smith.cohomologyMap φ M n)
    (reindexTotalMap_comp_cechTotalAugmentation U V φ f hf R)
  simp only [Smith.cohomologyMap_comp] at h1 h2
  rw [familyComparison, familyComparison, ← Category.assoc, ← h1, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, reassoc_of% h2, IsIso.hom_inv_id, Category.comp_id]
end TopComb.Cech
