module

public import TopComb.Cech.Cohomology
public import TopComb.Cohomology.Singular
public import TauCeti.AlgebraicTopology.Singular.Cech.Map
public import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Data.Finset.Sort

@[expose] public section

/-!
# Čech and singular cohomology: the comparison map of an open covering

For a family `U : ι → Opens X` of open sets of a space `X`, indexed by a linearly ordered type, the
nerve `Cech.familyNerve U` has the indices of the nonempty members as vertices and the finite sets
of them with a common point as faces. The ordered Čech double complex of singular chains of `U`
(TauCeti's `TauCeti.cechDoubleComplex`, column `p` the sum of the singular chains of the
intersections of `p + 1` members) maps to the simplicial chains of the nerve: on a summand of
singular degree `0` a point of `U_s` goes to the cell `s`, and the summands of positive singular
degree go to zero (`Cech.nerveAugmentation`). With the augmentation of the double complex onto
the singular chains of `X`, a quasi-isomorphism for a covering
(`TauCeti.quasiIso_cechTotalAugmentation`), this gives the comparison map `Hⁿ(K(U); M) → Hⁿ(X; M)`
from the cohomology of the nerve to singular cohomology (`Cech.familyComparison`), natural in maps
`f : X → Y` carrying `U i` into `V i` for families with the same index type
(`Cech.familyComparison_naturality`).
-/

noncomputable section

open CategoryTheory Limits Opposite Finset TopologicalSpace AbstractSimplicialComplex
open scoped Simplicial

namespace TopComb.Cech

section Nerve

variable {X : TopCat.{0}} {ι : Type} (U : ι → Opens X)

/-- The vertices of the nerve of a family of open sets: the indices of its nonempty members. -/
abbrev FamilyVertex := {i : ι // (U i : Set X).Nonempty}

/-- **The nerve of a family of open sets**: the vertices are the indices of the nonempty members,
the faces are the finite sets of them with a common point. -/
def familyNerve : AbstractSimplicialComplex (FamilyVertex U) :=
  AbstractSimplicialComplex.nerve (fun i => (U i.1 : Set X)) fun i => i.2

variable {U}

theorem mem_familyNerve {t : Finset (FamilyVertex U)} :
    t ∈ familyNerve U ↔ t.Nonempty ∧ (⋂ i ∈ t, (U i.1 : Set X)).Nonempty :=
  Iff.rfl

/-- The face of the nerve spanned by a finite set of indices whose members have a common point. -/
def familyFace (s : Finset ι) : Finset (FamilyVertex U) :=
  haveI := Classical.decPred fun i => (U i : Set X).Nonempty
  s.subtype fun i => (U i : Set X).Nonempty

theorem nonempty_of_mem {s : Finset ι} (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) {i : ι}
    (hi : i ∈ s) : (U i : Set X).Nonempty :=
  let ⟨x, hx⟩ := h
  ⟨x, Set.mem_iInter₂.mp hx i hi⟩

theorem nonempty_of_subset {s t : Finset ι} (h : (⋂ i ∈ s, (U i : Set X)).Nonempty)
    (hts : t ⊆ s) : (⋂ i ∈ t, (U i : Set X)).Nonempty :=
  let ⟨x, hx⟩ := h
  ⟨x, Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hx i (hts hi)⟩

theorem map_familyFace {s : Finset ι} (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) :
    (familyFace (U := U) s).map (Function.Embedding.subtype _) = s := by
  classical
  rw [familyFace, Finset.subtype_map, Finset.filter_true_of_mem fun i hi => nonempty_of_mem h hi]

theorem card_familyFace {s : Finset ι} (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) :
    #(familyFace (U := U) s) = #s := by
  conv_rhs => rw [← map_familyFace h]
  rw [Finset.card_map]

theorem familyFace_mem {s : Finset ι} (hs : s.Nonempty)
    (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) : familyFace (U := U) s ∈ familyNerve U := by
  refine ⟨Finset.card_pos.mp ((card_familyFace h).symm ▸ Finset.card_pos.mpr hs), ?_⟩
  obtain ⟨x, hx⟩ := h
  refine ⟨x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
  classical
  exact Set.mem_iInter₂.mp hx j.1 (Finset.mem_subtype.mp (by exact hj))

/-- The cell of the nerve spanned by a set of `p + 1` indices whose members have a common
point. -/
def familyCell {p : ℕ} (s : Finset ι) (hs : #s = p + 1) (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) :
    Smith.RelCell (familyNerve U) ⊥ p :=
  ⟨⟨⟨familyFace s, familyFace_mem (Finset.card_pos.mp (hs ▸ Nat.succ_pos p)) h⟩,
    (card_familyFace h).trans hs⟩, fun h => h⟩

theorem familyFace_erase [DecidableEq ι] [DecidableEq (FamilyVertex U)] {s : Finset ι}
    (i : FamilyVertex U) :
    familyFace (U := U) (s.erase i.1) = (familyFace s).erase i := by
  ext w
  simp only [familyFace, Finset.mem_subtype, Finset.mem_erase, ne_eq, Subtype.ext_iff]

theorem familyCell_val {p : ℕ} (s : Finset ι) (hs : #s = p + 1)
    (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) :
    (familyCell s hs h).cell.1.1 = familyFace s :=
  rfl

end Nerve

section Augmentation

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X)
  (R : Type) [CommRing R]

/-- **The ordered Čech double complex of singular chains** of a family of open sets, with
coefficients `R` (TauCeti's `TauCeti.cechDoubleComplex`). -/
abbrev familyDoubleComplex :
    HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  TauCeti.cechDoubleComplex U (ModuleCat.of R R)

/-- **The simplicial chains of the nerve** of a family of open sets. -/
abbrev familyChains : ChainComplex (ModuleCat.{0} R) ℕ :=
  Smith.relChainComplex (familyNerve U) ⊥ R

/-- The decidable equality of the vertices of the nerve is the one of their order (the subtype
`Cech.FamilyVertex U` also has the decidable equality of a subtype). -/
instance (priority := high) instDecidableEqFamilyVertex : DecidableEq (FamilyVertex U) :=
  fun a b => LinearOrder.toDecidableEq a b

variable {U}

omit [LinearOrder ι] in
/-- A singular `0`-simplex of `U_s` gives a common point of the members indexed by `s`. -/
theorem nonempty_iInter_of_simplex {s : Finset ι}
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋0⦌) :
    (⋂ i ∈ s, (U i : Set X)).Nonempty := by
  obtain ⟨y, hy⟩ := (TopCat.toSSetObjEquiv _ _ x) (Classical.arbitrary _)
  refine ⟨y, ?_⟩
  have : y ∈ ((s.inf U : Opens X) : Set X) := hy
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf] at this
  simpa using this

variable (U) in
/-- The augmentation of a summand of singular degree `0`: a point of `U_s` goes to the cell `s`. -/
def nerveAugmentationSummand {p : ℕ} (s : {s : Finset ι // #s = p + 1}) :
    ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s.1)).X 0 ⟶
      (familyChains U R).X p :=
  Cofan.IsColimit.desc (SSet.isColimitChainComplexXCofan _ _ 0) fun x =>
    ModuleCat.ofHom (Finsupp.lsingle (familyCell s.1 s.2 (nonempty_iInter_of_simplex x)))

variable (U) in
/-- The augmentation of the row `0` of the double complex onto the chains of the nerve, in degree
`p`. -/
def nerveAugmentationF (p : ℕ) :
    ((familyDoubleComplex U R).X p).X 0 ⟶ (familyChains U R).X p :=
  Cofan.IsColimit.desc (TauCeti.isColimitCechDoubleComplexXCofan U
    (ModuleCat.of R R) p 0) fun s => nerveAugmentationSummand U R s

/-- **The faces of a cell of the nerve** are the cells of the sets of indices with one index
deleted. -/
theorem familyCell_face {p : ℕ} (s : Finset ι) (hs : #s = p + 1 + 1)
    (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) (j : Fin (p + 2)) (hi : #(s.erase
      ((familyCell s hs h).cell.vertexEmbedding j).1) = p + 1)
    (h' : (⋂ i ∈ s.erase ((familyCell s hs h).cell.vertexEmbedding j).1,
      (U i : Set X)).Nonempty) :
    (⟨(familyCell s hs h).cell.face j, fun h => h⟩ : Smith.RelCell (familyNerve U) ⊥ p) =
      familyCell _ hi h' := by
  refine Smith.RelCell.ext (RealizationCell.ext ?_)
  rw [RealizationCell.face_val, familyCell_val]
  ext w
  simp only [familyCell_val, familyFace, Finset.mem_subtype, Finset.mem_erase, ne_eq,
    Subtype.ext_iff]

/-- The number of indices of `s` below the `j`-th vertex of the cell of `s` is `j`. -/
theorem card_filter_lt_familyCell {p : ℕ} (s : Finset ι) (hs : #s = p + 1)
    (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) (j : Fin (p + 1)) :
    #(s.filter (· < ((familyCell s hs h).cell.vertexEmbedding j).1)) = j := by
  have key : #((familyFace s : Finset (FamilyVertex U)).filter
      (· < (familyCell s hs h).cell.vertexEmbedding j)) = j := by
    have he : ⇑(familyCell s hs h).cell.vertexEmbedding =
        (familyFace s).orderEmbOfFin (familyCell s hs h).cell.2 :=
      Finset.orderEmbOfFin_unique _ (RealizationCell.vertexEmbedding_mem _)
        (RealizationCell.strictMono_vertexEmbedding _)
    rw [he]
    exact Finset.card_filter_lt_orderEmbOfFin (familyFace s) (familyCell s hs h).cell.2 j
  classical
  rw [← key, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨hk, hlt⟩
    exact ⟨⟨k, nonempty_of_mem h hk⟩, ⟨Finset.mem_subtype.mpr hk, hlt⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
    exact ⟨Finset.mem_subtype.mp hw, hlt⟩

@[reassoc (attr := simp)]
theorem ι_nerveAugmentationSummand {p : ℕ} (s : {s : Finset ι // #s = p + 1})
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.1.inf U))) _⦋0⦌) :
    SSet.ιChainComplex _ x ≫ nerveAugmentationSummand U R s =
      ModuleCat.ofHom (Finsupp.lsingle (familyCell s.1 s.2 (nonempty_iInter_of_simplex x))) :=
  Cofan.IsColimit.fac _ _ x

@[reassoc (attr := simp)]
theorem ι_nerveAugmentationF {p : ℕ} (s : {s : Finset ι // #s = p + 1}) :
    (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s).f 0 ≫
      nerveAugmentationF U R p = nerveAugmentationSummand U R s :=
  Cofan.IsColimit.fac (TauCeti.isColimitCechDoubleComplexXCofan U
    (ModuleCat.of R R) p 0) _ s

/-- The boundary of a cell of the nerve, as the alternating sum over the deleted indices. -/
theorem boundary_familyCell {p : ℕ} (s : Finset ι) (hs : #s = p + 1 + 1)
    (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) (r : R) :
    Smith.RelChain.boundary R p (Finsupp.single (familyCell s hs h) r) =
      ∑ i : s, ((-1 : ℤ) ^ #(s.filter (· < i.1))) •
        Finsupp.single (familyCell (p := p) (s.erase i.1)
          (by rw [Finset.card_erase_of_mem i.2, hs, Nat.add_sub_cancel])
          (nonempty_of_subset h (Finset.erase_subset _ _))) r := by
  classical
  rw [Smith.RelChain.boundary_single]
  set c := familyCell s hs h
  have hmem (j : Fin (p + 2)) : (c.cell.vertexEmbedding j).1 ∈ s :=
    Finset.mem_subtype.mp (c.cell.vertexEmbedding_mem j)
  let e : Fin (p + 2) → s := fun j => ⟨(c.cell.vertexEmbedding j).1, hmem j⟩
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨fun j k hjk => ?_, ?_⟩
    · have hv : (c.cell.vertexEmbedding j).1 = (c.cell.vertexEmbedding k).1 :=
        congrArg (fun x : s => (x : ι)) hjk
      exact c.cell.vertexEmbedding.injective (Subtype.ext hv)
    · rw [Fintype.card_fin, Fintype.card_coe, hs]
  refine Fintype.sum_bijective e he _ _ fun j => ?_
  rw [Smith.RelChain.proj_single_of_notMem (fun h => h),
    familyCell_face s hs h j (by rw [Finset.card_erase_of_mem (hmem j), hs, Nat.add_sub_cancel])
      (nonempty_of_subset h (Finset.erase_subset _ _))]
  simp only [e]
  rw [card_filter_lt_familyCell s hs h j, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

variable (U) in
/-- The summand of a singular `n`-simplex `x` of `U_s` in `Cₙ(U_s; R)`. -/
def cechι {s : Finset ι} {n : ℕ}
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋n⦌) :
    ModuleCat.of R R ⟶
      ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).X n :=
  SSet.ιChainComplex _ x

omit [LinearOrder ι] in
theorem cechι_hom_ext {s : Finset ι} {n : ℕ} {T : ModuleCat.{0} R}
    {f g : ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj
      (op s)).X n ⟶ T} (h : ∀ x, cechι U R x ≫ f = cechι U R x ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

omit [LinearOrder ι] in
@[reassoc (attr := simp)]
theorem cechι_map {s t : Finset ι} (hts : t ⊆ s)
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋0⦌) :
    cechι U R x ≫
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map ((Opens.toTopCat X).map
            (homOfLE (Finset.inf_mono hts)))).f 0 =
      cechι U R ((TopCat.toSSet.map ((Opens.toTopCat X).map
        (homOfLE (Finset.inf_mono hts)))).app _ x) :=
  SSet.ι_chainComplexMap_f _ _ _ _ x

@[reassoc (attr := simp)]
theorem cechι_nerveAugmentationSummand {p : ℕ} (s : Finset ι) (hs : #s = p + 1)
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋0⦌) :
    cechι U R x ≫ nerveAugmentationSummand U R ⟨s, hs⟩ =
      ModuleCat.ofHom (Finsupp.lsingle (familyCell s hs (nonempty_iInter_of_simplex x))) :=
  Cofan.IsColimit.fac _ _ x

@[reassoc (attr := simp)]
theorem cechι_nerveAugmentationSummand' {p : ℕ} (s : {s : Finset ι // #s = p + 1})
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.1.inf U))) _⦋0⦌) :
    cechι U R x ≫ nerveAugmentationSummand U R s =
      ModuleCat.ofHom (Finsupp.lsingle (familyCell s.1 s.2 (nonempty_iInter_of_simplex x))) :=
  Cofan.IsColimit.fac _ _ x

theorem nerveAugmentationF_comm (p : ℕ) :
    ((familyDoubleComplex U R).d (p + 1) p).f 0 ≫ nerveAugmentationF U R p =
      nerveAugmentationF U R (p + 1) ≫ (familyChains U R).d (p + 1) p := by
  refine TauCeti.cechDoubleComplex_X_X_hom_ext U (ModuleCat.of R R)
    (fun s => ?_)
  refine cechι_hom_ext (s := s.1) R (fun x => ?_)
  simp only [ι_nerveAugmentationF_assoc, TauCeti.cechDoubleComplexι_f_comp_d_f_assoc,
    Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc, ι_nerveAugmentationF]
  have key (i : s.1) := cechι_map_assoc (U := U) R (Finset.erase_subset i.1 s.1) x
    (nerveAugmentationSummand U R ⟨s.1.erase i, by rw [Finset.card_erase_of_mem i.2, s.2]; rfl⟩)
  simp only [key, cechι_nerveAugmentationSummand, cechι_nerveAugmentationSummand'_assoc]
  rw [Smith.relChainComplex_d]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  refine Eq.trans ?_ (boundary_familyCell (U := U) R s.1 s.2 (nonempty_iInter_of_simplex x) 1).symm
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

omit [LinearOrder ι] in
@[reassoc]
theorem cechι_d {s : Finset ι} {n : ℕ}
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋n + 1⦌) :
    cechι U R x ≫ ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cechι U R ((TopCat.toSSet.obj _).δ i x) :=
  SSet.ιChainComplex_d _ _ x

variable (U) in
/-- **The augmentation of the row `0` of the double complex onto the chains of the nerve**: a point
of `U_s` goes to the cell `s` (the row `0` of the double complex is the first term of its flip). -/
def nerveAugmentation : (familyDoubleComplex U R).flip.X 0 ⟶ familyChains U R where
  f p := nerveAugmentationF U R p
  comm' := by
    rintro _ p rfl
    exact (nerveAugmentationF_comm R p).symm

theorem d_comp_nerveAugmentationF (p : ℕ) :
    ((familyDoubleComplex U R).X p).d 1 0 ≫ nerveAugmentationF U R p = 0 := by
  refine TauCeti.cechDoubleComplex_X_X_hom_ext U (ModuleCat.of R R) (fun s => ?_)
  refine cechι_hom_ext (s := s.1) R (fun x => ?_)
  rw [comp_zero, comp_zero]
  have h := TauCeti.cechDoubleComplexι_f_comp_d_assoc U (ModuleCat.of R R) s 0
    (nerveAugmentationF U R p)
  rw [h, ← Category.assoc, cechι_d, Preadditive.sum_comp, Fin.sum_univ_two]
  simp only [Preadditive.zsmul_comp, ι_nerveAugmentationF, cechι_nerveAugmentationSummand']
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  exact (congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)).trans (add_neg_cancel _)

variable (U) in
/-- The augmentation of the row `0` vanishes on the vertical boundaries. -/
theorem flip_d_comp_nerveAugmentation :
    (familyDoubleComplex U R).flip.d 1 0 ≫ nerveAugmentation U R = 0 := by
  ext p : 1
  exact d_comp_nerveAugmentationF R p

variable (U) in
/-- **The augmentation of the Čech–singular double complex onto the chains of the nerve**: the
chain map `Tot C(U_•) → C(K(U))` which on a point of `U_s` in singular degree `0` is the cell `s`
and vanishes in positive singular degrees. -/
def familyAugmentation :
    (familyDoubleComplex U R).total (ComplexShape.down ℕ) ⟶ familyChains U R :=
  ((familyDoubleComplex U R).totalFlipIso (ComplexShape.down ℕ)).inv ≫
    (familyDoubleComplex U R).flip.totalAugmentation (nerveAugmentation U R)
      (flip_d_comp_nerveAugmentation U R)

variable (U)

/-- The point of a colimit cofan of projective objects is projective. -/
theorem projective_of_isColimit_cofan {C : Type*} [Category* C] {β : Type*} {f : β → C}
    {c : Cofan f} (hc : IsColimit c) [∀ b, Projective (f b)] : Projective c.pt where
  factors g e _ := ⟨Cofan.IsColimit.desc hc fun b => Projective.factorThru (c.inj b ≫ g) e,
    Cofan.IsColimit.hom_ext hc _ _ fun b => by simp⟩

omit [LinearOrder ι] in
/-- The singular chains of the intersections are projective. -/
theorem projective_cechSingularChains_X (q : ℕ) (s : Finset ι) :
    Projective (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).X q) :=
  SSet.projective_chainComplex_X_of_projective _ (ModuleCat.of R R) q

/-- The terms of the Čech double complex are projective. -/
theorem projective_familyDoubleComplex_X_X (p q : ℕ) :
    Projective (((familyDoubleComplex U R).X p).X q) :=
  have := projective_cechSingularChains_X U R q
  projective_of_isColimit_cofan (TauCeti.isColimitCechDoubleComplexXCofan U (ModuleCat.of R R) p q)

/-- The terms of the total complex of the Čech double complex are projective. -/
theorem projective_familyTotal_X (n : ℕ) :
    Projective (((familyDoubleComplex U R).total (ComplexShape.down ℕ)).X n) :=
  haveI (i : ℕ × ℕ) : Projective ((familyDoubleComplex U R).toGradedObject i) :=
    projective_familyDoubleComplex_X_X U R i.1 i.2
  projective_of_isColimit_cofan (GradedObject.isColimitCofanMapObj _ _ n)

omit [LinearOrder ι] in
/-- The singular chains of `X` are projective. -/
theorem projective_singular_X (n : ℕ) :
    Projective ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).obj X).X n) :=
  SSet.projective_chainComplex_X_of_projective _ (ModuleCat.of R R) n

/-- **The Čech–singular total complex of a covering computes singular cohomology**: for a
covering `U`, the augmentation onto the singular chains of `X` induces an isomorphism in the
cohomology of the cochains with values in any module (both complexes consist of projective
modules, and the augmentation is a quasi-isomorphism, `TauCeti.quasiIso_cechTotalAugmentation`). -/
theorem isIso_cohomologyMap_cechTotalAugmentation (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    IsIso (Smith.cohomologyMap (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) M n) := by
  have := TauCeti.quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hU
  have := projective_familyTotal_X U R
  have := projective_singular_X (X := X) R
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) R M
  exact (inferInstance : IsIso (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map
      (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)).op) n))

/-- On the row `0`, the augmentation onto the nerve chains is `Cech.nerveAugmentationF`. -/
@[reassoc]
theorem ιTotal_familyAugmentation_f_zero (p : ℕ) :
    (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p 0 p (add_zero p) ≫
      (familyAugmentation U R).f p = nerveAugmentationF U R p := by
  rw [familyAugmentation, HomologicalComplex.comp_f,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc]
  refine (Preadditive.zsmul_comp _ _ _).trans ?_
  erw [HomologicalComplex₂.ιTotal_totalAugmentation_f_zero]
  change (((-1 : ℤˣ) ^ (p * 0) : ℤˣ) : ℤ) • nerveAugmentationF U R p = _
  rw [mul_zero, pow_zero, Units.val_one, one_smul]

/-- The augmentation onto the nerve chains vanishes on the rows `q + 1`. -/
@[reassoc]
theorem ιTotal_familyAugmentation_f_succ (p q n : ℕ) (h : p + (q + 1) = n) :
    (familyDoubleComplex U R).ιTotal (ComplexShape.down ℕ) p (q + 1) n h ≫
      (familyAugmentation U R).f n = 0 := by
  rw [familyAugmentation, HomologicalComplex.comp_f,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_inv_assoc]
  refine (Preadditive.zsmul_comp _ _ _).trans ?_
  erw [HomologicalComplex₂.ιTotal_totalAugmentation_f_succ]
  exact zsmul_zero _

omit [LinearOrder ι] in
variable {U} in
/-- A map of intersections sends the summand of a singular `0`-simplex to the summand of its
image. -/
@[reassoc]
theorem cechι_map_of {Y : TopCat.{0}} {V : ι → Opens Y} {s t : Finset ι}
    (g : (Opens.toTopCat X).obj (s.inf U) ⟶ (Opens.toTopCat Y).obj (t.inf V))
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋0⦌) :
    cechι U R x ≫
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map g).f 0 =
      cechι V R ((TopCat.toSSet.map g).app _ x) :=
  SSet.ι_chainComplexMap_f _ _ _ _ x

variable {Y : TopCat.{0}} (V : ι → Opens Y) (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i))

/-- A map of families carrying `U i` into `V i` sends the faces of the nerve of `U` to faces of
the nerve of `V`. -/
theorem familyNerveMap_mem {t : Finset (FamilyVertex U)} (ht : t ∈ familyNerve U) :
    t.image (fun i => (⟨i.1, (i.2.image f).mono (Set.image_subset_iff.2 (hf i.1))⟩ :
      FamilyVertex V)) ∈ familyNerve V := by
  obtain ⟨hne, x, hx⟩ := ht
  refine ⟨hne.image _, f x, ?_⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hf i.1 (hx i hi)

/-- **The simplicial map of nerves induced by a map of families**. -/
def familyNerveMap : PreAbstractSimplicialComplex.SimplicialMap
    (familyNerve U).toPreAbstractSimplicialComplex (familyNerve V).toPreAbstractSimplicialComplex
    where
  toFun i := ⟨i.1, (i.2.image f).mono (Set.image_subset_iff.2 (hf i.1))⟩
  map_face' _ ht := familyNerveMap_mem U V f hf ht

omit [LinearOrder ι] in
include hf in
/-- A map of families carrying `U i` into `V i` carries `U_s` into `V_s`. -/
theorem mapsTo_inf (s : Finset ι) :
    Set.MapsTo f ((s.inf U : Opens X) : Set X) ((s.inf V : Opens Y) : Set Y) := by
  intro y hy
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf] at hy ⊢
  simp only [Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply] at hy ⊢
  exact fun i hi => hf i (hy i hi)

/-- The restriction `U_s → V_s` of `f`. -/
def infMap (s : Finset ι) :
    (Opens.toTopCat X).obj (s.inf U) ⟶ (Opens.toTopCat Y).obj (s.inf V) :=
  TopCat.ofHom ⟨fun y => ⟨f y.1, mapsTo_inf U V f hf s y.2⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The map of nerves is increasing. -/
theorem familyNerveMap_strictMono : StrictMono (familyNerveMap U V f hf) :=
  fun _ _ h => h

/-- **Naturality of the augmentation onto the nerve chains**: for a map `f` carrying `U i` into
`V i`, the map of the Čech–singular total complexes followed by the augmentation of `V` is the
augmentation of `U` followed by the chain map of the map of nerves. -/
theorem cechTotalMap_comp_familyAugmentation :
    TauCeti.cechTotalMap U V f hf (ModuleCat.of R R) ≫ familyAugmentation V R =
      familyAugmentation U R ≫
        Smith.relChainComplexMap R (familyNerveMap U V f hf) (fun _ h => h.elim) := by
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  rcases q with _ | q
  · obtain rfl : p = n := h
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, TauCeti.ιTotal_cechTotalMap_f_assoc,
      ιTotal_familyAugmentation_f_zero, ιTotal_familyAugmentation_f_zero_assoc]
    refine TauCeti.cechDoubleComplex_X_X_hom_ext U (ModuleCat.of R R) (fun s => ?_)
    refine cechι_hom_ext (s := s.1) R (fun x => ?_)
    have hι := congrArg (fun φ => φ.f 0)
      (TauCeti.ι_cechDoubleComplexMap_f U V f hf (ModuleCat.of R R) s)
    simp only [HomologicalComplex.comp_f] at hι
    rw [reassoc_of% hι, TauCeti.cechSingularChainsMap_app_eq U V f hf _ s.1 (infMap U V f hf s.1)
      (by ext; rfl)]
    rw [cechι_map_of_assoc, ι_nerveAugmentationF, cechι_nerveAugmentationSummand',
      ι_nerveAugmentationF_assoc, cechι_nerveAugmentationSummand'_assoc]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change _ = Smith.RelChain.map R (familyNerveMap U V f hf) (fun _ h => (h : False).elim) p
      (Finsupp.single (familyCell _ _ _) 1)
    rw [Smith.RelChain.map_single_of_strictMonoOn _ _ _
      ((familyNerveMap_strictMono U V f hf).strictMonoOn _),
      Smith.RelChain.proj_single_of_notMem (fun h => h)]
    refine congrArg (Finsupp.single · (1 : R)) ?_
    refine Smith.RelCell.ext (Subtype.ext (Subtype.ext ?_))
    rw [AbstractSimplicialComplex.RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    ext w
    simp only [familyCell_val, familyFace, Finset.mem_subtype, Finset.mem_image]
    exact ⟨fun hw => ⟨⟨w.1, nonempty_of_mem (nonempty_iInter_of_simplex x) hw⟩, hw, rfl⟩,
      fun ⟨a, ha, h⟩ => h ▸ ha⟩
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, TauCeti.ιTotal_cechTotalMap_f_assoc,
      ιTotal_familyAugmentation_f_succ, ιTotal_familyAugmentation_f_succ_assoc, comp_zero,
      zero_comp]

variable (M : ModuleCat.{0} R) (n : ℕ)

/-- **The comparison map of an open covering** given by a family `U` indexed by a linearly ordered
type: `Hⁿ(K(U); M) → Hⁿ(X; M)`, the map of the augmentation onto the nerve chains followed by the
inverse of the isomorphism induced by the augmentation onto the singular chains of `X`. -/
def familyComparison (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Smith.relCohomology (familyNerve U) ⊥ R M n ⟶
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).obj X).linearYonedaObj R M).homology n :=
  have := isIso_cohomologyMap_cechTotalAugmentation U R M n hU
  Smith.cohomologyMap (familyAugmentation U R) M n ≫
    inv (Smith.cohomologyMap (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) M n)

/-- **Naturality of the comparison map**: for a map `f : X → Y` carrying `U i` into `V i`, with
`U` and `V` coverings, the comparison maps intertwine the map of nerves and the singular cohomology
map of `f`. -/
theorem familyComparison_naturality (hU : ⋃ i, (U i : Set X) = Set.univ)
    (hV : ⋃ i, (V i : Set Y) = Set.univ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (familyNerveMap U V f hf)
        (fun _ h => (h : False).elim)) M n ≫ familyComparison U R M n hU =
      familyComparison V R M n hV ≫ Smith.cohomologyMap
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
          (ModuleCat.of R R)).map f) M n := by
  have := isIso_cohomologyMap_cechTotalAugmentation U R M n hU
  have := isIso_cohomologyMap_cechTotalAugmentation V R M n hV
  have h1 := congrArg (fun φ => Smith.cohomologyMap φ M n)
    (cechTotalMap_comp_familyAugmentation U R V f hf)
  have h2 := congrArg (fun φ => Smith.cohomologyMap φ M n)
    (TauCeti.cechTotalMap_comp_cechTotalAugmentation U V f hf (ModuleCat.of R R))
  simp only [Smith.cohomologyMap_comp] at h1 h2
  rw [familyComparison, familyComparison, ← Category.assoc, ← h1, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, reassoc_of% h2, IsIso.hom_inv_id, Category.comp_id]
end Augmentation

end TopComb.Cech
