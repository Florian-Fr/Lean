module

public import TopComb.Cech.SingularComparison
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
public import TauCeti.Algebra.Homology.ShortComplex.Colimit

@[expose] public section

/-!
# Čech and singular cohomology: families with acyclic intersections

For a family `U` of open sets of `X` covering `X` whose nonempty finite intersections are acyclic
(the augmentation `C(U_s; R) → R` is a quasi-isomorphism, for example when `U_s` is contractible),
the augmentation of the Čech–singular double complex onto the chains of the nerve is a
quasi-isomorphism (`Cech.quasiIso_familyAugmentation`), and the comparison map
`Hⁿ(K(U); M) → Hⁿ(X; M)` is an isomorphism (`Cech.isIso_familyComparison`; Leray's theorem for
singular cohomology).

The proof applies `HomologicalComplex₂.quasiIso_totalAugmentation_of_rows` to the flipped double
complex: its column `p` is the sum over the sets `s` of `p + 1` indices of the singular chains of
`U_s`, and homology commutes with sums of modules.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Finset HomologicalComplex Simplicial

namespace TopComb.Cech

section Column

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (R : Type) [CommRing R]

/-- **The augmentation of the column `p`** of the Čech–singular double complex onto the
`p`-chains of the nerve, placed in degree `0`. -/
def columnAugmentation (p : ℕ) :
    (familyDoubleComplex U R).X p ⟶
      (ChainComplex.single₀ (ModuleCat.{0} R)).obj ((familyChains U R).X p) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨nerveAugmentationF U R p, d_comp_nerveAugmentationF R p⟩

@[simp]
theorem columnAugmentation_f_zero (p : ℕ) :
    (columnAugmentation U R p).f 0 = nerveAugmentationF U R p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

variable {U}

/-- On the summand of a set `s` of indices with `U_s` nonempty, the augmentation of a column is
the augmentation of the singular chains of `U_s` followed by the cell `s`. -/
theorem ι_columnAugmentation {p : ℕ} (s : {s : Finset ι // #s = p + 1})
    (h : (⋂ i ∈ s.1, (U i : Set X)).Nonempty) :
    TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s ≫ columnAugmentation U R p =
      TauCeti.singularChainsAugmentation R ((Opens.toTopCat X).obj (s.1.inf U)) ≫
        (ChainComplex.single₀ (ModuleCat.{0} R)).map
          (ModuleCat.ofHom (Finsupp.lsingle (familyCell s.1 s.2 h))) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  erw [columnAugmentation_f_zero, ι_nerveAugmentationF, TauCeti.singularChainsAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero]
  refine cechι_hom_ext (s := s.1) R (fun x => ?_)
  rw [cechι_nerveAugmentationSummand']
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change Finsupp.single _ (1 : R) =
    Finsupp.single _ (TauCeti.singularAugment R _ (TauCeti.simplexChain x 1))
  rw [TauCeti.singularAugment_simplexChain]

end Column

section Homology

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {R : Type} [CommRing R]

/-- A singular simplex of `U_s` gives a common point of the members indexed by `s`. -/
theorem nonempty_iInter_of_simplex' {s : Finset ι} {q : ℕ}
    (x : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))) _⦋q⦌) :
    (⋂ i ∈ s, (U i : Set X)).Nonempty := by
  obtain ⟨y, hy⟩ := (TopCat.toSSetObjEquiv _ _ x) (Classical.arbitrary _)
  refine ⟨y, ?_⟩
  have : y ∈ ((s.inf U : Opens X) : Set X) := hy
  rw [Opens.coe_finset_inf, Finset.inf_eq_iInf] at this
  simpa using this

variable (R) in
/-- The singular chains of an empty intersection vanish. -/
theorem isZero_cechSingularChains_X {s : Finset ι} (h : ¬(⋂ i ∈ s, (U i : Set X)).Nonempty)
    (q : ℕ) : IsZero (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).X q) :=
  (IsZero.iff_id_eq_zero _).2 (cechι_hom_ext (s := s) R fun x =>
    absurd (nonempty_iInter_of_simplex' x) h)

variable (R) in
/-- The singular homology of an empty intersection vanishes. -/
theorem isZero_cechSingularChains_homology {s : Finset ι}
    (h : ¬(⋂ i ∈ s, (U i : Set X)).Nonempty) (q : ℕ) :
    IsZero (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).homology q) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_cechSingularChains_X R h q)

/-- **A map between the points of two colimit cofans** compatible with the injections is an
isomorphism. -/
theorem isIso_of_isColimit_cofan {C : Type*} [Category* C] {β : Type*} {f : β → C}
    {c₁ c₂ : Cofan f} (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) (φ : c₁.pt ⟶ c₂.pt)
    (hφ : ∀ b, c₁.inj b ≫ φ = c₂.inj b) : IsIso φ := by
  have : φ = (h₁.coconePointUniqueUpToIso h₂).hom :=
    Cofan.IsColimit.hom_ext h₁ _ _ fun b =>
      (hφ b).trans (h₁.comp_coconePointUniqueUpToIso_hom h₂ ⟨b⟩).symm
  rw [this]
  infer_instance

/-- A cofan of zero objects with a zero point is a colimit. -/
def isColimitCofanOfIsZero {C : Type*} [Category* C] [HasZeroMorphisms C] {β : Type*}
    {f : β → C} (c : Cofan f) (hf : ∀ b, IsZero (f b)) (hc : IsZero c.pt) : IsColimit c :=
  Cofan.IsColimit.mk c (fun _ => 0) (fun _ b => (hf b).eq_of_src _ _)
    (fun _ _ _ => hc.eq_of_src _ _)

end Homology

section Cells

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X}

/-- The set of indices of a cell of the nerve. -/
def cellIndex {p : ℕ} (c : Smith.RelCell (familyNerve U) ⊥ p) : {s : Finset ι // #s = p + 1} :=
  ⟨c.cell.1.1.map (Function.Embedding.subtype _), (Finset.card_map _).trans c.cell.2⟩

theorem nonempty_cellIndex {p : ℕ} (c : Smith.RelCell (familyNerve U) ⊥ p) :
    (⋂ i ∈ (cellIndex c).1, (U i : Set X)).Nonempty := by
  obtain ⟨x, hx⟩ := c.cell.1.2.2
  refine ⟨x, Set.mem_iInter₂.2 fun i hi => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hi
  exact Set.mem_iInter₂.1 hx w hw

theorem familyFace_map_subtype (t : Finset (FamilyVertex U)) :
    familyFace (U := U) (t.map (Function.Embedding.subtype _)) = t := by
  classical
  ext w
  simp only [familyFace, Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨a, ha, e⟩ => (Subtype.ext e : a = w) ▸ ha, fun hw => ⟨w, hw, rfl⟩⟩

theorem familyCell_cellIndex {p : ℕ} (c : Smith.RelCell (familyNerve U) ⊥ p) :
    familyCell (cellIndex c).1 (cellIndex c).2 (nonempty_cellIndex c) = c :=
  Smith.RelCell.ext (Subtype.ext (Subtype.ext (familyFace_map_subtype c.cell.1.1)))

theorem cellIndex_familyCell {p : ℕ} (s : Finset ι) (hs : #s = p + 1)
    (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) :
    cellIndex (familyCell s hs h) = ⟨s, hs⟩ :=
  Subtype.ext (map_familyFace h)

end Cells

section Leray

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (R : Type) [CommRing R]

/-- **A family with acyclic intersections**: for every nonempty finite set `s` of indices with
`U_s = ⋂_{i ∈ s} U_i` nonempty, the augmentation `C(U_s; R) → R` of the singular chains is a
quasi-isomorphism (`U_s` has the singular homology of a point). -/
def HasAcyclicIntersections : Prop :=
  ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, (U i : Set X)).Nonempty →
    QuasiIso (TauCeti.singularChainsAugmentation R ((Opens.toTopCat X).obj (s.inf U)))

omit [LinearOrder ι] in
/-- Families of open sets with contractible nonempty finite intersections have acyclic
intersections. -/
theorem hasAcyclicIntersections_of_contractible
    (hU : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, (U i : Set X)).Nonempty →
      ContractibleSpace ((Opens.toTopCat X).obj (s.inf U))) :
    HasAcyclicIntersections U R := fun s hs h =>
  haveI := hU s hs h
  TauCeti.quasiIso_singularChainsAugmentation R _

variable {U R}

/-- The augmentation identifies `H₀(U_s; R)` with `R` for a family with acyclic intersections. -/
def intersectionHomologyIso (hU : HasAcyclicIntersections U R) (s : Finset ι)
    (hs : s.Nonempty) (h : (⋂ i ∈ s, (U i : Set X)).Nonempty) :
    ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).homology 0 ≅
      ModuleCat.of R R :=
  haveI := hU s hs h
  asIso (homologyMap (TauCeti.singularChainsAugmentation R ((Opens.toTopCat X).obj (s.inf U)))
    0) ≪≫ singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (ModuleCat.of R R)

variable (U R) in
/-- The map `H₀(U_s; R) → Cₚ(K(U); R)` induced by the augmentation of a column. -/
def columnLeg (p : ℕ) (s : {s : Finset ι // #s = p + 1}) :
    ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s.1)).homology 0 ⟶
      (familyChains U R).X p :=
  homologyMap (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s ≫ columnAugmentation U R p) 0 ≫
    (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 ((familyChains U R).X p)).hom

theorem columnLeg_eq (hU : HasAcyclicIntersections U R) {p : ℕ} (s : {s : Finset ι // #s = p + 1})
    (hs : s.1.Nonempty) (h : (⋂ i ∈ s.1, (U i : Set X)).Nonempty) :
    columnLeg U R p s = (intersectionHomologyIso hU s.1 hs h).hom ≫
      ModuleCat.ofHom (Finsupp.lsingle (familyCell s.1 s.2 h)) := by
  rw [columnLeg, ι_columnAugmentation R s h]
  erw [homologyMap_comp, Category.assoc, singleObjHomologySelfIso_hom_naturality]
  rfl

omit [LinearOrder ι] in
theorem nonempty_of_card {p : ℕ} (s : {s : Finset ι // #s = p + 1}) : s.1.Nonempty :=
  Finset.card_pos.1 (by rw [s.2]; exact Nat.succ_pos p)

/-- The value of the inverse of a column leg on a cell. -/
def cellValue (hU : HasAcyclicIntersections U R) {p : ℕ}
    (T : Cofan fun s : {s : Finset ι // #s = p + 1} =>
      ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s.1)).homology 0)
    (c : Smith.RelCell (familyNerve U) ⊥ p) : T.pt :=
  ((intersectionHomologyIso hU (cellIndex c).1 (nonempty_of_card _) (nonempty_cellIndex c)).inv ≫
    T.inj (cellIndex c)).hom 1

omit [LinearOrder ι] in
theorem cellValue_congr (hU : HasAcyclicIntersections U R) {p : ℕ}
    (T : Cofan fun s : {s : Finset ι // #s = p + 1} =>
      ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s.1)).homology 0)
    {s t : {s : Finset ι // #s = p + 1}} (e : s = t) (hs : s.1.Nonempty) (ht : t.1.Nonempty)
    (h : (⋂ i ∈ s.1, (U i : Set X)).Nonempty) (h' : (⋂ i ∈ t.1, (U i : Set X)).Nonempty) :
    ((intersectionHomologyIso hU s.1 hs h).inv ≫ T.inj s).hom 1 =
      ((intersectionHomologyIso hU t.1 ht h').inv ≫ T.inj t).hom 1 := by
  subst e
  rfl

/-- **The chains of the nerve are the sum of the `H₀(U_s; R)`**: for a family with acyclic
intersections, the column legs exhibit `Cₚ(K(U); R)` as the coproduct of the `H₀(U_s; R)` over
the sets `s` of `p + 1` indices. -/
def isColimitColumnLeg (hU : HasAcyclicIntersections U R) (p : ℕ) :
    IsColimit (Cofan.mk ((familyChains U R).X p) (columnLeg U R p)) :=
  Cofan.IsColimit.mk _
    (fun T => ModuleCat.ofHom (Finsupp.linearCombination R (cellValue hU T)))
    (fun T s => by
      by_cases h : (⋂ i ∈ s.1, (U i : Set X)).Nonempty
      · change columnLeg U R p s ≫ _ = _
        rw [columnLeg_eq hU s (nonempty_of_card s) h]
        refine (Category.assoc _ _ _).trans ((Iso.eq_inv_comp _).1 ?_)
        refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
        change Finsupp.linearCombination R (cellValue hU T) (Finsupp.single _ 1) = _
        rw [Finsupp.linearCombination_single, one_smul, cellValue]
        exact cellValue_congr hU T (cellIndex_familyCell s.1 s.2 h) _ _ _ _
      · exact (isZero_cechSingularChains_homology R h 0).eq_of_src _ _)
    (fun T m hm => by
      refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_)
      have e := hm (cellIndex c)
      change columnLeg U R p _ ≫ m = _ at e
      rw [columnLeg_eq hU _ (nonempty_of_card _) (nonempty_cellIndex c)] at e
      change m.hom (Finsupp.single c 1) =
        Finsupp.linearCombination R (cellValue hU T) (Finsupp.single c 1)
      rw [Finsupp.linearCombination_single, one_smul, cellValue, ← e]
      conv_lhs => rw [← familyCell_cellIndex c]
      have k := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (intersectionHomologyIso hU
        (cellIndex c).1 (nonempty_of_card _) (nonempty_cellIndex c)).inv_hom_id) 1
      exact (congrArg (fun x => m.hom (Finsupp.single (familyCell (cellIndex c).1 (cellIndex c).2
        (nonempty_cellIndex c)) x)) k).symm)

/-- **The augmentation of a column is a quasi-isomorphism** for a family with acyclic
intersections: in homology it is the sum over `s` of `H_*(U_s; R) → R` followed by the cell `s`.
-/
theorem isIso_homologyMap_columnAugmentation (hU : HasAcyclicIntersections U R) (p q : ℕ) :
    IsIso (homologyMap (columnAugmentation U R p) q) := by
  have hc₁ := isColimitCofanMkObjOfIsColimit
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q) _ _
    (TauCeti.isColimitCechDoubleComplexCofan U (ModuleCat.of R R) p)
  refine isIso_of_isColimit_cofan hc₁ (c₂ := Cofan.mk _ fun s =>
    homologyMap (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) s ≫ columnAugmentation U R p) q)
    ?_ _ fun s => (homologyMap_comp _ _ _).symm
  cases q with
  | zero =>
    exact IsColimit.ofIsoColimit (isColimitColumnLeg hU p)
      (Cofan.ext (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).symm fun _ =>
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
          (Category.comp_id _)))
  | succ n =>
    refine isColimitCofanOfIsZero _ (fun s => ?_)
      (isZero_single_obj_homology _ _ _ (n + 1) (by simp))
    by_cases h : (⋂ i ∈ s.1, (U i : Set X)).Nonempty
    · have := hU s.1 (nonempty_of_card s) h
      exact (isZero_single_obj_homology _ _ _ (n + 1) (by simp)).of_iso
        (asIso (homologyMap (TauCeti.singularChainsAugmentation R
          ((Opens.toTopCat X).obj (s.1.inf U))) (n + 1)))
    · exact isZero_cechSingularChains_homology R h _

theorem quasiIso_columnAugmentation (hU : HasAcyclicIntersections U R) (p : ℕ) :
    QuasiIso (columnAugmentation U R p) :=
  (quasiIso_iff _).2 fun q => (quasiIsoAt_iff_isIso_homologyMap _ _).2
    (isIso_homologyMap_columnAugmentation hU p q)

variable (U R) in
/-- The augmentation of the row `0` of the double complex, as a map of the flipped double complex
to the chains of the nerve in degree `0`. -/
def nerveAugmentationHom :
    (familyDoubleComplex U R).flip ⟶
      (ChainComplex.single₀ (ChainComplex (ModuleCat.{0} R) ℕ)).obj (familyChains U R) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨nerveAugmentation U R, flip_d_comp_nerveAugmentation U R⟩

variable (U R) in
/-- The column `p` of the double complex, read off its flip. -/
def flipEvalIso (p : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapHomologicalComplex
      _).obj (familyDoubleComplex U R).flip ≅ (familyDoubleComplex U R).X p :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm

theorem map_nerveAugmentationHom (p : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapHomologicalComplex
      _).map (nerveAugmentationHom U R) ≫
      ((HomologicalComplex.singleMapHomologicalComplex
        (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) p)
          (ComplexShape.down ℕ) 0).hom.app (familyChains U R)) =
      (flipEvalIso U R p).hom ≫ columnAugmentation U R p := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    singleMapHomologicalComplex_hom_app_self]
  simp only [nerveAugmentationHom, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  simp only [singleObjXSelf, singleObjXIsoOfEq, flipEvalIso, nerveAugmentation, eqToIso.hom,
    eqToIso.inv, HomologicalComplex.eqToHom_f, eqToHom_trans, columnAugmentation_f_zero, eval_map]
  rfl

/-- **The rows of the augmented flipped double complex are quasi-isomorphisms** for a family
with acyclic intersections. -/
theorem quasiIso_map_nerveAugmentationHom (hU : HasAcyclicIntersections U R) (p : ℕ) :
    QuasiIso (((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ)
      p).mapHomologicalComplex _).map (nerveAugmentationHom U R)) := by
  have := quasiIso_columnAugmentation hU p
  rw [← quasiIso_iff_comp_right _ ((HomologicalComplex.singleMapHomologicalComplex
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) p)
      (ComplexShape.down ℕ) 0).hom.app (familyChains U R)), map_nerveAugmentationHom]
  infer_instance

theorem totalAugmentation_congr {K : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ)} {E : ChainComplex (ModuleCat.{0} R) ℕ} {ε ε' : K.X 0 ⟶ E}
    (h : ε = ε') (hε : K.d 1 0 ≫ ε = 0) (hε' : K.d 1 0 ≫ ε' = 0) :
    K.totalAugmentation ε hε = K.totalAugmentation ε' hε' := by
  subst h
  rfl

/-- **Leray's theorem, on chains**: for a family with acyclic intersections, the augmentation of
the Čech–singular double complex onto the chains of the nerve is a quasi-isomorphism. -/
theorem quasiIso_familyAugmentation (hU : HasAcyclicIntersections U R) :
    QuasiIso (familyAugmentation U R) := by
  have h := HomologicalComplex₂.quasiIso_totalAugmentation_of_rows (nerveAugmentationHom U R)
    (quasiIso_map_nerveAugmentationHom hU)
  rw [totalAugmentation_congr (by simp [nerveAugmentationHom]) _
    (flip_d_comp_nerveAugmentation U R)] at h
  rw [familyAugmentation]
  infer_instance

/-- **Leray's theorem for singular cohomology**: for a family `U` of open sets covering `X` whose
nonempty finite intersections are acyclic, the comparison map `Hⁿ(K(U); M) → Hⁿ(X; M)` from the
cohomology of the nerve to singular cohomology is an isomorphism. -/
theorem isIso_familyComparison (hU : HasAcyclicIntersections U R) (M : ModuleCat.{0} R) (n : ℕ)
    (hcov : ⋃ i, (U i : Set X) = Set.univ) :
    IsIso (familyComparison U R M n hcov) := by
  have := quasiIso_familyAugmentation hU
  have := projective_familyTotal_X U R
  have : ∀ n, Projective ((familyChains U R).X n) := fun n =>
    ModuleCat.projective_of_free (M := ModuleCat.of R (Smith.RelChain (familyNerve U) ⊥ R n))
      Finsupp.basisSingleOne
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective (familyAugmentation U R) R M
  have : IsIso (Smith.cohomologyMap (familyAugmentation U R) M n) :=
    (inferInstance : IsIso (HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor R M).map (familyAugmentation U R).op) n))
  have := isIso_cohomologyMap_cechTotalAugmentation U R M n hcov
  rw [familyComparison]
  infer_instance

end Leray

end TopComb.Cech
