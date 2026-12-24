module

public import TopComb.AdditiveInvariant.ProjectiveClasses.FreeComplexes

/-!
# The homology of a pair of `G`-spaces as a module over the group ring

For a pair `P = (X, A)` of `G`-spaces the integral homology groups `H_q(X, A; ℤ)` are modules over
the group ring (`GTopPair.homologyModule`). The underlying groups are naturally isomorphic to the
groups of the relative singular homology (`GTopPair.homologyModuleEquiv`), with the action of `g ∈
G` induced by the translation (`GTopPair.homologyModuleEquiv_smul`), and to those of the homology
theory `integralFixedPointHomology ⊥` (`GTopPair.theoryEquiv`). For a pointed map `f : X → Y` there
is the exact sequence of the mapping cone (`PointedGSpace.exact_reducedHomologyMap_coneIncl`,
`PointedGSpace.exists_cone_boundary`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GHomologyTheory

namespace TopComb

variable {G : Type} [Group G]

namespace PairAction

variable {P P' : TopPair.{0}} (σ : PairAction G P) (σ' : PairAction G P')

/-- The homology of the relative singular chains as a representation of `G`. -/
abbrev homologyRep (q : ℕ) : Rep ℤ G := (pairActionComplex σ ℤ).homology q

/-- The underlying module of the homology representation is the relative singular homology. -/
def homologyRepIso (q : ℕ) : (forget₂ (Rep ℤ G) (ModuleCat ℤ)).obj (σ.homologyRep q) ≅
    P.singularHomology (ModuleCat.of ℤ ℤ) q :=
  ((((pairActionComplex σ ℤ).sc q).mapHomologyIso (forget₂ (Rep ℤ G) (ModuleCat ℤ))).symm ≪≫
    HomologicalComplex.homologyMapIso (pairActionForgetIso σ ℤ) q)

variable {σ σ'}

theorem homologyRepIso_naturality (φ : P ⟶ P') (hφ : ∀ g, σ.toHom g ≫ φ = φ ≫ σ'.toHom g) (q : ℕ) :
    (forget₂ (Rep ℤ G) (ModuleCat ℤ)).map
        (HomologicalComplex.homologyMap (pairActionMap ℤ φ hφ) q) ≫ (σ'.homologyRepIso q).hom =
      (σ.homologyRepIso q).hom ≫ TopPair.singularHomologyMap φ (ModuleCat.of ℤ ℤ) q := by
  let V := forget₂ (Rep ℤ G) (ModuleCat ℤ)
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ q).map (pairActionMap ℤ φ hφ)) V
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (ShortComplex.homologyMap_comp _ _).symm.trans
    (Eq.trans ?_ (ShortComplex.homologyMap_comp
      ((HomologicalComplex.shortComplexFunctor _ _ q).map (pairActionForgetIso σ ℤ).hom)
      ((HomologicalComplex.shortComplexFunctor _ _ q).map
        (TopPair.singularChainComplexMap φ (ModuleCat.of ℤ ℤ)))))
  refine congrArg (fun φ ↦ ShortComplex.homologyMap φ) ?_
  ext x <;> rfl

theorem homologyRepIso_smul (g : G) (q : ℕ) (x : σ.homologyRep q) :
    (σ.homologyRepIso q).hom ((σ.homologyRep q).ρ g x) =
      TopPair.singularHomologyMap (σ.toHom g) (ModuleCat.of ℤ ℤ) q
        ((σ.homologyRepIso q).hom x) := by
  let V := forget₂ (Rep ℤ G) (ModuleCat ℤ)
  let α : V ⟶ V :=
    { app := fun M ↦ ModuleCat.ofHom (M.ρ g)
      naturality := fun M N f ↦ by
        ext x
        exact (LinearMap.congr_fun (f.hom.isIntertwining' g) x).symm }
  have h := NatTrans.app_homology α ((pairActionComplex σ ℤ).sc q)
  have h' : α.app (σ.homologyRep q) ≫ (σ.homologyRepIso q).hom = (σ.homologyRepIso q).hom ≫
      TopPair.singularHomologyMap (σ.toHom g) (ModuleCat.of ℤ ℤ) q := by
    refine (congrArg (· ≫ _) h).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
    refine (ShortComplex.homologyMap_comp _ _).symm.trans
      (Eq.trans ?_ (ShortComplex.homologyMap_comp
        ((HomologicalComplex.shortComplexFunctor _ _ q).map (pairActionForgetIso σ ℤ).hom)
        ((HomologicalComplex.shortComplexFunctor _ _ q).map
          (TopPair.singularChainComplexMap (σ.toHom g) (ModuleCat.of ℤ ℤ)))))
    refine congrArg (fun φ ↦ ShortComplex.homologyMap φ) ?_
    ext x <;> rfl
  exact ConcreteCategory.congr_hom h' x

end PairAction

namespace GTopPair

variable [TopologicalSpace G]

/-- **The homology `H_q(X, A; ℤ)` of a pair of `G`-spaces** as a module over the group ring. -/
def homologyModule (P : GTopPair.{0} G) (q : ℕ) : ModuleCat.{0} ℤ[G] :=
  Rep.toModuleMonoidAlgebra.obj ((spaceAction P).homologyRep q)

/-- The linear map of the homology modules induced by a map of pairs. -/
def homologyModuleMap {P P' : GTopPair.{0} G} (f : P ⟶ P') (q : ℕ) :
    homologyModule P q ⟶ homologyModule P' q :=
  let m : (spaceAction P).homologyRep q ⟶ (spaceAction P').homologyRep q :=
    HomologicalComplex.homologyMap (pairActionMap ℤ (spacePairMap f) (spaceAction_comm f)) q
  Rep.toModuleMonoidAlgebra.map m

/-- The group underlying the homology module is the relative singular homology group. -/
def homologyModuleEquiv (P : GTopPair.{0} G) (q : ℕ) :
    homologyModule P q ≃+
      ((spacePair P).singularHomology (ModuleCat.of ℤ ℤ) q : ModuleCat.{0} ℤ) :=
  ((spaceAction P).homologyRepIso q).toLinearEquiv.toAddEquiv

theorem homologyModuleEquiv_map {P P' : GTopPair.{0} G} (f : P ⟶ P') (q : ℕ)
    (x : homologyModule P q) : homologyModuleEquiv P' q (homologyModuleMap f q x) =
      TopPair.singularHomologyMap (spacePairMap f) (ModuleCat.of ℤ ℤ) q
        (homologyModuleEquiv P q x) :=
  ConcreteCategory.congr_hom (PairAction.homologyRepIso_naturality _ (spaceAction_comm f) q) x

theorem homologyModuleEquiv_smul (P : GTopPair.{0} G) (q : ℕ) (g : G) (x : homologyModule P q) :
    homologyModuleEquiv P q (MonoidAlgebra.of ℤ G g • x) =
      TopPair.singularHomologyMap ((spaceAction P).toHom g) (ModuleCat.of ℤ ℤ) q
        (homologyModuleEquiv P q x) := by
  refine Eq.trans (congrArg _ ?_) (PairAction.homologyRepIso_smul g q x)
  exact (Representation.asModuleEquiv_symm_map_rho ((spaceAction P).homologyRep q).ρ g x).symm

/-- The relative singular homology of the pair and the groups of the integral homology theory. -/
def singularTheoryIso (P : GTopPair.{0} G) (q : ℕ) :
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
        ((spacePair P).singularHomology (ModuleCat.of ℤ ℤ) q) ≅
      ((integralFixedPointHomology (⊥ : Subgroup G)).h q).obj P :=
  ((((spacePair P).singularChainComplex (ModuleCat.of ℤ ℤ)).sc q).mapHomologyIso
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).symm ≪≫
    HomologicalComplex.homologyMapIso (TopPair.singularChainComplexCompIso
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) (ModuleCat.of ℤ ℤ) (spacePair P)) q ≪≫
    TopPair.singularHomologyMapIso (AddCommGrpCat.of ℤ) (fixedPairIso P).symm q

theorem singularTheoryIso_naturality {P P' : GTopPair.{0} G} (f : P ⟶ P') (q : ℕ) :
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopPair.singularHomologyMap (spacePairMap f) (ModuleCat.of ℤ ℤ) q) ≫
          (singularTheoryIso P' q).hom =
      (singularTheoryIso P q).hom ≫ ((integralFixedPointHomology (⊥ : Subgroup G)).h q).map f := by
  let F : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _
  let C (P : GTopPair.{0} G) := (spacePair P).singularChainComplex (ModuleCat.of ℤ ℤ)
  let m := TopPair.singularChainComplexMap (spacePairMap f) (ModuleCat.of ℤ ℤ)
  have h₁ := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ q).map m) F
  have h₂ := congrArg (HomologicalComplex.homologyMap · q)
    (TopPair.singularChainComplexCompIso_naturality F (ModuleCat.of ℤ ℤ) (spacePairMap f))
  have h₃ : TopPair.singularHomologyMap (spacePairMap f) (AddCommGrpCat.of ℤ) q ≫
      TopPair.singularHomologyMap (fixedPairIso P').inv (AddCommGrpCat.of ℤ) q =
        TopPair.singularHomologyMap (fixedPairIso P).inv (AddCommGrpCat.of ℤ) q ≫
          ((integralFixedPointHomology (⊥ : Subgroup G)).h q).map f := by
    refine (TopPair.singularHomologyMap_comp _ _ _ _).symm.trans
      (Eq.trans ?_ (TopPair.singularHomologyMap_comp _ _ _ _))
    rfl
  have h₂' := (HomologicalComplex.homologyMap_comp _ _ q).symm.trans
    (h₂.trans (HomologicalComplex.homologyMap_comp _ _ q))
  let a (P : GTopPair.{0} G) := (((C P).sc q).mapHomologyIso F).inv
  let b (P : GTopPair.{0} G) := HomologicalComplex.homologyMap
    (TopPair.singularChainComplexCompIso F (ModuleCat.of ℤ ℤ) (spacePair P)).hom q
  let c (P : GTopPair.{0} G) :=
    TopPair.singularHomologyMap (fixedPairIso P).inv (AddCommGrpCat.of ℤ) q
  calc _ = (F.map (HomologicalComplex.homologyMap m q) ≫ a P') ≫ b P' ≫ c P' :=
        (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂').trans
    ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm

/-- The group underlying the homology module is the group of the integral homology theory. -/
def theoryEquiv (P : GTopPair.{0} G) (q : ℕ) :
    homologyModule P q ≃+ ((integralFixedPointHomology (⊥ : Subgroup G)).h q).obj P :=
  (homologyModuleEquiv P q).trans (singularTheoryIso P q).addCommGroupIsoToAddEquiv

theorem theoryEquiv_map {P P' : GTopPair.{0} G} (f : P ⟶ P') (q : ℕ) (x : homologyModule P q) :
    theoryEquiv P' q (homologyModuleMap f q x) =
      (integralFixedPointHomology (⊥ : Subgroup G)).map q f (theoryEquiv P q x) :=
  (congrArg (singularTheoryIso P' q).hom (homologyModuleEquiv_map f q x)).trans
    (ConcreteCategory.congr_hom (singularTheoryIso_naturality f q) (homologyModuleEquiv P q x))

end GTopPair

namespace PointedGSpace

open GTopPair

variable [TopologicalSpace G] {X Y : PointedGSpace.{0} G} [ContinuousSMul G X] [ContinuousSMul G Y]

/-- The map of pairs `(X, *) → (Y, *)` given by a pointed `G`-map. -/
def pointPairMap (f : X ⟶ Y) : (⟨X, ptSub X⟩ : GTopPair G) ⟶ ⟨Y, ptSub Y⟩ :=
  ⟨(PointedGSpace.map f).1, by rintro _ rfl; exact (PointedGSpace.map f).2⟩

/-- **The reduced homology `H̃_q(X; ℤ)`** of a pointed `G`-space as a module over the group ring. -/
def reducedHomology (X : PointedGSpace.{0} G) [ContinuousSMul G X] (q : ℕ) : ModuleCat.{0} ℤ[G] :=
  homologyModule (⟨X, ptSub X⟩ : GTopPair G) q

/-- The linear map of the reduced homology modules induced by a pointed `G`-map. -/
def reducedHomologyMap (f : X ⟶ Y) (q : ℕ) : reducedHomology X q →ₗ[ℤ[G]] reducedHomology Y q :=
  (homologyModuleMap (pointPairMap f) q).hom

section Theory

variable (h : GHomologyTheory.{0} G)

variable (f : X ⟶ Y) [ContinuousSMul G (cone f)]

/-- The inclusion of `Y` in the mapping cone, as a map of pairs into the image of `Y`. -/
def toConeBase (hpc : IsClosed ({X.pt} : Set X)) :
    (⟨Y, ptSub Y⟩ : GTopPair G) ⟶ within (coneBase f) (ptSub (cone f)) :=
  ⟨⟨⟨coneBaseHomeomorph hpc f, (coneBaseHomeomorph hpc f).continuous⟩,
    coneBaseHomeomorph_smul hpc f⟩, by rintro _ rfl; exact (PointedGSpace.map (coneIncl f)).2⟩

omit [ContinuousSMul G X] in
theorem bijective_map_toConeBase (hpc : IsClosed ({X.pt} : Set X)) (q : ℤ) :
    Bijective (h.map q (toConeBase f hpc)) := by
  let e := coneBaseHomeomorph hpc f
  have he : (e Y.pt).1 = (cone f).pt := (PointedGSpace.map (coneIncl f)).2
  let b : within (coneBase f) (ptSub (cone f)) ⟶ (⟨Y, ptSub Y⟩ : GTopPair G) :=
    ⟨⟨⟨e.symm, e.symm.continuous⟩, coneBaseHomeomorph_symm_smul hpc f⟩, fun z hz ↦
      e.symm_apply_eq.2 (Subtype.ext ((show z.1 = (cone f).pt from hz).trans he.symm))⟩
  exact h.bijective_map_of_inverse q _ b (fun x ↦ e.symm_apply_apply x)
    fun x ↦ e.apply_symm_apply x

omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y]
  [ContinuousSMul G (cone f)] in
theorem ptSub_le_coneBase : ptSub (cone f) ≤ coneBase f := by
  rintro _ rfl
  exact ⟨Y.pt, (PointedGSpace.map (coneIncl f)).2⟩

omit [ContinuousSMul G (cone f)] in
theorem bijective_map_of_isHomotopyEquivalence (hf : IsHomotopyEquivalence f) (q : ℤ) :
    Bijective (h.map q (pointPairMap f)) := by
  obtain ⟨g, ⟨K, hK⟩, ⟨L, hL⟩⟩ := hf
  refine h.bijective_map_of_gHomotopic q _ (pointPairMap g) ?_ ?_
  · exact ⟨⟨K, K.continuous⟩, K.apply_zero, K.apply_one, K.map_smul, by rintro t _ rfl; exact hK t⟩
  · exact ⟨⟨L, L.continuous⟩, L.apply_zero, L.apply_one, L.map_smul, by rintro t _ rfl; exact hL t⟩

theorem subsingleton_theory_cone_id (X : PointedGSpace.{0} G)
    [ContinuousSMul G (cone (𝟙 X))] (q : ℤ) :
    Subsingleton ((h.h q).obj (⟨cone (𝟙 X), ptSub (cone (𝟙 X))⟩ : GTopPair G)) := by
  obtain ⟨e, he⟩ := homotopyEquivalent_cone_id X
  have : Subsingleton ((h.h q).obj (⟨point.{0} G, ptSub (point.{0} G)⟩ : GTopPair G)) :=
    h.subsingleton_of_sub_eq_top _ (fun x ↦ Subsingleton.elim (α := point.{0} G) x _) q
  exact (bijective_map_of_isHomotopyEquivalence h e he q).2.subsingleton

/-- **The exact sequence of a mapping cone** for the reduced groups of a homology theory. -/
theorem exists_cone_exact [LocallyCompactSpace G]
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X))) (q : ℤ) :
    Function.Exact (h.map q (pointPairMap f)) (h.map q (pointPairMap (coneIncl f))) ∧
      ∃ d : (h.h (q + 1)).obj (⟨cone f, ptSub (cone f)⟩ : GTopPair G) →+
        (h.h q).obj (⟨X, ptSub X⟩ : GTopPair G),
          Function.Exact (h.map (q + 1) (pointPairMap (coneIncl f))) d ∧
            Function.Exact d (h.map q (pointPairMap f)) := by
  have : ContinuousSMul G (cone (𝟙 X)) := continuousSMul_cone _
  have hpc := isClosed_pt_of_isGCofibration hcof
  let tX := h.map q (toConeBase (𝟙 X) hpc)
  let tY (r : ℤ) := h.map r (toConeBase f hpc)
  have htX : Bijective tX := bijective_map_toConeBase h (𝟙 X) hpc q
  have htY (r : ℤ) : Bijective (tY r) := bijective_map_toConeBase h f hpc r
  let D₁ := h.tripleδ (ptSub (cone (𝟙 X))) (coneBase (𝟙 X)) q
  let D := h.tripleδ (ptSub (cone f)) (coneBase f) q
  let Φ := h.map (q + 1) (conePairMap f)
  have hΦ : Bijective Φ := bijective_map_conePairMap f hcof (q + 1)
  have hz (r : ℤ) := subsingleton_theory_cone_id h X r
  have hD₁ : Bijective D₁ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := (h.exact_proj_tripleδ (ptSub_le_coneBase (𝟙 X)) q x).1 hx
      rw [(hz (q + 1)).elim z 0, map_zero]
    · exact (h.exact_tripleδ_incl (ptSub_le_coneBase (𝟙 X)) q y).1 ((hz q).elim _ _)
  let ψ := (PointedGSpace.map (coneMap (𝟙 X) f (𝟙 X) f rfl))
  have hψ : ∀ z ∈ ptSub (cone (𝟙 X)), ψ.1 z ∈ ptSub (cone f) := by rintro _ rfl; exact ψ.2
  let W := h.map q (withinMap ψ.1 (conePairMap f).mapsTo fun z _ hz ↦ hψ z hz)
  have hW (x) : D (Φ x) = W (D₁ x) :=
    h.tripleδ_naturality ψ.1 hψ (conePairMap f).mapsTo q x
  have ht (x) : W (tX x) = tY q (h.map q (pointPairMap f) x) :=
    ((h.map_map q (toConeBase (𝟙 X) hpc) _ x).trans
      (h.map_map q (pointPairMap f) (toConeBase f hpc) x).symm)
  have hi (r : ℤ) (y) : h.map r (pointPairMap (coneIncl f)) y =
      h.map r (withinToPair (coneBase f) (ptSub (cone f))) (tY r y) :=
    (h.map_map r (toConeBase f hpc) (withinToPair (coneBase f) (ptSub (cone f))) y).symm
  have hex₁ := h.exact_tripleδ_incl (ptSub_le_coneBase f) q
  have hex₂ := h.exact_incl_proj (ptSub_le_coneBase f) (q + 1)
  have hex₃ := h.exact_proj_tripleδ (ptSub_le_coneBase f) q
  let eX := AddEquiv.ofBijective tX htX
  let eΦ := AddEquiv.ofBijective Φ hΦ
  refine ⟨fun y ↦ ?_, (eX.symm.toAddMonoidHom.comp D₁).comp (eΦ.symm.toAddMonoidHom.comp
    (h.map (q + 1) (changeSub (ptSub_le_coneBase f)))), fun z ↦ ?_, fun x ↦ ?_⟩
  · rw [hi, hex₁ (tY q y)]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := hΦ.2 v
      obtain ⟨x, hx⟩ := htX.2 (D₁ u)
      exact ⟨x, (htY q).1 (by rw [← ht, hx, ← hW]; exact hv)⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := hD₁.2 (tX x)
      exact ⟨Φ u, by rw [← ht, ← hu]; exact hW u⟩
  · have h0 : ((eX.symm.toAddMonoidHom.comp D₁).comp (eΦ.symm.toAddMonoidHom.comp
        (h.map (q + 1) (changeSub (ptSub_le_coneBase f))))) z = 0 ↔
          h.map (q + 1) (changeSub (ptSub_le_coneBase f)) z = 0 :=
      (map_eq_zero_iff eX.symm eX.symm.injective).trans ((map_eq_zero_iff D₁ hD₁.1).trans
        (map_eq_zero_iff eΦ.symm eΦ.symm.injective))
    rw [h0, hex₂ z]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨y, rfl⟩ := (htY (q + 1)).2 w
      exact ⟨y, hi _ y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hi _ y).symm⟩
  · obtain ⟨u, hu⟩ := hD₁.2 (tX x)
    have h0 : h.map q (pointPairMap f) x = 0 ↔ D (Φ u) = 0 := by
      rw [hW, hu, ht]
      exact (map_eq_zero_iff (tY q) (htY q).1).symm
    rw [h0, hex₃ (Φ u)]
    have h1 (z) : ((eX.symm.toAddMonoidHom.comp D₁).comp (eΦ.symm.toAddMonoidHom.comp
        (h.map (q + 1) (changeSub (ptSub_le_coneBase f))))) z = x ↔
          h.map (q + 1) (changeSub (ptSub_le_coneBase f)) z = Φ u := by
      refine (eX.symm_apply_eq).trans (Iff.trans ?_ (eΦ.symm_apply_eq (y := u)))
      exact ⟨fun h ↦ hD₁.1 (h.trans hu.symm), fun h ↦ (congrArg D₁ h).trans hu⟩
    exact exists_congr fun z ↦ (h1 z).symm

end Theory

/-! ### The reduced homology modules of a mapping cone -/

section Cone

variable (f : X ⟶ Y) [ContinuousSMul G (cone f)] [LocallyCompactSpace G]
  (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))

omit [ContinuousSMul G (cone f)] [LocallyCompactSpace G] in
theorem theoryEquiv_comp_reducedHomologyMap (q : ℕ) :
    ((integralFixedPointHomology ⊥).map q (pointPairMap f)).comp
        (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q).toAddMonoidHom =
      (theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) q).toAddMonoidHom.comp
        (reducedHomologyMap f q).toAddMonoidHom :=
  AddMonoidHom.ext fun x ↦ (theoryEquiv_map (pointPairMap f) q x).symm

include hcof in
/-- Exactness of `H̃_q(X) → H̃_q(Y) → H̃_q(C(f))`. -/
theorem exact_reducedHomologyMap_coneIncl (q : ℕ) :
    Function.Exact (reducedHomologyMap f q) (reducedHomologyMap (coneIncl f) q) :=
  (Function.Exact.iff_of_ladder_addEquiv (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q)
    (theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) q)
    (theoryEquiv (⟨cone f, ptSub (cone f)⟩ : GTopPair G) q)
    (f₁₂ := (reducedHomologyMap f q).toAddMonoidHom)
    (f₂₃ := (reducedHomologyMap (coneIncl f) q).toAddMonoidHom)
    (theoryEquiv_comp_reducedHomologyMap f q)
      (theoryEquiv_comp_reducedHomologyMap (coneIncl f) q)).1
        (exists_cone_exact (integralFixedPointHomology ⊥) f hcof q).1

include hcof in
/-- The boundary homomorphism of the exact sequence of a mapping cone. -/
theorem exists_cone_boundary (q : ℕ) :
    ∃ d : reducedHomology (cone f) (q + 1) →+ reducedHomology X q,
      Function.Exact (reducedHomologyMap (coneIncl f) (q + 1)) d ∧
        Function.Exact d (reducedHomologyMap f q) := by
  obtain ⟨d, h₁, h₂⟩ := (exists_cone_exact (integralFixedPointHomology ⊥) f hcof q).2
  let eX := theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q
  let eC := theoryEquiv (⟨cone f, ptSub (cone f)⟩ : GTopPair G) (q + 1)
  let d' : reducedHomology (cone f) (q + 1) →+ reducedHomology X q :=
    (eX.symm.toAddMonoidHom.comp d).comp eC.toAddMonoidHom
  have hd : d.comp eC.toAddMonoidHom = eX.toAddMonoidHom.comp d' :=
    AddMonoidHom.ext fun x ↦ (eX.apply_symm_apply _).symm
  exact ⟨d', (Function.Exact.iff_of_ladder_addEquiv
    (theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) (q + 1)) eC eX
    (f₁₂ := (reducedHomologyMap (coneIncl f) (q + 1)).toAddMonoidHom) (f₂₃ := d')
      (theoryEquiv_comp_reducedHomologyMap (coneIncl f) (q + 1)) hd).1 h₁,
    (Function.Exact.iff_of_ladder_addEquiv eC eX (theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) q)
      (f₁₂ := d')
      (f₂₃ := (reducedHomologyMap f q).toAddMonoidHom) hd
        (theoryEquiv_comp_reducedHomologyMap f q)).1 h₂⟩

include hcof in
/-- If `f_* : H̃_q(X) → H̃_q(Y)` is injective, then `H̃_{q+1}(Y) → H̃_{q+1}(C(f))` is surjective. -/
theorem surjective_reducedHomologyMap_coneIncl (q : ℕ)
    (hf : Injective (reducedHomologyMap f q)) :
    Surjective (reducedHomologyMap (coneIncl f) (q + 1)) := by
  obtain ⟨d, h₁, h₂⟩ := exists_cone_boundary f hcof q
  exact fun z ↦ (h₁ z).1 (hf ((h₂.apply_apply_eq_zero z).trans (map_zero _).symm))

include hcof in
theorem surjective_reducedHomologyMap_coneIncl_zero :
    Surjective (reducedHomologyMap (coneIncl f) 0) := by
  obtain ⟨d, h₁, -⟩ := (exists_cone_exact (integralFixedPointHomology ⊥) f hcof (-1)).2
  have : Subsingleton (((integralFixedPointHomology (⊥ : Subgroup G)).h (-1)).obj
      (⟨X, ptSub X⟩ : GTopPair G)) := inferInstanceAs (Subsingleton PUnit)
  intro z
  obtain ⟨y, hy⟩ := (h₁ (theoryEquiv (⟨cone f, ptSub (cone f)⟩ : GTopPair G) 0 z)).1
    (Subsingleton.elim _ _)
  obtain ⟨y, rfl⟩ := (theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) 0).surjective y
  exact ⟨y, (theoryEquiv (⟨cone f, ptSub (cone f)⟩ : GTopPair G) 0).injective
    ((theoryEquiv_map (pointPairMap (coneIncl f)) 0 y).trans hy)⟩

include hcof in
/-- The reduced homology of the mapping cone vanishes in degree `q + 1` if `f_*` is surjective in
degree `q + 1` and injective in degree `q`. -/
theorem subsingleton_reducedHomology_cone (q : ℕ)
    (hs : Surjective (reducedHomologyMap f (q + 1))) (hi : Injective (reducedHomologyMap f q)) :
    Subsingleton (reducedHomology (cone f) (q + 1)) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨y, rfl⟩ := surjective_reducedHomologyMap_coneIncl f hcof q hi z
  exact (exact_reducedHomologyMap_coneIncl f hcof (q + 1) y).2 (hs y)

end Cone

theorem bijective_reducedHomologyMap {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) (q : ℕ) :
    Bijective (reducedHomologyMap f q) := by
  have h := bijective_map_of_isHomotopyEquivalence (integralFixedPointHomology ⊥) f hf q
  refine (Bijective.of_comp_iff' (theoryEquiv (⟨Y, ptSub Y⟩ : GTopPair G) q).bijective _).1 ?_
  exact (congrArg (fun k : _ →+ _ ↦ Bijective k) (theoryEquiv_comp_reducedHomologyMap f q)).mp
    (h.comp (theoryEquiv (⟨X, ptSub X⟩ : GTopPair G) q).bijective)

theorem reducedHomologyMap_comp {Z : PointedGSpace.{0} G} [ContinuousSMul G Z] (f : X ⟶ Y)
    (g : Y ⟶ Z) (q : ℕ) (x : reducedHomology X q) :
    reducedHomologyMap (f ≫ g) q x = reducedHomologyMap g q (reducedHomologyMap f q x) := by
  refine (theoryEquiv (⟨Z, ptSub Z⟩ : GTopPair G) q).injective ?_
  refine (theoryEquiv_map (pointPairMap (f ≫ g)) q x).trans (Eq.trans ?_
    (theoryEquiv_map (pointPairMap g) q _).symm)
  refine Eq.trans ?_ (congrArg _ (theoryEquiv_map (pointPairMap f) q x).symm)
  exact (GHomologyTheory.map_map _ q (pointPairMap f) (pointPairMap g) _).symm

end PointedGSpace

end TopComb
