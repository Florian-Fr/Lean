module

public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopyTheory
public import TopComb.EquivariantHomotopy.StablePairs.PairTheory
public import TopComb.EquivariantHomotopy.StableTheories.StemAction
public import TopComb.EquivariantHomotopy.StableTheoryLie.FiniteComparison
public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces
public import TopComb.EquivariantHomotopy.StableTheoryLie.PairTheory
public import TopComb.EquivariantHomotopy.StableTheoryLie.StableExtension

/-!
# Stable homotopy over a class of representations for finite groups

For a finite group `G` the constructions over a class of representations are compared with the
constructions which use all complex representations.

* `TopComb.stableHomotopyTheoryOverTopEquiv`, `TopComb.stableCohomotopyTheoryOverTopEquiv`: the
  groups of stable equivariant homotopy and cohomotopy over the class of all representations are the
  groups of `TopComb.stableHomotopyTheory` and `TopComb.stableCohomotopyTheory`, naturally;
* `TopComb.stableHomotopyPairsFiniteEquiv`: the groups of the homology theory on pairs of
  `G`-spaces over the continuous representations are the groups of `TopComb.stablePairTheory`;
* `TopComb.StableClassesOver.discreteEquiv_inducedEquivOfIsClosed`: the comparison of the
  isomorphisms `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` of T. tom Dieck, *Transformation Groups*, de Gruyter,
  1987, II.(6.9), p. 146;
* `TopComb.StableHomologyTheory.over_onStable`, `TopComb.StableCohomologyTheory.over_onStable`: the
  comparison of the maps which are induced by stable maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

/-! ### The theories graded over `R(G) × ℤ` -/

section Theories

variable {G : Type v} [Group G] [Finite G]

/-- The pair of representations of a pair of representations of a class `𝒜`. -/
abbrev DegreePairOver.toPair {𝒜 : AdmissibleReps G} (P : DegreePairOver 𝒜) : DegreePair G :=
  (P.1.toGradedRep, P.2.toGradedRep)

/-- The isomorphism `R(G) × ℤ ≅ R(G) × ℤ` between the group of degrees over the class of all
representations and the group of degrees of a finite group. -/
def topDegreeEquiv : (⊤ : AdmissibleReps G).RepGroup × ℤ ≃+ repRing ℂ G × ℤ :=
  topRepGroupEquiv.prodCongr (.refl ℤ)

theorem DegreePairOver.degree_toPair (P : DegreePairOver (⊤ : AdmissibleReps G)) :
    P.toPair.degree = topDegreeEquiv P.degree := by
  have h : ∀ A : GradedRepOver (⊤ : AdmissibleReps G),
      A.toGradedRep.degree = topDegreeEquiv A.degree := fun A ↦
    Prod.ext (topRepGroupEquiv_classOf A.mem).symm rfl
  exact (congrArg₂ (· - ·) (h P.1) (h P.2)).trans (map_sub topDegreeEquiv _ _).symm

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **The groups of stable equivariant homotopy of a finite group**: the groups `ω_aᴳ(K; X)` over
the class of all representations are the groups of `TopComb.stableHomotopyTheory`. -/
def stableHomotopyTheoryOverTopEquiv (K : PointedGSpace.{u} G)
    (a : (⊤ : AdmissibleReps G).RepGroup × ℤ) (X : C.FullSubcategory) :
    ((stableHomotopyTheoryOver ⊤ C K).h a).obj X ≃+
      ((stableHomotopyTheory C K).h (topDegreeEquiv a)).obj X :=
  let P := StableOver.pairOf a
  ((stableHomotopyTheoryOverEquiv K P (StableOver.degree_pairOf a) X).trans
    StableClassesOver.topEquiv).trans (stableHomotopyTheoryEquiv K P.toPair
      (P.degree_toPair.trans (congrArg _ (StableOver.degree_pairOf a))) X).symm

/-- The isomorphisms with the groups of a finite group are natural. -/
theorem stableHomotopyTheoryOverTopEquiv_map (K : PointedGSpace.{u} G)
    (a : (⊤ : AdmissibleReps G).RepGroup × ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (z : ((stableHomotopyTheoryOver ⊤ C K).h a).obj X) :
    stableHomotopyTheoryOverTopEquiv K a Y (((stableHomotopyTheoryOver ⊤ C K).h a).map f z) =
      ((stableHomotopyTheory C K).h (topDegreeEquiv a)).map f
        (stableHomotopyTheoryOverTopEquiv K a X z) := by
  let P := StableOver.pairOf a
  have hP : P.toPair.degree = topDegreeEquiv a :=
    P.degree_toPair.trans (congrArg _ (StableOver.degree_pairOf a))
  let e := fun X : C.FullSubcategory ↦ stableHomotopyTheoryEquiv K P.toPair hP X
  let e' := fun X : C.FullSubcategory ↦
    stableHomotopyTheoryOverEquiv K P (StableOver.degree_pairOf a) X
  let q : ∀ X : C.FullSubcategory, P.Classes K X.obj ≃+ P.toPair.Classes K X.obj := fun _ ↦
    StableClassesOver.topEquiv
  have h1 : ∀ (X : C.FullSubcategory) z, e X (stableHomotopyTheoryOverTopEquiv K a X z) =
      q X (e' X z) := fun X z ↦ (e X).apply_symm_apply _
  have h2 : ∀ w, e Y (((stableHomotopyTheory C K).h (topDegreeEquiv a)).map f w) =
      classesMap P.toPair f.hom (e X w) := fun w ↦ by
    have h3 := DegreePair.transition_map ((degree_pairOf (topDegreeEquiv a)).trans hP.symm)
      (𝟙 K) f.hom w
    have h4 : ∀ W : GradedRep G, repSmashMap K.smul_pt K.smul_pt W.Space (map (𝟙 K)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
    rw [h4, h4] at h3
    exact h3
  refine (e Y).injective ((h1 Y _).trans (Eq.trans ?_ (h2 _).symm))
  rw [h1 X z]
  exact (congrArg (q Y) (stableHomotopyTheoryOverEquiv_map K P (StableOver.degree_pairOf a) f
    z)).trans (StableClassesOver.toStableClasses_mapHom _ _ _)

/-- **The groups of stable equivariant cohomotopy of a finite group**: the groups `ω_Gᵃ(X; Y)` over
the class of all representations are the groups of `TopComb.stableCohomotopyTheory`. -/
def stableCohomotopyTheoryOverTopEquiv (Y : PointedGSpace.{u} G)
    (a : (⊤ : AdmissibleReps G).RepGroup × ℤ) (X : C.FullSubcategory) :
    ((stableCohomotopyTheoryOver ⊤ C Y).h a).obj (.op X) ≃+
      ((stableCohomotopyTheory C Y).h (topDegreeEquiv a)).obj (.op X) :=
  let P := StableOver.pairOf (-a)
  ((stableCohomotopyTheoryOverEquiv Y P (StableOver.degree_pairOf (-a)) X).trans
    StableClassesOver.topEquiv).trans (stableCohomotopyTheoryEquiv Y P.toPair
      (P.degree_toPair.trans ((congrArg _ (StableOver.degree_pairOf (-a))).trans
        (map_neg topDegreeEquiv a))) X).symm

/-- The isomorphisms with the groups of a finite group are natural. -/
theorem stableCohomotopyTheoryOverTopEquiv_map (Y : PointedGSpace.{u} G)
    (a : (⊤ : AdmissibleReps G).RepGroup × ℤ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : ((stableCohomotopyTheoryOver ⊤ C Y).h a).obj (.op X')) :
    stableCohomotopyTheoryOverTopEquiv Y a X
        (((stableCohomotopyTheoryOver ⊤ C Y).h a).map f.op z) =
      ((stableCohomotopyTheory C Y).h (topDegreeEquiv a)).map f.op
        (stableCohomotopyTheoryOverTopEquiv Y a X' z) := by
  let P := StableOver.pairOf (-a)
  have hP : P.toPair.degree = -topDegreeEquiv a :=
    P.degree_toPair.trans ((congrArg _ (StableOver.degree_pairOf (-a))).trans
      (map_neg topDegreeEquiv a))
  let e := fun X : C.FullSubcategory ↦ stableCohomotopyTheoryEquiv Y P.toPair hP X
  let e' := fun X : C.FullSubcategory ↦
    stableCohomotopyTheoryOverEquiv Y P (StableOver.degree_pairOf (-a)) X
  let q : ∀ X : C.FullSubcategory, P.Classes X.obj Y ≃+ P.toPair.Classes X.obj Y := fun _ ↦
    StableClassesOver.topEquiv
  have h1 : ∀ (X : C.FullSubcategory) z, e X (stableCohomotopyTheoryOverTopEquiv Y a X z) =
      q X (e' X z) := fun X z ↦ (e X).apply_symm_apply _
  refine (e X).injective ((h1 X _).trans
    (Eq.trans ?_ (stableCohomotopyTheoryEquiv_map Y P.toPair hP f _).symm))
  refine Eq.trans ?_ (congrArg (classesComap P.toPair f.hom) (h1 X' z)).symm
  exact (congrArg (q X) (stableCohomotopyTheoryOverEquiv_map Y P (StableOver.degree_pairOf (-a)) f
    z)).trans (StableClassesOver.toStableClasses_mapHom _ _ _)

end Theories

/-! ### The homology theory on pairs -/

section Pairs

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  (K : PointedGSpace.{u} G) [CompactSpace K] [T2Space K]

/-- **The groups of pairs for a finite group**: over the continuous representations the groups
`ω_nᴳ(K; (X, A))` are the groups of `TopComb.stablePairTheory`. -/
def stableHomotopyPairsFiniteEquiv [ContinuousSMul G K] (n : ℤ) (P : GTopPair G) :
    ((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).obj P ≃+
      ((stablePairTheory K).h n).obj P :=
  GradedStableClassesOver.discreteEquiv K.smul_pt P.coneSpace.smul_pt n

/-- The isomorphisms of the groups of pairs are natural. -/
theorem stableHomotopyPairsFiniteEquiv_map [ContinuousSMul G K] (n : ℤ) {P Q : GTopPair G}
    (f : P ⟶ Q) (z : ((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).obj P) :
    stableHomotopyPairsFiniteEquiv K n Q
        (((stablePairTheoryOver (le_refl (AdmissibleReps.continuous G)) K).h n).map f z) =
      ((stablePairTheory K).h n).map f (stableHomotopyPairsFiniteEquiv K n P z) :=
  GradedStableClassesOver.toGraded_mapHom _ _ n z

end Pairs

/-! ### Induced spaces -/

section Induced

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  [Finite G] {H : Subgroup G} {X Y : Type*} [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X] {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **The comparison for finite groups**: the isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` for closed
subgroups of compact groups is the isomorphism `TopComb.StableClasses.inducedEquiv` if `G` is
finite. -/
theorem StableClassesOver.discreteEquiv_inducedEquivOfIsClosed
    (z : StableClassesOver (AdmissibleReps.continuous G)
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    discreteEquiv (inducedEquivOfIsClosed (isClosed_discrete _) z :
      StableClassesOver (AdmissibleReps.continuous H) hx₀ (resFix H hy₀)) =
        StableClasses.inducedEquiv (discreteEquiv z) :=
  (toStableClasses_mapHom _ _ _).trans
    (congrArg (StableClasses.mapHom (inducedUnit x₀) (.id H y₀)) (toStableClasses_resHom H _ z))

end Induced

/-! ### The maps induced by stable maps -/

section Extension

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (hC : IsSuspensionStable C) (𝒜 : AdmissibleReps G)

/-- **The maps induced by stable maps in homology**: for a stable homology theory of a finite group
the maps of the elements of the groups `ω₀ᴳ(X; Y)` over a class of representations are the maps of
their images in the group over all representations. -/
theorem StableHomologyTheory.over_onStable (T : StableHomologyTheory.{u, v, w} C A) (a : A)
    {X Y : C.FullSubcategory} (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    ((T.over 𝒜).extension (fun V _ ↦ hC V) a).onStable X Y z =
      (T.extension hC a).onStable X Y (StableClassesOver.toStableClasses 𝒜 _ _ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [StableClassesOver.toStableClasses_stableClassOver, StableExtension.onStable_stableClass]
  refine (StableExtensionOver.onStable_stableClassOver _ hV c).trans ?_
  induction c using Quotient.inductionOn with
  | h f =>
    have := T.isIso_σRep V a Y (hC V _ Y.property)
    have i := (T.over 𝒜).isIso_σRep V hV a Y (hC V _ Y.property)
    let k : hC.obj V X ⟶ hC.obj V Y := ObjectProperty.homMk f
    have e := congrArg T.h (T.add_toRepRing_classOf hV a)
    change (T.σRep V a X _ ≫ (eqToHom e).app _) ≫ (T.h _).map k ≫
        @inv _ _ _ _ ((T.over 𝒜).σRep V hV a Y (hC V _ Y.property)) i =
      T.σRep V a X _ ≫ (T.h _).map k ≫ inv (T.σRep V a Y _)
    refine (Category.assoc _ _ _).symm.trans ((@IsIso.comp_inv_eq _ _ _ _ _ _ i _ _).2 ?_)
    change _ = _ ≫ T.σRep V a Y (hC V _ Y.property) ≫ (eqToHom e).app _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [NatTrans.naturality]

/-- **The maps induced by stable maps in cohomology**, for a finite group. -/
theorem StableCohomologyTheory.over_onStable (T : StableCohomologyTheory.{u, v, w} C A) (a : A)
    {X Y : C.FullSubcategory} (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt) :
    ((T.over 𝒜).extension (fun V _ ↦ hC V) a).onStable X Y z =
      (T.extension hC a).onStable X Y (StableClassesOver.toStableClasses 𝒜 _ _ z) := by
  induction z using stableClassOver_induction with | _ V hV c
  rw [StableClassesOver.toStableClasses_stableClassOver, StableExtension.onStable_stableClass]
  refine (StableExtensionOver.onStable_stableClassOver _ hV c).trans ?_
  induction c using Quotient.inductionOn with
  | h f =>
    have := T.isIso_σRep V a X (hC V _ X.property)
    have i := (T.over 𝒜).isIso_σRep V hV a X (hC V _ X.property)
    let k : hC.obj V X ⟶ hC.obj V Y := ObjectProperty.homMk f
    have e := congrArg T.h (T.add_toRepRing_classOf hV a)
    refine congrArg Quiver.Hom.op ?_
    change (T.σRep V a Y _ ≫ (eqToHom e).app _) ≫ (T.h _).map k.op ≫
        @inv _ _ _ _ ((T.over 𝒜).σRep V hV a X (hC V _ X.property)) i =
      T.σRep V a Y _ ≫ (T.h _).map k.op ≫ inv (T.σRep V a X _)
    refine (Category.assoc _ _ _).symm.trans ((@IsIso.comp_inv_eq _ _ _ _ _ _ i _ _).2 ?_)
    change _ = _ ≫ T.σRep V a X (hC V _ X.property) ≫ (eqToHom e).app _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rw [NatTrans.naturality]

end Extension

end TopComb
