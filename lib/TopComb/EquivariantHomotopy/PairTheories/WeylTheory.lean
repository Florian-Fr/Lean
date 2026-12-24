module

public import TopComb.EquivariantHomotopy.PairTheories.WeylSuspension
public import TopComb.EquivariantHomotopy.PairTheories.RelativeGroups

/-!
# The splitting maps as transformations of homology theories

Let `H` be a subgroup of a finite group `G`, `W = NH/H`, and `EW` a `W`-space. On a class `C` of
pointed Hausdorff `G`-spaces the functors

`X ↦ ω_nᵂ(EW⁺ ∧ X^H)`

form an unstable homology theory for the group `G` (`TopComb.weylTheory`), if `EW` is locally
compact or if the spaces of `C` are compact. The splitting maps `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`
form a transformation of this theory to the theory `ω_*ᴳ` (`TopComb.weylTransformation`). Hence they
commute with the boundary maps of the exact sequences of pointed `G`-maps and of pairs.

This is the statement on p. 153 of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, that
`ζ_H` is a natural transformation of unstable homology theories.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory OnePoint TauCeti

universe u

namespace TopComb

/-! ### Homeomorphisms -/

section Homeo

variable {K : Type*} [Group K] {A X Y : Type*} [TopologicalSpace A] [MulAction K A] {a₀ : A}
  [TopologicalSpace X] [MulAction K X] {x₀ : X} [TopologicalSpace Y] [MulAction K Y] {y₀ : Y}

/-- The inverse of a pointed equivariant homeomorphism. -/
def PointedEquivariantMap.homeoInv (β : PointedEquivariantMap K X Y x₀ y₀)
    (h : IsHomeomorph β.1) : PointedEquivariantMap K Y X y₀ x₀ :=
  ⟨⟨⟨h.homeomorph.symm, h.homeomorph.symm.continuous⟩, fun g y ↦
    h.homeomorph.symm_apply_eq.2 ((congrArg (g • ·) (h.homeomorph.apply_symm_apply y)).symm.trans
      (β.1.map_smul g _).symm)⟩, h.homeomorph.symm_apply_eq.2 β.2.symm⟩

/-- A pointed equivariant homeomorphism `X ≅ Y` induces a bijection `ω_nᴷ(A; X) ≅ ω_nᴷ(A; Y)`. -/
theorem bijective_gradedMapHom (ha₀ : ∀ g : K, g • a₀ = a₀) (hx₀ : ∀ g : K, g • x₀ = x₀)
    (hy₀ : ∀ g : K, g • y₀ = y₀) (β : PointedEquivariantMap K X Y x₀ y₀) (h : IsHomeomorph β.1)
    (n : ℤ) : Function.Bijective (gradedMapHom (.id K a₀) β n :
      GradedStableClasses ha₀ hx₀ n →+ GradedStableClasses ha₀ hy₀ n) := by
  have h1 : (β.homeoInv h).comp β = .id K x₀ :=
    Subtype.ext (EquivariantMap.ext h.homeomorph.symm_apply_apply)
  have h2 : β.comp (β.homeoInv h) = .id K y₀ :=
    Subtype.ext (EquivariantMap.ext h.homeomorph.apply_symm_apply)
  have h3 := (gradedMapHom_comp (hx₀ := ha₀) (hx₀' := ha₀) (hy₀ := hx₀) (hy₀' := hy₀)
    (hx₀'' := ha₀) (hy₀'' := hx₀) (.id K a₀) β (.id K a₀) (β.homeoInv h) n).trans
      ((congrArg (gradedMapHom (.id K a₀) · n) h1).trans (gradedMapHom_id n))
  have h4 := (gradedMapHom_comp (hx₀ := ha₀) (hx₀' := ha₀) (hy₀ := hy₀) (hy₀' := hx₀)
    (hx₀'' := ha₀) (hy₀'' := hy₀) (.id K a₀) (β.homeoInv h) (.id K a₀) β n).trans
      ((congrArg (gradedMapHom (.id K a₀) · n) h2).trans (gradedMapHom_id n))
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun h3),
    Function.RightInverse.surjective (DFunLike.congr_fun h4)⟩

end Homeo

/-! ### The functor `X ↦ EW⁺ ∧ X^H` -/

section Functor

variable {G : Type u} [Group G] (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] {X Y : Type u} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The map `X^H → Y^H` of a pointed `G`-map `X → Y`. -/
def weylFixedPointedMap (γ : PointedEquivariantMap G X Y x₀ y₀) : PointedEquivariantMap
    (NormalizerQuotient H) (MulAction.fixedPoints H X) (MulAction.fixedPoints H Y)
      (fixedBase H hx₀) (fixedBase H hy₀) :=
  ⟨weylFixedMap H γ.1, Subtype.ext γ.2⟩

theorem freeWeylFunctor_id :
    freeWeylFunctor H EW (hx₀ := hx₀) hx₀ (.id G x₀) = .id _ Smash.base :=
  Smash.map_ext fun _ _ ↦ rfl

theorem freeWeylFunctor_comp {Z : Type u} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
    (hz₀ : ∀ g : G, g • z₀ = z₀) (γ : PointedEquivariantMap G X Y x₀ y₀)
    (δ : PointedEquivariantMap G Y Z y₀ z₀) :
    freeWeylFunctor H EW (hx₀ := hx₀) hz₀ (δ.comp γ) =
      (freeWeylFunctor H EW (hx₀ := hy₀) hz₀ δ).comp (freeWeylFunctor H EW (hx₀ := hx₀) hy₀ γ) :=
  Smash.map_ext fun _ _ ↦ rfl

/-- Homotopic pointed `G`-maps `X → Y` give homotopic maps `EW⁺ ∧ X^H → EW⁺ ∧ Y^H`. -/
theorem freeWeylFunctor_homotopic {f₀ f₁ : PointedEquivariantMap G X Y x₀ y₀}
    (h : PointedEquivariantHomotopic f₀ f₁) :
    PointedEquivariantHomotopic (freeWeylFunctor H EW (hx₀ := hx₀) hy₀ f₀)
      (freeWeylFunctor H EW (hx₀ := hx₀) hy₀ f₁) := by
  obtain ⟨K, hK⟩ := h
  have h1 : PointedEquivariantHomotopic (weylFixedPointedMap H hx₀ hy₀ f₀)
      (weylFixedPointedMap H hx₀ hy₀ f₁) := ⟨{
    toFun := fun p ↦ ⟨K (p.1, p.2.1), fun k ↦ (K.prop' p.1 (k : G) p.2.1).symm.trans
      (congrArg (fun x ↦ K (p.1, x)) (p.2.2 k))⟩
    continuous_toFun := (K.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (K.map_zero_left x.1)
    map_one_left := fun x ↦ Subtype.ext (K.map_one_left x.1)
    prop' := fun t w x ↦ by
      obtain ⟨n, rfl⟩ := weylProj_surjective H w
      exact Subtype.ext (K.prop' t (n : G) x.1) }, fun t ↦ Subtype.ext (hK t)⟩
  exact Quotient.exact (congrArg (smashClasses (AddBasepoint.smul_base (Z := EW))
    (fixedBase_fix H hx₀) (fixedBase_fix H hy₀))
      (Quotient.sound h1 : PointedEquivariantHomotopyClasses.mk _ = .mk _))

/-- The maps `S^m ∧ (EW⁺ ∧ X^H) → EW⁺ ∧ (S^m ∧ X)^H` are natural. -/
theorem weylSphere_naturality [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G X]
    [ContinuousConstSMul G Y] [T2Space X] [T2Space Y] (γ : PointedEquivariantMap G X Y x₀ y₀) :
    have := continuousSMul_of_discreteTopology G X
    have := continuousSMul_of_discreteTopology G Y
    have := continuousSMul_repSuspension (TrivialRep G 1) hx₀
    have := continuousSMul_repSuspension (TrivialRep G 1) hy₀
    (weylSphere H EW hy₀ 1).comp (repSmashMap _ _ (TrivialRep (NormalizerQuotient H) 1)
      (freeWeylFunctor H EW (hx₀ := hx₀) hy₀ γ)) =
      (freeWeylFunctor H EW (hx₀ := trivialBase 1 hx₀) (trivialBase 1 hy₀)
        (repSmashMap hx₀ hy₀ (TrivialRep G 1) γ)).comp (weylSphere H EW hx₀ 1) := by
  intro _ _ _ _
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using Smash.mk_induction with
  | h s u =>
    induction u using Smash.mk_induction with
    | h e x => rfl

/-- **The pointed** `W`-**map** `C(EW⁺ ∧ f^H) → EW⁺ ∧ C(f)^H`, `[w ∧ x, t] ↦ w ∧ [x, t]`. -/
def weylCone [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [T2Space X] [T2Space Y]
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantMap (NormalizerQuotient H)
      (MappingCone (HalfSmash.fix EW (fixedBase_fix H hx₀)) (freeWeylFunctor H EW hy₀ f))
      (HalfSmash EW (fixedBase_fix H (MappingCone.smul_base hx₀ f))) (MappingCone.base _ _)
      Smash.base :=
  (smashMap (AddBasepoint.smul_base (Z := EW)) (MappingCone.smul_base (fixedBase_fix H hx₀)
      (weylFixedPointedMap H hx₀ hy₀ f)) (fixedBase_fix H (MappingCone.smul_base hx₀ f))
    (((fixedPointsModel H hx₀).coneModel (fixedPointsModel H hy₀) (fixedBase_fix H hx₀) hx₀ f
      (weylFixedPointedMap H hx₀ hy₀ f) fun _ ↦ rfl).toFixed (MappingCone.smul_base hx₀ f))).comp
        (HalfSmash.cone EW (fixedBase_fix H hx₀) (fixedBase_fix H hy₀)
          (weylFixedPointedMap H hx₀ hy₀ f))

theorem weylCone_comp_incl [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [T2Space X]
    [T2Space Y] (f : PointedEquivariantMap G X Y x₀ y₀) :
    (weylCone H EW hx₀ hy₀ f).comp (MappingCone.incl _ _) =
      freeWeylFunctor H EW (hx₀ := hy₀) (MappingCone.smul_base hx₀ f) (MappingCone.incl hx₀ f) :=
  Smash.map_ext fun _ _ ↦ rfl

theorem isHomeomorph_weylCone [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [T2Space X]
    [T2Space Y] (f : PointedEquivariantMap G X Y x₀ y₀)
    (h : LocallyCompactSpace EW ∨ CompactSpace X ∧ CompactSpace Y) :
    IsHomeomorph (weylCone H EW hx₀ hy₀ f).1 :=
  (HalfSmash.isHomeomorph_smashMap EW _ _ _ (FixedModel.isHomeomorph_toFixed _ _)).comp
    (HalfSmash.isHomeomorph_cone EW _ _ _ (h.imp_right fun h ↦
      ⟨⟨@IsClosedEmbedding.compactSpace _ _ _ _ h.1 _ (isClosedEmbedding_fixedPoints H X),
        inferInstance⟩, @IsClosedEmbedding.compactSpace _ _ _ _ h.2 _
          (isClosedEmbedding_fixedPoints H Y), inferInstance⟩))

end Functor

/-! ### The theory and the transformation -/

section Theory

open PointedGSpace UnstableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (H : Subgroup G) (EW : Type u) [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
  {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The conditions on a class `C` of pointed `G`-spaces for the theory `X ↦ ω_nᵂ(EW⁺ ∧ X^H)`: the
spaces are Hausdorff spaces with continuous action, and `EW` is locally compact or the spaces of `C`
are compact. -/
structure IsWeylClass (EW : Type u) [TopologicalSpace EW]
    (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  t2 : ∀ {X}, C X → T2Space X
  smul : ∀ {X}, C X → ContinuousConstSMul G X
  compact : LocallyCompactSpace EW ∨ ∀ {X}, C X → CompactSpace X

variable [ContinuousSMul (NormalizerQuotient H) EW] (hC : IsWeylClass EW C)

/-- **The unstable homology theory** `X ↦ ω_nᵂ(EW⁺ ∧ X^H)` for the group `G` (T. tom Dieck,
*Transformation Groups*, p. 153). -/
def weylTheory : UnstableHomologyTheory.{u, u, u} C where
  h n :=
    { obj := fun X ↦ .of (GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
        (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n)
      map := fun {X Y} f ↦ AddCommGrpCat.ofHom (gradedMapHom (.id _ _)
        (freeWeylFunctor H EW (hx₀ := X.obj.smul_pt) Y.obj.smul_pt (map f.hom)) n)
      map_id := fun X ↦ congrArg AddCommGrpCat.ofHom ((congrArg (gradedMapHom (.id _ _) · n)
        (freeWeylFunctor_id H EW X.obj.smul_pt)).trans (gradedMapHom_id n))
      map_comp := fun {X Y Z} f g ↦ congrArg AddCommGrpCat.ofHom ((congrArg (gradedMapHom
        (.id _ _) · n) (freeWeylFunctor_comp H EW X.obj.smul_pt Y.obj.smul_pt Z.obj.smul_pt
          (map f.hom) (map g.hom))).trans (gradedMapHom_comp (hx₀' := ZeroSphere.fix.{u} _)
            (hy₀' := HalfSmash.fix EW (fixedBase_fix H Y.obj.smul_pt)) (.id _ _) _ (.id _ _)
              _ n).symm) }
  σ n X hX :=
    have := hC.smul X.property
    have := hC.t2 X.property
    AddCommGrpCat.ofHom ((gradedMapHom (.id _ _) (weylSphere H EW X.obj.smul_pt 1) (n + 1)).comp
      (gradedSuspendRightHom (ZeroSphere.fix.{u} (NormalizerQuotient H))
        (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n).toAddMonoidHom)
  σ_naturality n X Y f hX hY := by
    have := hC.smul X.property
    have := hC.t2 X.property
    have := hC.smul Y.property
    have := hC.t2 Y.property
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ ?_)
    let F := freeWeylFunctor H EW (hx₀ := X.obj.smul_pt) Y.obj.smul_pt (map f.hom)
    let y := gradedSuspendRight (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n z
    have h1 := gradedSuspendRight_naturality (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H))
      (hx₀' := ZeroSphere.fix.{u} (NormalizerQuotient H)) (hy₀' := HalfSmash.fix EW
        (fixedBase_fix H Y.obj.smul_pt)) (.id _ _) F n z
    refine (congrArg (gradedMapHom (.id _ _) (weylSphere H EW Y.obj.smul_pt 1) (n + 1)) h1).trans ?_
    refine (DFunLike.congr_fun (gradedMapHom_comp (hx₀' := ZeroSphere.fix.{u} _)
      (.id _ _) (repSmashMap _ _ (TrivialRep (NormalizerQuotient H) 1) F) (.id _ _)
        (weylSphere H EW Y.obj.smul_pt 1) (n + 1)) y).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (gradedMapHom_comp (hx₀' := ZeroSphere.fix.{u} _)
      (.id _ _) (weylSphere H EW X.obj.smul_pt 1) (.id _ _) (freeWeylFunctor H EW _
        (repSmashMap X.obj.smul_pt Y.obj.smul_pt (TrivialRep G 1) (map f.hom))) (n + 1)) y).symm
    exact congrArg (fun β ↦ gradedMapHom (.id _ _) β (n + 1) y)
      (weylSphere_naturality H EW X.obj.smul_pt Y.obj.smul_pt (map f.hom))
  homotopy_invariance n X Y f g h := congrArg AddCommGrpCat.ofHom (gradedMapHom_congr (.refl _)
    (freeWeylFunctor_homotopic H EW X.obj.smul_pt Y.obj.smul_pt h) n)
  isIso_σ n X hX := by
    have := hC.smul X.property
    have := hC.t2 X.property
    have h := bijective_gradedMapHom (ZeroSphere.fix.{u} (NormalizerQuotient H)) (trivialBase 1
      (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt))) (HalfSmash.fix EW (fixedBase_fix H
        (trivialBase 1 X.obj.smul_pt))) _ (isHomeomorph_weylSphere H EW X.obj.smul_pt 1
          (hC.compact.imp_right fun h ↦ h X.property)) (n + 1)
    exact isIso_ofHom_addEquiv ((gradedSuspendRightHom (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n).trans (AddEquiv.ofBijective _ h))
  exact n X Y f hf := by
    have := hC.smul X.property
    have := hC.t2 X.property
    have := hC.smul Y.property
    have := hC.t2 Y.property
    have h := bijective_gradedMapHom (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (MappingCone.smul_base (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt))
        (freeWeylFunctor H EW Y.obj.smul_pt (map f.hom))) (HalfSmash.fix EW (fixedBase_fix H
          (MappingCone.smul_base X.obj.smul_pt (map f.hom)))) _
      (isHomeomorph_weylCone H EW X.obj.smul_pt Y.obj.smul_pt (map f.hom)
        (hC.compact.imp_right fun h ↦ ⟨h X.property, h Y.property⟩)) n
    have h1 := graded_exact_right (ha₀ := ZeroSphere.fix.{u} (NormalizerQuotient H))
      (hx₀ := HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt))
      (hy₀ := HalfSmash.fix EW (fixedBase_fix H Y.obj.smul_pt))
      (freeWeylFunctor H EW Y.obj.smul_pt (map f.hom)) n
    intro y
    refine Iff.trans ?_ (h1 y)
    have h2 := DFunLike.congr_fun ((gradedMapHom_comp (hx₀ := ZeroSphere.fix.{u} _)
      (hx₀' := ZeroSphere.fix.{u} _) (hx₀'' := ZeroSphere.fix.{u} _)
      (hy₀ := HalfSmash.fix EW (fixedBase_fix H Y.obj.smul_pt))
      (hy₀' := MappingCone.smul_base _ _) (hy₀'' := HalfSmash.fix EW (fixedBase_fix H
        (MappingCone.smul_base X.obj.smul_pt (map f.hom)))) (.id _ _)
      (MappingCone.incl (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) (freeWeylFunctor H EW
        Y.obj.smul_pt (map f.hom))) (.id _ _) (weylCone H EW X.obj.smul_pt Y.obj.smul_pt
          (map f.hom)) n).trans (congrArg (gradedMapHom (.id _ _) · n) (weylCone_comp_incl H EW
            X.obj.smul_pt Y.obj.smul_pt (map f.hom)))) y
    refine Iff.trans (Eq.congr_left h2.symm) ?_
    exact map_eq_zero_iff _ h.1

/-- **The transformation** `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of unstable homology theories for the
group `G` (T. tom Dieck, *Transformation Groups*, p. 153). -/
def weylTransformation : Transformation (weylTheory H EW hC)
    (stableHomotopyHomology C ⟨ZeroSphere.{u}, Sum.inr (), ZeroSphere.fix.{u} G⟩) where
  t n X :=
    have := hC.smul X.property
    weylSplitting H EW X.obj.smul_pt n
  naturality n X Y f x :=
    have := hC.smul X.property
    have := hC.smul Y.property
    (map_weylSplitting H EW Y.obj.smul_pt (map f.hom) n x).symm
  σ_comm n X _ x :=
    have := hC.smul X.property
    have := hC.t2 X.property
    (gradedSuspendRight_weylSplitting H EW X.obj.smul_pt n x).symm

/-- The class of the pointed Hausdorff `G`-spaces. -/
def hausdorffSpaces (G : Type u) [Group G] : ObjectProperty (PointedGSpace.{u} G) :=
  fun X ↦ T2Space X ∧ ContinuousConstSMul G X

/-- The class of the pointed compact Hausdorff `G`-spaces. -/
def compactHausdorffSpaces (G : Type u) [Group G] : ObjectProperty (PointedGSpace.{u} G) :=
  fun X ↦ CompactSpace X ∧ T2Space X ∧ ContinuousConstSMul G X

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem continuousConstSMul_line (X : PointedGSpace.{u} G) [ContinuousConstSMul G X] :
    ContinuousConstSMul G ((suspension (TrivialRep G 1)).obj X) :=
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := continuousSMul_repSuspension (TrivialRep G 1) X.smul_pt
  inferInstanceAs (ContinuousConstSMul G (RepSuspension G (TrivialRep G 1) X.smul_pt))

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] in
theorem isConeStable_hausdorffSpaces : IsConeStable (hausdorffSpaces G) where
  line := fun ⟨_, _⟩ ↦ ⟨Smash.t2Space _ _, continuousConstSMul_line _⟩
  cone := fun f ⟨_, _⟩ ⟨_, _⟩ ↦
    ⟨MappingCone.t2Space _ (map f), MappingCone.continuousConstSMul _ (map f)⟩
  point := fun _ _ ↦ ⟨inferInstance, ⟨fun _ ↦ continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩⟩

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] in
theorem isConeStable_compactHausdorffSpaces : IsConeStable (compactHausdorffSpaces G) where
  line := fun {X} ⟨_, _, _⟩ ↦
    have h := (Smash.isCollapse_mk (onePoint_smul_infty (G := G) (X := TrivialRep G 1))
      X.smul_pt).isQuotientMap
    ⟨h.surjective.compactSpace h.continuous, Smash.t2Space _ _, continuousConstSMul_line _⟩
  cone := fun f ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ ⟨MappingCone.compactSpace _ (map f),
    MappingCone.t2Space _ (map f), MappingCone.continuousConstSMul _ (map f)⟩
  point := fun _ _ ↦ ⟨inferInstance, inferInstance,
    ⟨fun _ ↦ continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩⟩

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] in
theorem isWeylClass_hausdorffSpaces [LocallyCompactSpace EW] :
    IsWeylClass EW (hausdorffSpaces G) :=
  ⟨fun h ↦ h.1, fun h ↦ h.2, .inl inferInstance⟩

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] in
theorem isWeylClass_compactHausdorffSpaces : IsWeylClass EW (compactHausdorffSpaces G) :=
  ⟨fun h ↦ h.2.1, fun h ↦ h.2.2, .inr fun h ↦ h.1⟩

omit [Finite G] [DiscreteTopology G] in
/-- A compact Hausdorff `G`-space `X` with a closed `G`-cofibration `A ⊆ X` is a pair of the class
of the pointed compact Hausdorff `G`-spaces. -/
theorem isPairOf_compactHausdorffSpaces {P : GTopPair G} [CompactSpace P.carrier]
    [T2Space P.carrier] (hA : IsClosed (P.sub : Set P.carrier))
    (h : IsGCofibration G (P.sub : Set P.carrier)) : IsPairOf (compactHausdorffSpaces G) P := by
  have h1 : CompactSpace P.sub := hA.isClosedEmbedding_subtypeVal.compactSpace
  have h2 (X : Type u) [TopologicalSpace X] [MulAction G X] [CompactSpace X] [T2Space X]
      [ContinuousConstSMul G X] : compactHausdorffSpaces G (addBasepoint X) :=
    ⟨inferInstanceAs (CompactSpace (X ⊕ Unit)), inferInstanceAs (T2Space (X ⊕ Unit)),
      ⟨fun g ↦ continuous_sum_dom.2 ⟨continuous_inl.comp (continuous_const_smul g),
        (continuous_const : Continuous fun _ : Unit ↦ (Sum.inr () : AddBasepoint X))⟩⟩⟩
  have h3 (g : G) : Continuous fun z : Collapse P.sub ↦ g • z :=
    AdjunctionSpace.isQuotientMap_mk.continuous_iff.2 (continuous_sum_dom.2
      ⟨Collapse.continuous_mk.comp (continuous_const_smul g), continuous_of_discreteTopology⟩)
  exact ⟨h, h2 P.sub, h2 P.carrier, inferInstanceAs (CompactSpace (AdjunctionSpace _ _)),
    AdjunctionSpace.t2Space hA continuous_const, ⟨h3⟩⟩

end Theory

end TopComb
