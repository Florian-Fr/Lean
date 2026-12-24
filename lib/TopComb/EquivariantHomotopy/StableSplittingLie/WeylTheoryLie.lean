module

public import TopComb.EquivariantHomotopy.PairTheories.WeylTheory
public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSuspensionLie

/-!
# The splitting maps as transformations of homology theories for compact Lie groups

Let `H` be a subgroup of a topological group `G`, `W = NH/H`, and `EW` a `W`-space. On a class `C`
of pointed Hausdorff `G`-spaces the functors

`X ↦ ω_nᵂ(EW⁺ ∧ X^H)`,

formed over the continuous representations of `W`, are an unstable homology theory for the group `G`
(`TopComb.weylTheoryLie`), if `EW` is locally compact or if the spaces of `C` are compact. If `G` is
a compact Lie group and `H` is closed, then the splitting maps
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` form a transformation of this theory to the theory `ω_*ᴳ`
(`TopComb.weylTransformationLie`). Hence they commute with the boundary maps of the exact sequences
of pointed `G`-maps and of pairs.

This is the statement on p. 153 of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, that
`ζ_H` is a natural transformation of unstable homology theories.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti

open scoped ContDiff Manifold

universe u

namespace TopComb

/-- A pointed equivariant homeomorphism `X ≅ Y` induces a bijection `ω_nᴷ(A; X) ≅ ω_nᴷ(A; Y)`, for
each class of representations of `K`. -/
theorem GradedStableClassesOver.bijective_mapHom_of_isHomeomorph {K : Type*} [Group K]
    {𝒜 : AdmissibleReps K} {A X Y : Type*} [TopologicalSpace A] [MulAction K A] {a₀ : A}
    [TopologicalSpace X] [MulAction K X] {x₀ : X} [TopologicalSpace Y] [MulAction K Y] {y₀ : Y}
    (ha₀ : ∀ g : K, g • a₀ = a₀) (hx₀ : ∀ g : K, g • x₀ = x₀) (hy₀ : ∀ g : K, g • y₀ = y₀)
    (β : PointedEquivariantMap K X Y x₀ y₀) (h : IsHomeomorph β.1) (n : ℤ) :
    Function.Bijective (mapHom (.id K a₀) β n :
      GradedStableClassesOver 𝒜 ha₀ hx₀ n →+ GradedStableClassesOver 𝒜 ha₀ hy₀ n) := by
  have h1 : (β.homeoInv h).comp β = .id K x₀ :=
    Subtype.ext (EquivariantMap.ext h.homeomorph.symm_apply_apply)
  have h2 : β.comp (β.homeoInv h) = .id K y₀ :=
    Subtype.ext (EquivariantMap.ext h.homeomorph.apply_symm_apply)
  have h3 := (mapHom_comp (𝒜 := 𝒜) (hx₀ := ha₀) (hx₀' := ha₀) (hy₀ := hx₀) (hy₀' := hy₀)
    (hx₀'' := ha₀) (hy₀'' := hx₀) (.id K a₀) β (.id K a₀) (β.homeoInv h) n).trans
      ((congrArg (mapHom (.id K a₀) · n) h1).trans (mapHom_id n))
  have h4 := (mapHom_comp (𝒜 := 𝒜) (hx₀ := ha₀) (hx₀' := ha₀) (hy₀ := hy₀) (hy₀' := hx₀)
    (hx₀'' := ha₀) (hy₀'' := hy₀) (.id K a₀) (β.homeoInv h) (.id K a₀) β n).trans
      ((congrArg (mapHom (.id K a₀) · n) h2).trans (mapHom_id n))
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun h3),
    Function.RightInverse.surjective (DFunLike.congr_fun h4)⟩

section Theory

open PointedGSpace UnstableHomologyTheory

variable {G : Type u} [Group G] (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW]

/-- The maps `S¹ ∧ (EW⁺ ∧ X^H) → EW⁺ ∧ (S¹ ∧ X)^H` are natural in the pointed Hausdorff `G`-space
`X`, for each group `G`. -/
theorem weylSphere_naturality' {X Y : Type u} [TopologicalSpace X] [MulAction G X] {x₀ : X}
    [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [T2Space X]
    [T2Space Y] (γ : PointedEquivariantMap G X Y x₀ y₀) :
    (weylSphere H EW hy₀ 1).comp (repSmashMap _ _ (TrivialRep (NormalizerQuotient H) 1)
      (freeWeylFunctor H EW (hx₀ := hx₀) hy₀ γ)) =
      (freeWeylFunctor H EW (hx₀ := trivialBase 1 hx₀) (trivialBase 1 hy₀)
        (repSmashMap hx₀ hy₀ (TrivialRep G 1) γ)).comp (weylSphere H EW hx₀ 1) := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using Smash.mk_induction with
  | h s u =>
    induction u using Smash.mk_induction with
    | h e x => rfl

variable [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsWeylClass EW C)

/-- **The unstable homology theory** `X ↦ ω_nᵂ(EW⁺ ∧ X^H)` for the topological group `G`, over the
continuous representations of `W = NH/H` (T. tom Dieck, *Transformation Groups*, p. 153). -/
def weylTheoryLie : UnstableHomologyTheory.{u, u, u} C where
  h n :=
    { obj := fun X ↦ .of (GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
        (ZeroSphere.fix.{u} (NormalizerQuotient H))
          (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n)
      map := fun {X Y} f ↦ AddCommGrpCat.ofHom (GradedStableClassesOver.mapHom (.id _ _)
        (freeWeylFunctor H EW (hx₀ := X.obj.smul_pt) Y.obj.smul_pt (map f.hom)) n)
      map_id := fun X ↦ congrArg AddCommGrpCat.ofHom ((congrArg
        (GradedStableClassesOver.mapHom (.id _ _) · n)
          (freeWeylFunctor_id H EW X.obj.smul_pt)).trans (GradedStableClassesOver.mapHom_id n))
      map_comp := fun {X Y Z} f g ↦ congrArg AddCommGrpCat.ofHom ((congrArg
        (GradedStableClassesOver.mapHom (.id _ _) · n) (freeWeylFunctor_comp H EW X.obj.smul_pt
          Y.obj.smul_pt Z.obj.smul_pt (map f.hom) (map g.hom))).trans
            (GradedStableClassesOver.mapHom_comp (hx₀' := ZeroSphere.fix.{u} _)
              (hy₀' := HalfSmash.fix EW (fixedBase_fix H Y.obj.smul_pt)) (.id _ _) _ (.id _ _)
                _ n).symm) }
  σ n X hX :=
    have := hC.smul X.property
    have := hC.t2 X.property
    AddCommGrpCat.ofHom ((GradedStableClassesOver.mapHom (.id _ _)
      (weylSphere H EW X.obj.smul_pt 1) (n + 1)).comp (GradedStableClassesOver.suspendRight _
        (ZeroSphere.fix.{u} (NormalizerQuotient H))
          (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n).toAddMonoidHom)
  σ_naturality n X Y f hX hY := by
    have := hC.smul X.property
    have := hC.t2 X.property
    have := hC.smul Y.property
    have := hC.t2 Y.property
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ ?_)
    let F := freeWeylFunctor H EW (hx₀ := X.obj.smul_pt) Y.obj.smul_pt (map f.hom)
    let y := GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) n z
    have h1 := GradedStableClassesOver.suspendRight_mapHom
      (hx₀ := ZeroSphere.fix.{u} (NormalizerQuotient H))
      (hx₀' := ZeroSphere.fix.{u} (NormalizerQuotient H)) (hy₀' := HalfSmash.fix EW
        (fixedBase_fix H Y.obj.smul_pt)) (.id _ _) F n z
    refine (congrArg (GradedStableClassesOver.mapHom (.id _ _)
      (weylSphere H EW Y.obj.smul_pt 1) (n + 1)) h1).trans ?_
    refine (DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp (hx₀' := ZeroSphere.fix.{u} _)
      (.id _ _) (repSmashMap _ _ (TrivialRep (NormalizerQuotient H) 1) F) (.id _ _)
        (weylSphere H EW Y.obj.smul_pt 1) (n + 1)) y).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (GradedStableClassesOver.mapHom_comp
      (hx₀' := ZeroSphere.fix.{u} _) (.id _ _) (weylSphere H EW X.obj.smul_pt 1) (.id _ _)
        (freeWeylFunctor H EW _ (repSmashMap X.obj.smul_pt Y.obj.smul_pt (TrivialRep G 1)
          (map f.hom))) (n + 1)) y).symm
    exact congrArg (fun β ↦ GradedStableClassesOver.mapHom (.id _ _) β (n + 1) y)
      (weylSphere_naturality' H EW X.obj.smul_pt Y.obj.smul_pt (map f.hom))
  homotopy_invariance n X Y f g h := congrArg AddCommGrpCat.ofHom
    (GradedStableClassesOver.mapHom_congr (.refl _)
      (freeWeylFunctor_homotopic H EW X.obj.smul_pt Y.obj.smul_pt h) n)
  isIso_σ n X hX := by
    have := hC.smul X.property
    have := hC.t2 X.property
    have h := GradedStableClassesOver.bijective_mapHom_of_isHomeomorph
      (𝒜 := AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (trivialBase 1
      (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt))) (HalfSmash.fix EW (fixedBase_fix H
        (trivialBase 1 X.obj.smul_pt))) _ (isHomeomorph_weylSphere H EW X.obj.smul_pt 1
          (hC.compact.imp_right fun h ↦ h X.property)) (n + 1)
    exact isIso_ofHom_addEquiv ((GradedStableClassesOver.suspendRight _
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H
        X.obj.smul_pt)) n).trans (AddEquiv.ofBijective _ h))
  exact n X Y f hf := by
    have := hC.smul X.property
    have := hC.t2 X.property
    have := hC.smul Y.property
    have := hC.t2 Y.property
    have h := GradedStableClassesOver.bijective_mapHom_of_isHomeomorph
      (𝒜 := AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (MappingCone.smul_base (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt))
        (freeWeylFunctor H EW Y.obj.smul_pt (map f.hom))) (HalfSmash.fix EW (fixedBase_fix H
          (MappingCone.smul_base X.obj.smul_pt (map f.hom)))) _
      (isHomeomorph_weylCone H EW X.obj.smul_pt Y.obj.smul_pt (map f.hom)
        (hC.compact.imp_right fun h ↦ ⟨h X.property, h Y.property⟩)) n
    have h1 := GradedStableClassesOver.exact_right
      (𝒜 := AdmissibleReps.continuous (NormalizerQuotient H))
      (ha₀ := ZeroSphere.fix.{u} (NormalizerQuotient H))
      (hx₀ := HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt))
      (hy₀ := HalfSmash.fix EW (fixedBase_fix H Y.obj.smul_pt))
      (freeWeylFunctor H EW Y.obj.smul_pt (map f.hom)) n
    intro y
    refine Iff.trans ?_ (h1 y)
    have h2 := DFunLike.congr_fun ((GradedStableClassesOver.mapHom_comp
      (hx₀ := ZeroSphere.fix.{u} _) (hx₀' := ZeroSphere.fix.{u} _) (hx₀'' := ZeroSphere.fix.{u} _)
      (hy₀ := HalfSmash.fix EW (fixedBase_fix H Y.obj.smul_pt))
      (hy₀' := MappingCone.smul_base _ _) (hy₀'' := HalfSmash.fix EW (fixedBase_fix H
        (MappingCone.smul_base X.obj.smul_pt (map f.hom)))) (.id _ _)
      (MappingCone.incl (HalfSmash.fix EW (fixedBase_fix H X.obj.smul_pt)) (freeWeylFunctor H EW
        Y.obj.smul_pt (map f.hom))) (.id _ _) (weylCone H EW X.obj.smul_pt Y.obj.smul_pt
          (map f.hom)) n).trans (congrArg (GradedStableClassesOver.mapHom (.id _ _) · n)
            (weylCone_comp_incl H EW X.obj.smul_pt Y.obj.smul_pt (map f.hom)))) y
    refine Iff.trans (Eq.congr_left h2.symm) ?_
    exact map_eq_zero_iff _ h.1

end Theory

section Transformation

open PointedGSpace UnstableHomologyTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} (A : NormalizerTangent I H)
  (EW : Type u) [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
  [ContinuousSMul (NormalizerQuotient H) EW] {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsWeylClass EW C) (hS : ∀ {X}, C X → ContinuousSMul G X)

/-- **The transformation** `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of unstable homology theories for the
compact Lie group `G` (T. tom Dieck, *Transformation Groups*, p. 153). -/
def weylTransformationLie : Transformation (weylTheoryLie H EW hC) (stableHomologyOver
    (AdmissibleReps.continuous G) C ⟨ZeroSphere.{u}, Sum.inr (), ZeroSphere.fix.{u} G⟩) where
  t n X :=
    have := hS X.property
    weylSplittingLie A EW X.obj.smul_pt n
  naturality n X Y f x :=
    have := hS X.property
    have := hS Y.property
    (mapHom_weylSplittingLie A EW Y.obj.smul_pt (map f.hom) n x).symm
  σ_comm n X _ x :=
    have := hS X.property
    have := hC.t2 X.property
    (suspendRight_weylSplittingLie A EW X.obj.smul_pt n x).symm

end Transformation

/-! ### Classes of spaces with continuous action -/

section Classes

open PointedGSpace

variable {G : Type u} [Group G]

/-- The intersection of two classes which are closed under suspensions and mapping cones. -/
theorem PointedGSpace.IsConeStable.inf {C C' : ObjectProperty (PointedGSpace.{u} G)}
    (h : IsConeStable C) (h' : IsConeStable C') : IsConeStable (C ⊓ C') where
  line hX := ⟨h.line hX.1, h'.line hX.2⟩
  cone f hX hY := ⟨h.cone f hX.1 hY.1, h'.cone f hX.2 hY.2⟩
  point X hX := ⟨h.point X hX, h'.point X hX⟩

/-- A subclass of a class with the theory `X ↦ ω_nᵂ(EW⁺ ∧ X^H)`. -/
theorem IsWeylClass.inf_left {EW : Type u} [TopologicalSpace EW]
    {C C' : ObjectProperty (PointedGSpace.{u} G)} (h : IsWeylClass EW C) :
    IsWeylClass EW (C ⊓ C') :=
  ⟨fun hX ↦ h.t2 hX.1, fun hX ↦ h.smul hX.1, h.compact.imp_right fun h _ hX ↦ h hX.1⟩

variable (G) in
/-- The class of the pointed `G`-spaces with continuous action `G × X → X`. -/
def continuousActionSpaces [TopologicalSpace G] : ObjectProperty (PointedGSpace.{u} G) :=
  fun X ↦ ContinuousSMul G X

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- For a compact group `G` the class of the pointed `G`-spaces with continuous action is closed
under suspensions and mapping cones. -/
theorem isConeStable_continuousActionSpaces : IsConeStable (continuousActionSpaces G) where
  line := fun {X} (_ : ContinuousSMul G X) ↦
    continuousSMul_trivialSuspension_of_compactGroup X.smul_pt 1
  cone := fun {X Y} f (_ : ContinuousSMul G X) (_ : ContinuousSMul G Y) ↦
    MappingCone.continuousSMul X.smul_pt (map f)
  point := fun _ _ ↦ ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩

/-- For a compact group `G` a compact Hausdorff `G`-space `X` with continuous action and a closed
`G`-cofibration `A ⊆ X` is a pair of the class of the pointed compact Hausdorff `G`-spaces with
continuous action. -/
theorem isPairOf_compactHausdorff_continuousActionSpaces {P : GTopPair G} [CompactSpace P.carrier]
    [T2Space P.carrier] [ContinuousSMul G P.carrier] (hA : IsClosed (P.sub : Set P.carrier))
    (h : IsGCofibration G (P.sub : Set P.carrier)) :
    IsPairOf (compactHausdorffSpaces G ⊓ continuousActionSpaces G) P :=
  have h1 := isPairOf_compactHausdorffSpaces hA h
  ⟨h, ⟨h1.sub, AddBasepoint.continuousSMul⟩, ⟨h1.space, AddBasepoint.continuousSMul⟩,
    h1.quot, inferInstanceAs (ContinuousSMul G (Collapse P.sub))⟩

end Classes

end TopComb
