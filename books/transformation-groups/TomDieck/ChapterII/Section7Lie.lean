module

public import TomDieck.ChapterII.Section6Spectra
public import TopComb.CompactLie.LieBridge
public import TopComb.EquivariantHomotopy.StableSplittingLie.FiniteComparison
public import TopComb.EquivariantHomotopy.StableSplittingLie.ThreeMapsLie
public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylFixedPoints
public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSuspensionLie
public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylTheoryLie

/-!
# tom Dieck, Chapter II, Section 7: the splitting for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 153–155, for a
compact Lie group `G`.

For a closed subgroup `H` of `G` let `N = NH` and `W = NH/H` (`TopComb.NormalizerQuotient H`), let
`L` be the tangent representation of `G/N` at the coset of `1`, and let `EW` be a classifying space
of the family `{1}` of subgroups of `W`. This module states the definition of the maps
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of p. 153, their sum (7.6) and Theorem (7.7): the sum over a
complete set of representatives `H` of the conjugacy classes of closed subgroups is an isomorphism,
for each `n ∈ ℤ` and each pointed Hausdorff `G`-space `X`, in particular for each pointed
`G`-complex.

Conventions.

* The stable groups are formed over the class `TopComb.AdmissibleReps.continuous G` of the
  continuous complex representations of `G`, as in `TomDieck.ChapterII.Section6LieStable`. The group
  `ω_nᴳ(X)` is `TopComb.GradedStableClassesOver` for the pair `(S⁰, X)`, where `S⁰` is
  `TopComb.ZeroSphere`.
* The smooth structure of `G` is given by a model `I`. The representation `L` is given with an
  invariant norm and an isomorphism with the tangent space, `TopComb.NormalizerTangent I H`;
  `tangent_II_7_lie` gives one.
* The space `E⁺ ∧ X` is `TopComb.HalfSmash E hx₀`, and `X^H` has the base point `x₀`, which is
  fixed by `W` (`TopComb.fixedBase_fix`).
* The subgroups in (7.6) are the members `H j` of a family with one member in each conjugacy class
  of closed subgroups, `TopComb.IsClosedConjugacyRepresentatives H`.

The maps `ζ_H` are natural, commute with the suspension isomorphisms (6.5) and form a transformation
of unstable homology theories for the group `G` on classes `C` of pointed Hausdorff `G`-spaces with
continuous action (`transformation_II_7_lie`, `weylClass_II_7_lie`), hence commute with the boundary
maps.

For a finite group `G` one has `L = 0`, and `finite_II_7_lie`, `finite_II_7_7_lie` compare the
statements with those of `TomDieck.ChapterII.Section7Splitting`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti TopComb PointedGSpace

open scoped ContDiff Manifold DirectSum

namespace TomDieck

universe u v w

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-! ### The data -/

omit [T2Space G] [IsTopologicalGroup G] in
variable (I) in
/-- **The representation `L`**, p. 153: for a closed subgroup `H` of `G` the tangent representation
of `G/NH` has an invariant norm. -/
theorem tangent_II_7_lie {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Nonempty (NormalizerTangent I H) := NormalizerTangent.nonempty I hH

omit [IsTopologicalGroup G] in
/-- For the tangent representation `L` of `G/NH` one has `L^H = {0}`, as used in the proof of (7.7),
p. 155. This is the last statement of Exercise 5 of (7.8). -/
theorem fixedVectors_II_7_7_lie {H : Subgroup G} (A : NormalizerTangent I H)
    (hH : IsClosed (H : Set G)) (l : A.L)
    (hl : ∀ n : Subgroup.normalizer (H : Set G), (n : G) ∈ H → n • l = l) : l = 0 :=
  StableClassesOver.eq_zero_of_fixed_tangent (hN := A.isClosed) A.equiv_smul hH l hl

omit [T2Space G] [CompactSpace G] in
variable (G) in
/-- The data in (7.6) exist: there is a complete set of representatives of the conjugacy classes of
closed subgroups of `G`. -/
theorem representatives_II_7_6_lie : ∃ (J : Type u) (H : J → Subgroup G),
    IsClosedConjugacyRepresentatives H :=
  IsClosedConjugacyRepresentatives.exists_representatives G

omit [T2Space G] [CompactSpace G] in
/-- The data in (7.6) exist: each group `W = NH/H` has a classifying space `EW` of the family `{1}`,
with a continuous action of `W`. -/
theorem classifyingSpace_II_7_6_lie (H : Subgroup G) : ∃ (EW : Type u) (_ : TopologicalSpace EW)
    (_ : MulAction (NormalizerQuotient H) EW), ContinuousSMul (NormalizerQuotient H) EW ∧
      IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW :=
  ⟨FamilyClassifyingSpace ({⊥} : Set (Subgroup (NormalizerQuotient H))), inferInstance,
    inferInstance, inferInstance, isFamilyClassifying_familyClassifyingSpace _⟩

/-! ### The maps `ζ_H`, p. 153 -/

section Summand

variable {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]

/-- **The map** `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`, p. 153, for a closed subgroup `H` of a compact
Lie group `G`: the composite

`ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(S^L ∧ EW⁺ ∧ X) → ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)`

of (1) the map induced by the inclusion `X^H ⊆ X` and by `EW⁺ → S^L ∧ EW⁺`, `z ↦ (0, z)`, where
`W`-spaces are viewed as `N`-spaces, (2) the Wirthmüller isomorphism (6.14) and (3) the map induced
by the projection onto `X`. -/
def zeta_II_7_lie (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n →+
        GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n :=
  (weylProjectionLie EW hx₀ n).comp
    ((weylTransferLie A EW hx₀ n).toAddMonoidHom.comp (weylInclusionLie A EW hx₀ n))

/-- The three maps in the definition of `ζ_H`, p. 153. -/
theorem zeta_II_7_lie_apply (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    zeta_II_7_lie hx₀ A EW n z =
      weylProjectionLie EW hx₀ n (weylTransferLie A EW hx₀ n (weylInclusionLie A EW hx₀ n z)) := rfl

/-- The composite of the three maps of p. 153 is the map `TopComb.weylSplittingLie` of the
library. -/
theorem zeta_II_7_lie_eq (n : ℤ) : zeta_II_7_lie hx₀ A EW n = weylSplittingLie A EW hx₀ n :=
  AddMonoidHom.ext fun z ↦ (weylSplittingLie_eq_comp A EW hx₀ n z).symm

/-- **The map** `ζ_H` **is natural in `X`**, p. 153: for a pointed `G`-map `γ : X → X'` one has
`γ_* ζ_H = ζ_H (EW⁺ ∧ γ^H)_*`. -/
theorem naturality_II_7_lie {X' : Type v} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {x₀' : X'} (hx₀' : ∀ g : G, g • x₀' = x₀')
    (γ : PointedEquivariantMap G X X' x₀ x₀') (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    (GradedStableClassesOver.mapHom (.id G _) γ n (zeta_II_7_lie hx₀ A EW n z) :
      GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀' n) =
      zeta_II_7_lie hx₀' A EW n
        (GradedStableClassesOver.mapHom (.id _ _) (freeWeylFunctor H EW hx₀' γ) n z) := by
  rw [zeta_II_7_lie_eq, zeta_II_7_lie_eq]
  exact mapHom_weylSplittingLie A EW hx₀' γ n z

/-- **The suspension isomorphisms**, p. 153: the map `ζ_H` commutes with the suspension isomorphisms
(6.5), where the group `ω_{n+1}ᵂ(S¹ ∧ (EW⁺ ∧ X^H))` is mapped to `ω_{n+1}ᵂ(EW⁺ ∧ (S¹ ∧ X)^H)` by
`s ∧ (w ∧ x) ↦ w ∧ (s ∧ x)`. Here `X` is a pointed Hausdorff `G`-space, and there is no condition on
the `W`-space `EW`. -/
theorem suspension_II_7_lie [T2Space X] (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ 1
    GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u} G) hx₀ n
        (zeta_II_7_lie hx₀ A EW n z) =
      zeta_II_7_lie (trivialBase 1 hx₀) A EW (n + 1) (GradedStableClassesOver.mapHom (.id _ _)
        (weylSphere H EW hx₀ 1) (n + 1) (GradedStableClassesOver.suspendRight _ (ZeroSphere.fix.{u}
          (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n z)) := by
  intro _
  rw [zeta_II_7_lie_eq, zeta_II_7_lie_eq]
  exact suspendRight_weylSplittingLie A EW hx₀ n z

/-- **The `H`-fixed points of `ζ_H`**, used in the proof of (7.7), p. 154–155: the composite of
`ζ_H` with the passage to the `H`-fixed points `ω_nᴳ(X) → ω_nᵂ(X^H)` is induced by the projection
`EW⁺ ∧ X^H → X^H`. -/
theorem fixedPoints_II_7_lie [T2Space X] (hH : IsClosed (H : Set G))
    (hEW : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW) (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    weylFixedPoints H hx₀ n (zeta_II_7_lie hx₀ A EW n z) =
      GradedStableClassesOver.mapHom (.id _ _) (HalfSmash.proj (fixedBase_fix H hx₀) EW) n z := by
  rw [zeta_II_7_lie_eq]
  exact weylFixedPoints_weylSplittingLie A EW hx₀ (isFiniteDimRealLieGroup_of_lieGroup I G) hH
    (fun _ _ he ↦ hEW.isFamilyNumerable.eq_one_of_smul_eq he) n z

end Summand

/-! ### The transformation of homology theories, p. 153 -/

section Theories

variable {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsWeylClass EW C)

variable (H) in
/-- **The homology theory** `X ↦ ω_nᵂ(EW⁺ ∧ X^H)` for the group `G`, p. 153, on a class `C` of
pointed Hausdorff `G`-spaces, where `EW` is locally compact or the spaces of `C` are compact. -/
abbrev weylTheory_II_7_lie : UnstableHomologyTheory.{u, u, u} C := weylTheoryLie H EW hC

/-- The homology theory `X ↦ ω_nᴳ(X)` for the group `G`, p. 153. -/
abbrev stableTheory_II_7_lie (C : ObjectProperty (PointedGSpace.{u} G)) :
    UnstableHomologyTheory.{u, u, u} C :=
  stableHomologyOver (AdmissibleReps.continuous G) C
    ⟨ZeroSphere.{u}, Sum.inr (), ZeroSphere.fix.{u} G⟩

variable (hS : ∀ {X}, C X → ContinuousSMul G X)

/-- **The map** `ζ_H` **is a natural transformation of unstable homology theories** for the group
`G`, p. 153. The spaces of the class `C` have a continuous action of `G`. -/
def transformation_II_7_lie : UnstableHomologyTheory.Transformation (weylTheory_II_7_lie H EW hC)
    (stableTheory_II_7_lie C) := weylTransformationLie A EW hC hS

/-- The components of the transformation are the maps `ζ_H` of p. 153. -/
theorem transformation_II_7_lie_apply (n : ℤ) (X : C.FullSubcategory) :
    have := hS X.property
    (transformation_II_7_lie A EW hC hS).t n X = zeta_II_7_lie X.obj.smul_pt A EW n :=
  have := hS X.property
  (zeta_II_7_lie_eq X.obj.smul_pt A EW n).symm

variable (hD : IsConeStable C)

/-- **The boundary maps of a pointed map**, p. 153: for a pointed `G`-map `f : X → Y` the maps `ζ_H`
commute with the boundary maps `h_{n+1}(C(f)) → h_n(X)` of the two theories. -/
theorem boundary_II_7_lie {X Y : C.FullSubcategory} (f : X ⟶ Y) (n : ℤ)
    (z : ((weylTheory_II_7_lie H EW hC).h (n + 1)).obj (hD.coneObj f)) :
    (transformation_II_7_lie A EW hC hS).t n X ((weylTheory_II_7_lie H EW hC).boundary hD f n z) =
      (stableTheory_II_7_lie C).boundary hD f n
        ((transformation_II_7_lie A EW hC hS).t (n + 1) _ z) :=
  (transformation_II_7_lie A EW hC hS).boundary_comm hD f n z

/-- **The boundary maps of a pair**, p. 153: the maps `ζ_H` commute with the boundary maps
`h_{n+1}(X, A) → h_n(A)` of the exact sequences of a pair `(X, A)` for the two theories, where
`h_n(X, A)` is the group of the pointed space `X/A`. -/
theorem pairBoundary_II_7_lie {P : GTopPair G} (hP : IsPairOf C P) (n : ℤ)
    (z : relativeGroup_II_6 (weylTheory_II_7_lie H EW hC) (n + 1) P hP) :
    (transformation_II_7_lie A EW hC hS).t n _
        ((weylTheory_II_7_lie H EW hC).relBoundary hP hD n z) =
      (stableTheory_II_7_lie C).relBoundary hP hD n
        ((transformation_II_7_lie A EW hC hS).t (n + 1) _ z) :=
  transformation_II_6 hD hP (transformation_II_7_lie A EW hC hS) n z

omit [T2Space G] in
variable (G) in
/-- Two classes `C` as above: the pointed Hausdorff `G`-spaces with continuous action, for a locally
compact space `EW`, and the pointed compact Hausdorff `G`-spaces with continuous action, for each
`EW`. The second class contains the pairs `(X, A)` of a compact Hausdorff `G`-space `X` and a closed
`G`-cofibration `A ⊆ X`. -/
theorem weylClass_II_7_lie (EW : Type u) [TopologicalSpace EW] :
    (LocallyCompactSpace EW → IsWeylClass EW (hausdorffSpaces G ⊓ continuousActionSpaces G)) ∧
      IsConeStable (hausdorffSpaces G ⊓ continuousActionSpaces G) ∧
      IsWeylClass EW (compactHausdorffSpaces G ⊓ continuousActionSpaces G) ∧
      IsConeStable (compactHausdorffSpaces G ⊓ continuousActionSpaces G) ∧
      ∀ P : GTopPair G, CompactSpace P.carrier → T2Space P.carrier → ContinuousSMul G P.carrier →
        IsClosed (P.sub : Set P.carrier) → IsGCofibration G (P.sub : Set P.carrier) →
          IsPairOf (compactHausdorffSpaces G ⊓ continuousActionSpaces G) P :=
  ⟨fun _ ↦ (isWeylClass_hausdorffSpaces EW).inf_left,
    isConeStable_hausdorffSpaces.inf isConeStable_continuousActionSpaces,
    (isWeylClass_compactHausdorffSpaces EW).inf_left,
    isConeStable_compactHausdorffSpaces.inf isConeStable_continuousActionSpaces,
    fun _ _ _ _ ↦ isPairOf_compactHausdorff_continuousActionSpaces⟩

end Theories

/-! ### The splitting, p. 154 -/

section Sum

variable {J : Type w} {H : J → Subgroup G} (A : ∀ j, NormalizerTangent I (H j)) (EW : J → Type u)
  [∀ j, TopologicalSpace (EW j)] [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- **Display II(7.6)**, p. 154, for a compact Lie group `G`: the map
`ζ = (ζ_H) : ⨁_{(H)} ω_n^{WH}(EWH⁺ ∧ X^H) → ω_nᴳ(X)` with the components `ζ_H`. The subgroups `H`
are the members of a family `H j`, `j ∈ J`. -/
def display_II_7_6_lie [DecidableEq J] (n : ℤ) :
    (⨁ j, GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient (H j)))
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) →+
          GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n :=
  DirectSum.toAddMonoid fun j ↦ zeta_II_7_lie hx₀ (A j) (EW j) n

/-- The restriction of `ζ` to the summand of `H j` is `ζ_{H j}`. -/
theorem display_II_7_6_lie_of [DecidableEq J] (n : ℤ) (j : J)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient (H j)))
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) :
    display_II_7_6_lie hx₀ A EW n (DirectSum.of (fun j ↦
      GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient (H j)))
        (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
          (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) j z) =
      zeta_II_7_lie hx₀ (A j) (EW j) n z :=
  DirectSum.toAddMonoid_of (fun j ↦ zeta_II_7_lie hx₀ (A j) (EW j) n) j z

/-- The map (7.6) is the map `TopComb.weylSplittingSumLie` of the library. -/
theorem display_II_7_6_lie_eq [DecidableEq J] (n : ℤ) :
    display_II_7_6_lie hx₀ A EW n = weylSplittingSumLie A hx₀ EW n :=
  congrArg DirectSum.toAddMonoid (funext fun j ↦ zeta_II_7_lie_eq hx₀ (A j) (EW j) n)

/-- **Theorem II(7.7)**, p. 154, for a compact Lie group `G`: if `H j`, `j ∈ J`, is a complete set
of representatives of the conjugacy classes of closed subgroups of `G`, then the map
`ζ : ⨁_{(H)} ω_n^{WH}(EWH⁺ ∧ X^H) → ω_nᴳ(X)` of (7.6) is an isomorphism, for each pointed Hausdorff
`G`-space `X` and each `n ∈ ℤ`. By `naturality_II_7_lie` it is natural in `X`. -/
theorem theorem_II_7_7_lie [T2Space X] [DecidableEq J] (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    Function.Bijective (display_II_7_6_lie hx₀ A EW n) := by
  rw [display_II_7_6_lie_eq]
  exact bijective_weylSplittingSumLie A hx₀ EW (isFiniteDimRealLieGroup_of_lieGroup I G) hH hEW n

/-- **Theorem II(7.7)**, p. 154, for a pointed `G`-complex `X`, that is, a `G`-complex relative to
its base point. -/
theorem theorem_II_7_7_complex_lie [DecidableEq J] (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    (K : RelGCWComplex G (univ : Set X) {x₀}) (n : ℤ) :
    Function.Bijective (display_II_7_6_lie hx₀ A EW n) := by
  have := K.t2Space
  have : T2Space X := (Homeomorph.Set.univ X).t2Space
  exact theorem_II_7_7_lie hx₀ A EW hH hEW n

/-- The isomorphism of **Theorem II(7.7)**, p. 154. -/
def isomorphism_II_7_7_lie [T2Space X] [DecidableEq J] (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    (⨁ j, GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient (H j)))
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) ≃+
          GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n :=
  AddEquiv.ofBijective (display_II_7_6_lie hx₀ A EW n) (theorem_II_7_7_lie hx₀ A EW hH hEW n)

end Sum

/-! ### Finite groups -/

section Finite

variable [DiscreteTopology G] [Finite G]

/-- For a finite group `G` the map `ζ_H` is the map `TopComb.weylSplitting`, which is the map `ζ_H`
of `TomDieck.ChapterII.Section7Splitting`. -/
theorem finite_II_7_lie {H : Subgroup G} (A : NormalizerTangent I H) (EW : Type u)
    [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
    [ContinuousSMul (NormalizerQuotient H) EW] (n : ℤ)
    (z : GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient H))
      (ZeroSphere.fix.{u} (NormalizerQuotient H)) (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    GradedStableClassesOver.discreteEquiv _ hx₀ n (zeta_II_7_lie hx₀ A EW n z) =
      weylSplitting H EW hx₀ n (GradedStableClassesOver.discreteEquiv _ _ n z) := by
  rw [zeta_II_7_lie_eq]
  exact discreteEquiv_weylSplittingLie A EW hx₀ n z

/-- For a finite group `G` Theorem II(7.7) is the statement for the stable groups over all complex
representations. -/
theorem finite_II_7_7_lie {J : Type w} [DecidableEq J] {H : J → Subgroup G}
    (A : ∀ j, NormalizerTangent I (H j)) (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
    [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
    [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] (n : ℤ) :
    Function.Bijective (display_II_7_6_lie hx₀ A EW n) ↔
      Function.Bijective (weylSplittingSum (H := H) hx₀ EW n) := by
  rw [display_II_7_6_lie_eq]
  exact bijective_weylSplittingSum_iff A hx₀ EW n

end Finite

end TomDieck
