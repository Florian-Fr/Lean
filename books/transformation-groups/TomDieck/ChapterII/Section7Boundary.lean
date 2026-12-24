module

public import TomDieck.ChapterII.Section6Spectra
public import TomDieck.ChapterII.Section7Splitting
public import TopComb.EquivariantHomotopy.PairTheories.WeylTheory

/-!
# tom Dieck, Chapter II, Section 7: the maps `ζ_H` as transformations of homology theories

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 153, for a
finite group `G`.

Let `H` be a subgroup of `G`, `W = NH/H`, and `EW` a `W`-space. The functors
`X ↦ ω_nᵂ(EW⁺ ∧ X^H)` form an unstable homology theory for the group `G`, and the maps
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` are a natural transformation of homology theories: they are
natural and commute with the suspension isomorphisms (6.5), hence with the boundary maps of the
exact sequences of pointed `G`-maps and of pairs.

The theories are defined on a class `C` of pointed Hausdorff `G`-spaces, and either `EW` is locally
compact or the spaces of `C` are compact (`TopComb.IsWeylClass`). Examples are the class of all
pointed Hausdorff `G`-spaces, if `EW` is locally compact, and the class of the pointed compact
Hausdorff `G`-spaces, for each `EW` (`weylClass_II_7`).
-/

@[expose] public section

noncomputable section

open Topology OnePoint CategoryTheory TopComb PointedGSpace TauCeti

namespace TomDieck

universe u

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (H : Subgroup G) (EW : Type u) [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
  [ContinuousSMul (NormalizerQuotient H) EW]

/-- **The suspension isomorphisms**, p. 153: the map `ζ_H` commutes with the suspension isomorphisms
(6.5), where the group `ω_{n+1}ᵂ(S¹ ∧ (EW⁺ ∧ X^H))` is mapped to `ω_{n+1}ᵂ(EW⁺ ∧ (S¹ ∧ X)^H)` by
`s ∧ (w ∧ x) ↦ w ∧ (s ∧ x)`. Here `X` is a pointed Hausdorff `G`-space, and there is no condition on
the `W`-space `EW`. -/
theorem suspension_II_7 {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [T2Space X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    have := continuousSMul_of_discreteTopology G X
    have := continuousConstSMul_weyl H X
    have := HalfSmash.continuousConstSMul (fixedBase_fix H hx₀) EW
    have := continuousSMul_repSuspension (TrivialRep G 1) hx₀
    gradedSuspendRight (ZeroSphere.fix.{u} G) hx₀ n (zeta_II_7 hx₀ H EW n z) =
      zeta_II_7 (trivialBase 1 hx₀) H EW (n + 1) (gradedMapHom (.id _ _) (weylSphere H EW hx₀ 1)
        (n + 1) (gradedSuspendRight (ZeroSphere.fix.{u} (NormalizerQuotient H))
          (HalfSmash.fix EW (fixedBase_fix H hx₀)) n z)) := by
  intro _ _ _ _
  rw [zeta_II_7_eq, zeta_II_7_eq]
  exact gradedSuspendRight_weylSplitting H EW hx₀ n z

variable {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsWeylClass EW C)

/-- **The homology theory** `X ↦ ω_nᵂ(EW⁺ ∧ X^H)` for the group `G`, p. 153. -/
abbrev weylTheory_II_7 : UnstableHomologyTheory.{u, u, u} C := weylTheory H EW hC

/-- The homology theory `X ↦ ω_nᴳ(X)` for the group `G`, p. 153. -/
abbrev stableTheory_II_7 (C : ObjectProperty (PointedGSpace.{u} G)) :
    UnstableHomologyTheory.{u, u, u} C :=
  stableHomotopyHomology C ⟨ZeroSphere.{u}, Sum.inr (), ZeroSphere.fix.{u} G⟩

/-- **The map** `ζ_H` **is a natural transformation of unstable homology theories** for the group
`G`, p. 153. -/
def transformation_II_7 : UnstableHomologyTheory.Transformation (weylTheory_II_7 H EW hC)
    (stableTheory_II_7 C) := weylTransformation H EW hC

/-- The components of the transformation are the maps `ζ_H` of p. 153. -/
theorem transformation_II_7_apply (n : ℤ) (X : C.FullSubcategory) :
    have := hC.smul X.property
    (transformation_II_7 H EW hC).t n X = zeta_II_7 X.obj.smul_pt H EW n :=
  have := hC.smul X.property
  (zeta_II_7_eq X.obj.smul_pt H EW n).symm

/-- The classes of all pointed Hausdorff `G`-spaces, for a locally compact space `EW`, and of the
pointed compact Hausdorff `G`-spaces, for each `EW`, are closed under suspensions and mapping cones,
and the theory `X ↦ ω_nᵂ(EW⁺ ∧ X^H)` is defined on them. The second class contains the pairs
`(X, A)` of a compact Hausdorff `G`-space `X` and a closed `G`-cofibration `A ⊆ X`. -/
theorem weylClass_II_7 (G : Type u) [Group G] [TopologicalSpace G] (EW : Type u)
    [TopologicalSpace EW] :
    (LocallyCompactSpace EW → IsWeylClass EW (hausdorffSpaces G)) ∧
      IsConeStable (hausdorffSpaces G) ∧ IsWeylClass EW (compactHausdorffSpaces G) ∧
      IsConeStable (compactHausdorffSpaces G) ∧
      ∀ P : GTopPair G, CompactSpace P.carrier → T2Space P.carrier →
        IsClosed (P.sub : Set P.carrier) → IsGCofibration G (P.sub : Set P.carrier) →
          IsPairOf (compactHausdorffSpaces G) P :=
  ⟨fun _ ↦ isWeylClass_hausdorffSpaces EW, isConeStable_hausdorffSpaces,
    isWeylClass_compactHausdorffSpaces EW, isConeStable_compactHausdorffSpaces,
    fun _ _ _ ↦ isPairOf_compactHausdorffSpaces⟩

variable (hS : IsConeStable C)

/-- **The boundary maps of a pointed map**, p. 153: for a pointed `G`-map `f : X → Y` the maps `ζ_H`
commute with the boundary maps `h_{n+1}(C(f)) → h_n(X)` of the two theories. -/
theorem boundary_II_7 {X Y : C.FullSubcategory} (f : X ⟶ Y) (n : ℤ)
    (z : ((weylTheory_II_7 H EW hC).h (n + 1)).obj (hS.coneObj f)) :
    (transformation_II_7 H EW hC).t n X ((weylTheory_II_7 H EW hC).boundary hS f n z) =
      (stableTheory_II_7 C).boundary hS f n ((transformation_II_7 H EW hC).t (n + 1) _ z) :=
  (transformation_II_7 H EW hC).boundary_comm hS f n z

/-- **The boundary maps of a pair**, p. 153: the maps `ζ_H` commute with the boundary maps
`h_{n+1}(X, A) → h_n(A)` of the exact sequences of a pair `(X, A)` for the two theories, where
`h_n(X, A)` is the group of the pointed space `X/A`. -/
theorem pairBoundary_II_7 {P : GTopPair G} (hP : IsPairOf C P) (n : ℤ)
    (z : relativeGroup_II_6 (weylTheory_II_7 H EW hC) (n + 1) P hP) :
    (transformation_II_7 H EW hC).t n _ ((weylTheory_II_7 H EW hC).relBoundary hP hS n z) =
      (stableTheory_II_7 C).relBoundary hP hS n ((transformation_II_7 H EW hC).t (n + 1) _ z) :=
  transformation_II_6 hS hP (transformation_II_7 H EW hC) n z

omit [Finite G] [DiscreteTopology G] in
/-- **The groups** `ω_nᴳ` **as a homology theory on pairs**, compare p. 150: on the pairs `(X, A)`
of a compact Hausdorff `G`-space `X` and a closed `G`-cofibration `A ⊆ X` the groups
`ω_nᴳ(X, A) = ω_nᴳ(X/A)` have the long exact sequence and satisfy excision for closed subspaces `S`
with `S ∪ A = X`. This holds for each topological group `G`. -/
theorem stablePairs_II_7 {P : GTopPair G} (hP : IsPairOf (compactHausdorffSpaces G) P) (n : ℤ) :
    let T := stableTheory_II_7 (compactHausdorffSpaces G)
    let hS := isConeStable_compactHausdorffSpaces (G := G)
    Function.Exact (T.relProjection hP (n + 1)) (T.relBoundary hP hS n) ∧
    Function.Exact (T.relBoundary hP hS n) (T.relInclusion hP n) ∧
    Function.Exact (T.relInclusion hP n) (T.relProjection hP n) ∧
    ∀ S : SubMulAction G P.carrier, IsClosed (S : Set P.carrier) → (∀ x, x ∈ S ∨ x ∈ P.sub) →
      ∀ hW : IsPairOf (compactHausdorffSpaces G) (GTopPair.within S P.sub),
        Function.Bijective (T.relMap hW hP n (GTopPair.withinToPair S P.sub)) :=
  have h := exactSequence_II_6 (stableTheory_II_7 (compactHausdorffSpaces G))
    isConeStable_compactHausdorffSpaces hP hP n
  ⟨h.1, h.2.1, h.2.2.1, fun S hS hSA hW ↦ excision_II_6 _ hP S hS hSA hW n⟩

end TomDieck
