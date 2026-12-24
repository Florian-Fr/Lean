module

public import TopComb.EquivariantHomotopy.StableSplitting.Splitting
public import TopComb.EquivariantHomotopy.StableSplitting.ThreeMaps

/-!
# tom Dieck, Chapter II, Section 7: the splitting of equivariant stable homotopy

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 153–155, for a
finite group `G`.

For a subgroup `H` of `G` let `N = NH` and `W = NH/H` (`TopComb.NormalizerQuotient H`), and let `EW`
be a classifying space of the family `{1}` of subgroups of `W`. The groups `ω_nᴳ(X)` of a pointed
`G`-space `X` are the groups `TopComb.GradedStableClasses` of (6.4) for the pair `(S⁰, X)`, where
`S⁰` is `TopComb.ZeroSphere`. This module states the definition of the maps
`ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)` of p. 153, their sum (7.6) and Theorem (7.7): the sum over a
complete set of representatives `H` of the conjugacy classes of subgroups is an isomorphism.

The space `E⁺ ∧ X` is `TopComb.HalfSmash E hx₀`, and `X^H` has the base point `x₀`, which is fixed
by `W` (`TopComb.fixedBase_fix`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TopComb
open scoped DirectSum

namespace TomDieck

universe u v w

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-! ### The maps `ζ_H`, p. 153 -/

section Summand

variable (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]

/-- **The map** `ζ_H : ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴳ(X)`, p. 153, for a finite group `G`: the composite

`ω_nᵂ(EW⁺ ∧ X^H) → ω_nᴺ(EW⁺ ∧ X) → ω_nᴳ((G ×_N EW)⁺ ∧ X) → ω_nᴳ(X)`

of (1) the map induced by the inclusion `X^H ⊆ X`, where `W`-spaces are viewed as `N`-spaces, (2)
the Wirthmüller isomorphism (6.14) and (3) the map induced by the projection onto `X`. -/
def zeta_II_7 (n : ℤ) : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
    (HalfSmash.fix EW (fixedBase_fix H hx₀)) n →+
      GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n :=
  (weylProjection H EW hx₀ n).comp
    ((weylTransfer H EW hx₀ n).toAddMonoidHom.comp (weylInclusion H EW hx₀ n))

/-- The three maps in the definition of `ζ_H`, p. 153. -/
theorem zeta_II_7_apply (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    zeta_II_7 hx₀ H EW n z =
      weylProjection H EW hx₀ n (weylTransfer H EW hx₀ n (weylInclusion H EW hx₀ n z)) := rfl

/-- The composite of the three maps of p. 153 is the map `TopComb.weylSplitting` of the library. -/
theorem zeta_II_7_eq (n : ℤ) : zeta_II_7 hx₀ H EW n = weylSplitting H EW hx₀ n :=
  AddMonoidHom.ext fun z ↦ (weylSplitting_eq_comp H EW hx₀ n z).symm

/-- **The map** `ζ_H` **is natural in `X`**, p. 153: for a pointed `G`-map `γ : X → X'` one has
`γ_* ζ_H = ζ_H (EW⁺ ∧ γ^H)_*`. -/
theorem naturality_II_7 {X' : Type v} [TopologicalSpace X'] [MulAction G X']
    [ContinuousConstSMul G X'] {x₀' : X'} (hx₀' : ∀ g : G, g • x₀' = x₀')
    (γ : PointedEquivariantMap G X X' x₀ x₀') (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (HalfSmash.fix EW (fixedBase_fix H hx₀)) n) :
    (gradedMapHom (.id G _) γ n (zeta_II_7 hx₀ H EW n z) :
      GradedStableClasses (ZeroSphere.fix.{u} G) hx₀' n) =
      zeta_II_7 hx₀' H EW n (gradedMapHom (.id _ _) (freeWeylFunctor H EW hx₀' γ) n z) := by
  rw [zeta_II_7_eq, zeta_II_7_eq]
  exact map_weylSplitting H EW hx₀' γ n z

end Summand

/-! ### The splitting, p. 154 -/

variable {J : Type w} {H : J → Subgroup G} (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- **Display II(7.6)**, p. 154, for a finite group `G`: the map
`ζ = (ζ_H) : ⨁_{(H)} ω_n^{WH}(EWH⁺ ∧ X^H) → ω_nᴳ(X)` with the components `ζ_H`. The subgroups `H`
are the members of a family `H j`, `j ∈ J`. -/
def display_II_7_6 [DecidableEq J] (n : ℤ) :
    (⨁ j, GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
      (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) →+
        GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n :=
  DirectSum.toAddMonoid fun j ↦ zeta_II_7 hx₀ (H j) (EW j) n

/-- The restriction of `ζ` to the summand of `H j` is `ζ_{H j}`. -/
theorem display_II_7_6_of [DecidableEq J] (n : ℤ) (j : J)
    (z : GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
      (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) :
    display_II_7_6 hx₀ EW n (DirectSum.of (fun j ↦ GradedStableClasses
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) j z) = zeta_II_7 hx₀ (H j) (EW j) n z :=
  DirectSum.toAddMonoid_of (fun j ↦ zeta_II_7 hx₀ (H j) (EW j) n) j z

/-- **Theorem II(7.7)**, p. 154, for a finite group `G`: if `H j`, `j ∈ J`, is a complete set of
representatives of the conjugacy classes of subgroups of `G`, then the map
`ζ : ⨁_{(H)} ω_n^{WH}(EWH⁺ ∧ X^H) → ω_nᴳ(X)` of (7.6) is an isomorphism, for each pointed Hausdorff
`G`-space `X` and each `n ∈ ℤ`. By `naturality_II_7` it is natural in `X`. -/
theorem theorem_II_7_7 [T2Space X] [DecidableEq J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    Function.Bijective (display_II_7_6 (H := H) hx₀ EW n) := by
  have h : display_II_7_6 (H := H) hx₀ EW n = weylSplittingSum hx₀ EW n :=
    congrArg DirectSum.toAddMonoid (funext fun j ↦ zeta_II_7_eq hx₀ (H j) (EW j) n)
  rw [h]
  exact bijective_weylSplittingSum hx₀ hH hEW n

/-- The isomorphism of **Theorem II(7.7)**, p. 154. -/
def isomorphism_II_7_7 [T2Space X] [DecidableEq J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    (⨁ j, GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
      (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) ≃+
        GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n :=
  AddEquiv.ofBijective (display_II_7_6 hx₀ EW n) (theorem_II_7_7 hx₀ EW hH hEW n)

/-- **Theorem II(7.7)** in terms of elements: each element of `ω_nᴳ(X)` is `∑ ζ_H(a_H)` for exactly
one family of elements `a_H ∈ ω_n^{WH}(EWH⁺ ∧ X^H)`. -/
theorem theorem_II_7_7_elements [T2Space X] [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ)
    (z : GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n) :
    ∃! a : ∀ j, GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
      (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n,
        ∑ j, zeta_II_7 hx₀ (H j) (EW j) n (a j) = z := by
  simp only [zeta_II_7_eq]
  exact (bijective_sum_weylSplitting hx₀ hH hEW n).existsUnique z

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] in
variable (G) in
/-- The data in (7.6) exist: there is a complete set of representatives of the conjugacy classes of
subgroups of `G`. -/
theorem representatives_II_7_6 : ∃ (J : Type u) (H : J → Subgroup G),
    IsConjugacyRepresentatives H :=
  IsConjugacyRepresentatives.exists_representatives G

omit [Finite G] in
/-- The data in (7.6) exist: each group `W = NH/H` has a classifying space `EW` of the family `{1}`,
with a continuous action of `W`. -/
theorem classifyingSpace_II_7_6 (H : Subgroup G) : ∃ (EW : Type u) (_ : TopologicalSpace EW)
    (_ : MulAction (NormalizerQuotient H) EW), ContinuousSMul (NormalizerQuotient H) EW ∧
      IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW :=
  ⟨FamilyClassifyingSpace ({⊥} : Set (Subgroup (NormalizerQuotient H))), inferInstance,
    inferInstance, inferInstance, isFamilyClassifying_familyClassifyingSpace _⟩

end TomDieck
