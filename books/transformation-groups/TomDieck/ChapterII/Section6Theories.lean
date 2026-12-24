module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories

/-!
# tom Dieck, Chapter II, Section 6: the groups `ω_nᴳ(X; Y)`, exactness and homology theories

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 140–146.

The set `ω₀ᴳ(X; Y)` of stable maps carries an abelian group structure
(`TopComb.StableClasses.instAddCommGroup`), and so do the sets `ω_nᴳ(X; Y)`. This module states that
the structure comes from the sum of maps of spheres, that it is natural in both variables, and that
the suspension isomorphisms (6.4)–(6.6) are additive; the exact sequences (6.3) of a mapping cone;
the definitions (6.7) and (6.8) of equivariant homology theories; and that stable homotopy is a
homology theory in the variable `Y` and a cohomology theory in the variable `X`.

The statements are for the spectrum of spheres `S^V`. The group `G` is discrete here, and it is
finite in (6.8), where the representation ring `R(G)` is that of the library.
-/

@[expose] public section

noncomputable section

open Topology OnePoint TauCeti TopComb

namespace TomDieck

variable {G : Type*} [Group G] {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-! ### The group structure, p. 140 -/

section Group

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [SMulCommClass G ℂ W] in
/-- **The suspension maps are homomorphisms**, p. 140: for a complex `G`-module `ℂ ⊕ V`, `ℂ` with
trivial action, the set `[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G` is an abelian group, and the map
`b_{ℂ ⊕ W, ℂ ⊕ V}` is additive for `U ⊕ V ≅ W`. -/
theorem suspension_add_II_6 {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    stab (lineIso φ) (lineIso_smul hφ) (c + d) =
      stab (lineIso φ) (lineIso_smul hφ) c + stab (lineIso φ) (lineIso_smul hφ) d :=
  stab_add hφ c d

/-- **The abelian group** `ω₀ᴳ(X; Y)`, p. 140: the canonical map from the abelian group
`[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G` to `ω₀ᴳ(X; Y)` is a homomorphism, and each two elements of
`ω₀ᴳ(X; Y)` are in the image of such a map. -/
theorem group_II_6 :
    (∀ c d : RepClasses hx₀ hy₀ (TrivialLine G × V),
      (stableClass (c + d) : StableClasses hx₀ hy₀) = stableClass c + stableClass d) ∧
    ∀ z w : StableClasses hx₀ hy₀, ∃ (M : ComplexModule G)
      (c d : RepClasses hx₀ hy₀ (TrivialLine G × M.Space)), stableClass c = z ∧ stableClass d = w :=
  ⟨stableClass_add, fun z w ↦ by
    obtain ⟨M, c, d, hc, hd⟩ := StableClasses.exists_common₂ z w
    exact ⟨M, toLine c, toLine d, (stableClass_toLine c).trans hc, (stableClass_toLine d).trans hd⟩⟩

end Group

/-- **Naturality of the group structure**, p. 140–141: pointed `G`-maps `α : X' → X` and
`β : Y → Y'` induce a homomorphism `ω_nᴳ(X; Y) → ω_nᴳ(X'; Y')`. -/
def functoriality_II_6 (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) :
    GradedStableClasses hx₀ hy₀ n →+ GradedStableClasses hx₀' hy₀' n :=
  gradedMapHom α β n

/-- The homomorphisms of `functoriality_II_6` depend only on the homotopy classes. -/
theorem functoriality_II_6_homotopic {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') (n : ℤ) :
    (functoriality_II_6 α β n : GradedStableClasses hx₀ hy₀ n →+ GradedStableClasses hx₀' hy₀' n) =
      functoriality_II_6 α' β' n :=
  gradedMapHom_congr hα hβ n

/-! ### Additivity of the suspension isomorphisms, p. 143 -/

/-- **Proposition II(6.4)**, p. 143, for the spectrum of spheres, with the group structure: for each
real representation `A` the suspension map `σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` is an
isomorphism of groups. -/
def proposition_II_6_4_additive (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A] :
    StableClasses hx₀ hy₀ ≃+ StableClasses (suspBase A hx₀) (suspBase A hy₀) :=
  StableClasses.suspendEquiv A

variable (hx₀ hy₀)

/-- **Display II(6.5)**, p. 143, with the group structure: the suspension isomorphism
`ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` is an isomorphism of groups. -/
def display_II_6_5_additive (n : ℤ) :
    GradedStableClasses hx₀ hy₀ n ≃+ GradedStableClasses hx₀ (trivialBase 1 hy₀) (n + 1) :=
  gradedSuspendRightHom hx₀ hy₀ n

/-- **Display II(6.6)**, p. 143, with the group structure: the suspension isomorphism
`ω_Gᵐ(X; Y) ≅ ω_G^{m+1}(S¹ ∧ X; Y)` is an isomorphism of groups, where `ω_Gᵐ = ω_{-m}ᴳ`; it is
written for `n = -(m + 1)`. -/
def display_II_6_6_additive (n : ℤ) :
    GradedStableClasses hx₀ hy₀ (n + 1) ≃+ GradedStableClasses (trivialBase 1 hx₀) hy₀ n :=
  gradedSuspendLeftHom hx₀ hy₀ n

variable {hx₀ hy₀}

/-! ### The exact sequences of a mapping cone, p. 142 -/

/-- **Proposition II(6.3)**, p. 142, for the spectrum of spheres: for each pointed `G`-map
`f : X → Y`, each pointed `G`-space `A` and each integer `n` the sequences
`ω_nᴳ(A; X) → ω_nᴳ(A; Y) → ω_nᴳ(A; C(f))` and `ω_nᴳ(C(f); A) → ω_nᴳ(Y; A) → ω_nᴳ(X; A)` are
exact. -/
theorem proposition_II_6_3 {A : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
    {ha₀ : ∀ g : G, g • a₀ = a₀} (f : PointedEquivariantMap G X Y x₀ y₀) (n : ℤ) :
    Function.Exact
      (gradedMapHom (.id G a₀) f n : GradedStableClasses ha₀ hx₀ n →+ GradedStableClasses ha₀ hy₀ n)
      (gradedMapHom (.id G a₀) (MappingCone.incl hx₀ f) n : _ →+
        GradedStableClasses ha₀ (MappingCone.smul_base hx₀ f) n) ∧
    Function.Exact
      (gradedMapHom (MappingCone.incl hx₀ f) (.id G a₀) n :
        GradedStableClasses (MappingCone.smul_base hx₀ f) ha₀ n →+ GradedStableClasses hy₀ ha₀ n)
      (gradedMapHom f (.id G a₀) n : _ →+ GradedStableClasses hx₀ ha₀ n) :=
  ⟨graded_exact_right f n, graded_exact_left f n⟩

/-! ### Homology theories, p. 144–146 -/

section Theories

open CategoryTheory

universe u v w t

/-- **Definition II(6.7)**, p. 144: an (unstable) equivariant homology theory on a full subcategory
`C` of the category of pointed `G`-spaces, for example the category `PointedGSpace.isGComplex G` of
pointed `G`-complexes. -/
abbrev definition_II_6_7 {G : Type v} [Group G] (C : ObjectProperty (PointedGSpace.{u} G)) :=
  UnstableHomologyTheory.{u, v, w} C

/-- **An (unstable) equivariant cohomology theory**, p. 145, on a full subcategory `C` of the
category of pointed `G`-spaces. -/
abbrev definition_II_6_7_cohomology {G : Type v} [Group G]
    (C : ObjectProperty (PointedGSpace.{u} G)) :=
  UnstableCohomologyTheory.{u, v, w} C

/-- **Definition II(6.8)**, p. 144–145: a (stable) equivariant homology theory graded over the
abelian group `A` with homomorphisms `R(G) → A` and `ℤ → A`. -/
abbrev definition_II_6_8 {G : Type v} [Group G] [Finite G]
    (C : ObjectProperty (PointedGSpace.{u} G)) (A : Type t) [AddCommGroup A] :=
  StableHomologyTheory.{u, v, w} C A

/-- **Axiom (i) of II(6.8)**, p. 144: for each `a ∈ A` the functors `h_{a+n}`, `n ∈ ℤ`, form an
unstable homology theory. -/
def definition_II_6_8_unstable {G : Type v} [Group G] [Finite G]
    {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type t} [AddCommGroup A]
    (T : definition_II_6_8.{u, v, w} C A) (a : A) : definition_II_6_7.{u, v, w} C :=
  T.unstable a

/-- **Stable homotopy is a homology theory in `Y`**, p. 141 and 145: the functors
`Y ↦ ω_nᴳ(A; Y)` with the suspension isomorphisms (6.5) form an unstable homology theory. -/
def homology_II_6 {G : Type v} [Group G] (C : ObjectProperty (PointedGSpace.{u} G))
    (A : PointedGSpace.{u} G) : definition_II_6_7.{u, v, max u v} C :=
  stableHomotopyHomology C A

/-- **Stable homotopy is a cohomology theory in `X`**, p. 141 and 145: the functors
`X ↦ ω_Gⁿ(X; A)` with the suspension isomorphisms (6.6) form an unstable cohomology theory. -/
def cohomology_II_6 {G : Type v} [Group G] (C : ObjectProperty (PointedGSpace.{u} G))
    (A : PointedGSpace.{u} G) : definition_II_6_7_cohomology.{u, v, max u v} C :=
  stableHomotopyCohomology C A

end Theories

end TomDieck
