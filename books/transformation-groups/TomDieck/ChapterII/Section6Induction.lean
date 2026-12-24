module

public import TopComb.EquivariantHomotopy.StableTheory.InducedModules
public import TopComb.EquivariantHomotopy.StableTheory.InducedUnstable

/-!
# tom Dieck, Chapter II, Section 6: change of groups in stable equivariant homotopy

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 146–149.

Let `H` be a subgroup of the finite group `G`. This module states the isomorphisms
`ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` of (6.9) and `ω₀ᴳ(X; G₊ ∧_H Y) ≅ ω₀ᴴ(X; Y)` of (6.12), the map
`j : G₊ ∧_H B → Top_H(G, B)` of (6.11), and, for finite groups, the map `w` of (6.13) and the
theorem of Wirthmüller (6.14).

`G₊ ∧_H X` is `TopComb.PointedInduced x₀`, with the points `[g, x] = PointedInduced.mk g x`, and
`Top_H(G, B)` is `TopComb.Coinduced H B`. The restriction to `H` of a pointed `G`-space is the same
space; that the base point is fixed by `H` is `TopComb.resFix H hx₀`. A representation `V` is
sufficiently large for `G`-complexes of dimension at most `N` if `TopComb.IsLargeRep G V N` holds.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti TopComb Module

namespace TomDieck

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G}

/-! ### Maps out of an induced space, p. 146 -/

section Domain

variable {X Y : Type*} [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X] {x₀ : X}
  {hx₀ : ∀ h : H, h • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **Restricted representations are cofinal**, p. 146: each complex representation of the subgroup
`H` of a finite group `G` is a direct summand of the restriction to `H` of a representation of
`G`. -/
theorem restricted_II_6 [Finite G] (U : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction H U] [SMulCommClass H ℂ U] :
    ∃ (V : ComplexModule G) (U' : ComplexModule H) (φ : (U'.Space × U) ≃ₗ[ℂ] V.Space),
      ∀ (h : H) p, φ (h • p) = h • φ p :=
  exists_restricted_summand U

/-- **The bijection before II(6.9)**, p. 146: restriction to `H` followed by the map induced by
`i : S^V ∧ X → S^V ∧ (G₊ ∧_H X)`, `(v, x) ↦ (v, [e, x])`, is a bijection
`[S^V ∧ (G₊ ∧_H X), S^V ∧ Y]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`. -/
theorem display_II_6_9_unstable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [ContinuousConstSMul G V] :
    Function.Bijective (inducedRep (H := H) (x₀ := x₀) (hx₀ := hx₀) (hy₀ := hy₀) V) :=
  bijective_inducedRep V

/-- **Display II(6.9)**, p. 146: the isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` for a subgroup `H`
of a finite group `G`, a pointed `H`-space `X` and a pointed `G`-space `Y`. -/
def display_II_6_9 [Finite G] :
    (StableClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) ≃+
      StableClasses hx₀ (resFix H hy₀) :=
  StableClasses.inducedEquiv

/-- The isomorphism (6.9) is restriction to `H` followed by the map of `i(x) = [e, x]`. -/
theorem description_II_6_9 [Finite G]
    (z : StableClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (display_II_6_9 z : StableClasses hx₀ (resFix H hy₀)) =
      StableClasses.map (inducedUnit x₀) (.id H y₀) (StableClasses.res H z) := rfl

end Domain

/-! ### The map `j`, p. 147 -/

/-- **Display II(6.11)**, p. 147: there is a pointed `G`-map `j : G₊ ∧_H B → Top_H(G, B)` with
`j[g, b](g₁) = g₁gb` for `g₁g ∈ H` and `j[g, b](g₁) = *` otherwise. -/
theorem display_II_6_11 {B : Type*} [TopologicalSpace B] [MulAction H B] [ContinuousConstSMul H B]
    {b₀ : B} (hb₀ : ∀ h : H, h • b₀ = b₀) :
    ∃ j : PointedEquivariantMap G (PointedInduced (H := H) b₀) (Coinduced H B)
        PointedInduced.base (Coinduced.constPt H b₀ hb₀),
      (∀ (g g₁ : G) (b : B) (h : g₁ * g ∈ H),
        j.1 (PointedInduced.mk g b) g₁ = (⟨g₁ * g, h⟩ : H) • b) ∧
      ∀ (g g₁ : G) (b : B), g₁ * g ∉ H → j.1 (PointedInduced.mk g b) g₁ = b₀ :=
  ⟨inducedToCoinduced hb₀, fun _ _ b h ↦ inducedToCoinduced_of_mem hb₀ h b,
    fun _ _ b h ↦ inducedToCoinduced_of_notMem hb₀ h b⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **Large representations**, p. 147: for each integer `N` there is a complex representation `V` of
the finite group `G` with `dim V^H > N + 1` for all `H` and `dim V^K > N + 1 + dim V^H` for all
`K < H`, and each sum `U ⊕ V` with an arbitrary representation `U` has this property. -/
theorem large_II_6 [Finite G] (N : ℕ) :
    ∃ V : ComplexModule G, IsLargeRep G V.Space N ∧
      ∀ U : ComplexModule G, IsLargeRep G (U.Space × V.Space) N := by
  obtain ⟨V, hV⟩ := exists_isLargeRep G N
  exact ⟨V, hV, fun U ↦ hV.prod⟩

section Target

variable [Finite G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀}

section Large

variable [ContinuousSMul G X] [ContinuousSMul H Y] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [SMulCommClass G ℝ V]

/-- **The map** `j_*`, p. 147: for a pointed `G`-complex `X` of dimension at most `N`, a pointed
`H`-complex `Y` and a representation `V` which is large with respect to `N`, the map
`j_* : [S^V ∧ X, G₊ ∧_H (S^V ∧ Y)]⁰_G → [S^V ∧ X, Top_H(G, S^V ∧ Y)]⁰_G` is bijective. -/
theorem bijective_II_6_11 {N : ℕ} (KX : RelGCWComplex G (univ : Set X) {x₀})
    (hX : KX.DimLE fun _ ↦ (N : ℕ∞)) (KY : RelGCWComplex H (univ : Set Y) {y₀})
    (hV : IsLargeRep G V N) :
    have := continuousConstSMul_of_complex (G := G) V
    have := continuousConstSMul_repSuspension (G := G) hy₀ V
    Function.Bijective (pointedPostcomp (X := RepSuspension G V hx₀) (x₀ := Smash.base)
      (inducedToCoinduced (G := G) (B := RepSuspension H V hy₀) Smash.smul_base)) :=
  bijective_postcomp_inducedToCoinduced KX hX KY hV

/-- **Proposition II(6.12)**, p. 148, first statement: for a finite group `G`, a pointed `G`-complex
`X` of dimension at most `N`, a pointed `H`-complex `Y` and a representation `V` which is large with
respect to `N`, restriction to `H` followed by the map of `p : S^V ∧ (G₊ ∧_H Y) → S^V ∧ Y` is a
bijection `[S^V ∧ X, S^V ∧ (G₊ ∧_H Y)]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`. -/
theorem proposition_II_6_12 {N : ℕ} (KX : RelGCWComplex G (univ : Set X) {x₀})
    (hX : KX.DimLE fun _ ↦ (N : ℕ∞)) (KY : RelGCWComplex H (univ : Set Y) {y₀})
    (hV : IsLargeRep G V N) :
    Function.Bijective (projectedRep (H := H) (hx₀ := hx₀) (hy₀ := hy₀) V) :=
  bijective_projectedRep_of_isLargeRep KX hX KY hV

end Large

variable [ContinuousConstSMul G X] [ContinuousConstSMul H Y]

/-- **Proposition II(6.12)**, p. 148, second statement: the isomorphism
`ω₀ᴳ(X; G₊ ∧_H Y) ≅ ω₀ᴴ(X; Y)`. It holds for each pointed `G`-space `X` and each pointed `H`-space
`Y`. -/
def proposition_II_6_12_stable :
    (StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀))) ≃+
      StableClasses (resFix H hx₀) hy₀ :=
  StableClasses.projectedEquiv

/-- The isomorphism (6.12) is induced by the maps of `proposition_II_6_12`. -/
theorem description_II_6_12 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (c : RepClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) V) :
    (proposition_II_6_12_stable (stableClass c) : StableClasses (resFix H hx₀) hy₀) =
      stableClass (projectedRep V c) :=
  StableClasses.projectedHom_stableClass c

/-- **The transformation** `w` **of II(6.13)**, p. 148, for a finite group `G`:
`w : ω₀ᴴ(X; Y) → ω₀ᴳ(X; G₊ ∧_H Y)`, defined with the Pontrjagin–Thom map of the orbit `G/H` in the
representation `ℂ^{G/H}`. -/
def display_II_6_13 : StableClasses (resFix H hx₀) hy₀ →
    StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  StableClasses.wirthmuller H

/-- **Proposition II(6.14)**, p. 148, for a finite group `G`: `w` is an isomorphism. -/
theorem proposition_II_6_14 : ∃ e : StableClasses (resFix H hx₀) hy₀ ≃+
    StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)), ∀ z, e z =
      display_II_6_13 z :=
  ⟨StableClasses.wirthmullerEquiv, StableClasses.wirthmullerEquiv_apply⟩

/-- **The map** `w` **is inverse to the isomorphism (6.12)**, p. 148–149. -/
theorem inverse_II_6_14 (z : StableClasses (resFix H hx₀) hy₀) :
    proposition_II_6_12_stable (display_II_6_13 (hx₀ := hx₀) z) = z :=
  StableClasses.projectedEquiv_wirthmuller z

/-- **Naturality of (6.12) and (6.13)**, p. 148: the isomorphism (6.12) and the map `w` are natural
in `X` and in `Y`. -/
theorem naturality_II_6_13 {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X']
    [ContinuousConstSMul G X'] {x₀' : X'} {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y']
    [MulAction H Y'] [ContinuousConstSMul H Y'] {y₀' : Y'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
    (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap H Y Y' y₀ y₀') :
    (∀ z : StableClasses hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)),
      (proposition_II_6_12_stable (StableClasses.map α (inducedMap (G := G) β) z :
        StableClasses hx₀' (PointedInduced.smul_base (H := H) (x₀ := y₀'))) :
          StableClasses (resFix H hx₀') hy₀') =
        StableClasses.map (α.res H) β
          (proposition_II_6_12_stable z : StableClasses (resFix H hx₀) hy₀)) ∧
    ∀ z : StableClasses (resFix H hx₀) hy₀,
      display_II_6_13 (hx₀ := hx₀') (StableClasses.map (α.res H) β z :
        StableClasses (resFix H hx₀') hy₀') =
          StableClasses.map α (inducedMap (G := G) β) (display_II_6_13 (hx₀ := hx₀) z) :=
  ⟨StableClasses.projectedEquiv_map α β, StableClasses.wirthmuller_map α β⟩

end Target

end TomDieck
