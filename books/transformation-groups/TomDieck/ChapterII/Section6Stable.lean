module

public import TopComb.EquivariantHomotopy.Stable.Graded

/-!
# tom Dieck, Chapter II, Section 6: stable homotopy sets and the suspension isomorphisms (6.4)–(6.6)

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 139–143.

For pointed `G`-spaces `X` and `Y` the set `ω₀ᴳ(X; Y)` of stable maps is the direct limit of the
pointed homotopy sets `[S^V ∧ X, S^V ∧ Y]⁰_G` over the complex `G`-modules `V`, with the suspension
maps `b_{W,V}` for `U ⊕ V ≅ W`. This module states the independence of `b_{W,V}` of the chosen
isomorphism, the description of the direct limit, Proposition (6.4) for the spectrum of spheres
`S^V`, and the suspension isomorphisms (6.5) and (6.6). The statements hold for an arbitrary group
`G` without topology; for a topological group the complex `G`-modules of the book are the continuous
ones, and for a finite (discrete) group there is no difference.

`[S^V ∧ X, S^V ∧ Y]⁰_G` is `TopComb.RepClasses hx₀ hy₀ V`, `b_{W,V}` is `TopComb.stab φ hφ`, and
`ω₀ᴳ(X; Y)` is `TopComb.StableClasses hx₀ hy₀`; here `hx₀` and `hy₀` state that the base points are
fixed by `G`.
-/

@[expose] public section

noncomputable section

open Topology OnePoint TauCeti TopComb

namespace TomDieck

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

section Limit

variable {U V V' W W' : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W'] [DistribMulAction G W']
  [SMulCommClass G ℂ W']

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] in
/-- **The canonical homeomorphism** `S^{U ⊕ V} ∧ X ≅ S^U ∧ S^V ∧ X`, p. 140: it is a pointed
`G`-homeomorphism and sends `(u, v) ∧ x` to `u ∧ v ∧ x`. -/
theorem sphere_sum_II_6 : ∃ h : RepSuspension₂ G U V hx₀ ≃ₜ RepSuspension G (U × V) hx₀,
    (∀ (u : U) (v : V) (x : X), h (Smash.mk (u : OnePoint U) (Smash.mk (v : OnePoint V) x)) =
      Smash.mk (((u, v) : U × V) : OnePoint (U × V)) x) ∧
    (∀ (g : G) z, h (g • z) = g • h z) ∧ h Smash.base = Smash.base :=
  ⟨sphereSumHomeomorph hx₀ (LinearEquiv.refl ℝ (U × V)), fun u v x ↦
    sphereSumHomeomorph_mk hx₀ (LinearEquiv.refl ℝ (U × V)) (u : OnePoint U) (v : OnePoint V) x,
    sphereSumHomeomorph_smul hx₀ _ fun _ _ ↦ rfl, sphereSumHomeomorph_base hx₀ _⟩

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [FiniteDimensional ℂ W] in
/-- **Independence of `b_{W,V}` of the isomorphism**, p. 140: two isomorphisms `U ⊕ V ≅ W` of
complex `G`-modules define the same map `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^W ∧ X, S^W ∧ Y]⁰_G`. -/
theorem independence_II_6 (φ₀ φ₁ : (U × V) ≃ₗ[ℂ] W)
    (h₀ : ∀ (g : G) p, φ₀ (g • p) = g • φ₀ p) (h₁ : ∀ (g : G) p, φ₁ (g • p) = g • φ₁ p)
    (c : RepClasses hx₀ hy₀ V) : stab φ₀ h₀ c = stab φ₁ h₁ c :=
  stabClasses_eq_of_complex φ₀ φ₁ h₀ h₁ c

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [SMulCommClass G ℂ V'] [SMulCommClass G ℂ W]
  [FiniteDimensional ℂ W'] [SMulCommClass G ℂ W'] in
/-- **Transitivity** `b_{W',W} b_{W,V} = b_{W',V}`, p. 140. -/
theorem transitivity_II_6 {ψ : (V' × W) ≃ₗ[ℂ] W'} (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c : RepClasses hx₀ hy₀ V) :
    stab ψ hψ (stab φ hφ c) = stab (compIso ψ φ) (compIso_smul hψ hφ) c :=
  stab_stab hψ hφ c

/-- **The meaning of the direct limit** `ω₀ᴳ(X; Y)`, p. 140: elements `c ∈ [S^V ∧ X, S^V ∧ Y]⁰_G`
represent elements of `ω₀ᴳ(X; Y)`; each element is represented; if `d = b_{W,V} c`, then `c` and `d`
represent the same element; and `c` and `d` represent the same element only if they become equal
after suspension. -/
theorem definition_II_6_stable :
    (∀ z : StableClasses hx₀ hy₀, ∃ (M : ComplexModule G) (c : RepClasses hx₀ hy₀ M.Space),
      stableClass c = z) ∧
    (∀ (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c : RepClasses hx₀ hy₀ V),
      stableClass (stab φ hφ c) = stableClass c) ∧
    ∀ (c : RepClasses hx₀ hy₀ V) (d : RepClasses hx₀ hy₀ V'), stableClass c = stableClass d ↔
      ∃ (L U U' : ComplexModule G) (φ : (U.Space × V) ≃ₗ[ℂ] L.Space)
        (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (φ' : (U'.Space × V') ≃ₗ[ℂ] L.Space)
        (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p), stab φ hφ c = stab φ' hφ' d :=
  ⟨exists_stableClass_eq, fun _ hφ c ↦ stableClass_stab hφ c, fun _ _ ↦ stableClass_eq_iff⟩

end Limit

/-- **Proposition II(6.4)**, p. 143, for `ω₀ᴳ`: for each real representation `A` the suspension map
`σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` is bijective. -/
theorem proposition_II_6_4 (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A] :
    Function.Bijective (StableClasses.suspend A :
      StableClasses hx₀ hy₀ → StableClasses (suspBase A hx₀) (suspBase A hy₀)) :=
  StableClasses.bijective_suspend A

/-- The map `σ_A` of (6.4) on representatives, p. 143: the class of `f : S^V ∧ X → S^V ∧ Y` is sent
to the class of the map `S^V ∧ S^A ∧ X → S^V ∧ S^A ∧ Y` which on each `S^V ∧ {a} ∧ X` is `f`. -/
theorem description_II_6_4 {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) :
    ∃ f' : PointedEquivariantMap G (RepSuspension G V (suspBase A hx₀))
        (RepSuspension G V (suspBase A hy₀)) Smash.base Smash.base,
      StableClasses.suspend A (stableClass (.mk f) : StableClasses hx₀ hy₀) =
        (stableClass (.mk f') : StableClasses (suspBase A hx₀) (suspBase A hy₀)) ∧
      ∀ (a : A) z, f'.1 (insertPoint hx₀ a z) = insertPoint hy₀ a (f.1 z) :=
  ⟨suspendMap A f, StableClasses.suspend_stableClass A _, suspendMap_insertPoint f⟩

variable (hx₀ hy₀)

/-- **Display II(6.5)**, p. 143: the suspension isomorphism
`σ : ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` for each integer `n`. -/
def display_II_6_5 (n : ℤ) :
    GradedStableClasses hx₀ hy₀ n ≃ GradedStableClasses hx₀ (trivialBase 1 hy₀) (n + 1) :=
  gradedSuspendRight hx₀ hy₀ n

/-- **Display II(6.6)**, p. 143: the suspension isomorphism `ω_Gᵐ(X; Y) ≅ ω_G^{m+1}(S¹ ∧ X; Y)`,
where `ω_Gᵐ = ω_{-m}ᴳ`; it is written for `n = -(m + 1)`. -/
def display_II_6_6 (n : ℤ) :
    GradedStableClasses hx₀ hy₀ (n + 1) ≃ GradedStableClasses (trivialBase 1 hx₀) hy₀ n :=
  gradedSuspendLeft hx₀ hy₀ n

end TomDieck
