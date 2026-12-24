module

public import TopComb.EquivariantHomotopy.AdmissibleStable.Cofinal
public import TopComb.EquivariantHomotopy.AdmissibleStable.Restriction

/-!
# tom Dieck, Chapter II, Section 6: stable homotopy groups for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 139–146.

For a compact Lie group `G` the group `ω₀ᴳ(X; Y)` is the direct limit of the pointed homotopy sets
`[S^V ∧ X, S^V ∧ Y]⁰_G` over the continuous complex `G`-modules `V`. This module states the
definition of p. 140, the groups `ω_nᴳ(X; Y)` of p. 140–141, the exact sequences (6.3), the
suspension isomorphisms (6.4)–(6.6), Remark (i) of p. 143 on restricted classes of representations,
and that stable homotopy is a homology theory in `Y` and a cohomology theory in `X`, all for the
spectrum of spheres `S^V`.

Here `ω₀ᴳ(X; Y)` is `TopComb.StableClassesOver (continuous G) hx₀ hy₀`, where
`TopComb.AdmissibleReps.continuous G` is the class of the continuous representations, and `hx₀` and
`hy₀` state that the base points are fixed by `G`. The statements hold for each topological group
`G`, except the countability of the direct system, for which `G` is compact with a countable basis
of the topology, as a compact Lie group is.
The spaces `X` and `Y` have actions of `G` by arbitrary maps; the continuity of the actions is not
used. The statements for an abstract group, without a condition of continuity, are in
`TomDieck.ChapterII.Section6Stable` and `TomDieck.ChapterII.Section6Theories`.
-/

@[expose] public section

noncomputable section

open Topology OnePoint TauCeti TopComb TopComb.AdmissibleReps

namespace TomDieck

universe u v v'

variable {G : Type v} [Group G] [TopologicalSpace G] {X Y X' Y' : Type*} [TopologicalSpace X]
  [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y]
  {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-! ### The direct limit, p. 140 -/

/-- **The group `ω₀ᴳ(X; Y)`**, p. 140, for a topological group `G`, in particular for a compact Lie
group: the direct limit of the sets `[S^V ∧ X, S^V ∧ Y]⁰_G` over the continuous complex
representations `V` of `G`. -/
abbrev stableGroup_II_6_lie (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) : Type _ :=
  StableClassesOver (continuous G) hx₀ hy₀

/-- **The meaning of the direct limit** `ω₀ᴳ(X; Y)`, p. 140: the elements of
`[S^V ∧ X, S^V ∧ Y]⁰_G`, for a continuous representation `V`, represent elements of `ω₀ᴳ(X; Y)`;
each element is represented; `c` and `b_{W,V} c` represent the same element; and `c` and `d`
represent the same element if and only if they become equal in `[S^W ∧ X, S^W ∧ Y]⁰_G` for a
continuous representation `W`. -/
theorem definition_II_6_stable_lie :
    (∀ z : stableGroup_II_6_lie hx₀ hy₀, ∃ (V : ComplexRep G) (hV : V ∈ continuous G)
      (c : RepClasses hx₀ hy₀ V), stableClassOver hV c = z) ∧
    (∀ {U V W : ComplexRep G} (hW : W ∈ continuous G) (e : (U.prod V).Iso W)
      (c : RepClasses hx₀ hy₀ V), stableClassOver hW (stab e.toEquiv e.map_smul c) =
        stableClassOver (right_mem e hW) c) ∧
    ∀ {V V' : ComplexRep G} (hV : V ∈ continuous G) (hV' : V' ∈ continuous G)
      (c : RepClasses hx₀ hy₀ V) (d : RepClasses hx₀ hy₀ V'),
      stableClassOver hV c = stableClassOver hV' d ↔
        ∃ (U U' W : ComplexRep G) (_ : W ∈ continuous G) (e : (U.prod V).Iso W)
          (e' : (U'.prod V').Iso W),
          stab e.toEquiv e.map_smul c = stab e'.toEquiv e'.map_smul d :=
  ⟨fun z ↦ by
    induction z using stableClassOver_induction with | _ V hV c
    exact ⟨V, hV, c, rfl⟩, stableClassOver_stab, fun _ _ _ _ ↦ stableClassOver_eq_iff⟩

/-- The condition on the representations in `definition_II_6_stable_lie`: `V` is a continuous
representation, that is, the map `G × V → V` is continuous. -/
theorem representations_II_6_lie (V : ComplexRep G) :
    V ∈ continuous G ↔ Continuous fun p : G × V ↦ p.1 • p.2 :=
  mem_continuous_iff.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- **The direct limit over a directed set**, p. 140, for a compact Lie group `G`: there are
continuous representations `V_0, V_1, …` with `V_{i+1} ≅ V_i ⊕ W_i`, such that each continuous
representation is a direct summand of some `V_i`. The elements of `ω₀ᴳ(X; Y)` are represented over
the `V_i`, and two elements of `[S^{V_i} ∧ X, S^{V_i} ∧ Y]⁰_G` which represent the same element
become equal in some `[S^{V_j} ∧ X, S^{V_j} ∧ Y]⁰_G`. Of the Lie group only the charts are used. -/
theorem limit_II_6_lie [IsTopologicalGroup G] [CompactSpace G] (E : Type*) [TopologicalSpace E]
    [SecondCountableTopology E] [ChartedSpace E G] :
    ∃ (V W : ℕ → ComplexRep G) (hV : ∀ i, V i ∈ continuous G),
      (∀ i, Nonempty (((V i).prod (W i)).Iso (V (i + 1)))) ∧
      (∀ U : ComplexRep G, U ∈ continuous G → ∃ (i : ℕ) (R : ComplexRep G),
        Nonempty ((R.prod U).Iso (V i))) ∧
      (∀ z : stableGroup_II_6_lie hx₀ hy₀, ∃ (i : ℕ) (c : RepClasses hx₀ hy₀ (V i)),
        stableClassOver (hV i) c = z) ∧
      ∀ (i : ℕ) (c d : RepClasses hx₀ hy₀ (V i)),
        (stableClassOver (hV i) c : stableGroup_II_6_lie hx₀ hy₀) = stableClassOver (hV i) d →
          ∃ (j : ℕ) (U : ComplexRep G) (e : (U.prod (V i)).Iso (V j)),
            stab e.toEquiv e.map_smul c = stab e.toEquiv e.map_smul d := by
  obtain ⟨c⟩ := nonempty_cofinalSequence_of_chartedSpace G E
  exact ⟨c.V, c.W, c.mem_class, fun i ↦ ⟨⟨c.iso i, c.iso_smul i⟩⟩, fun _ ↦ c.exists_iso,
    StableClassesOver.exists_cofinal_eq c, fun _ _ _ ↦ StableClassesOver.exists_cofinal_stab_eq c⟩

/-- **The abelian group** `ω₀ᴳ(X; Y)`, p. 140: the canonical map from the abelian group
`[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G` to `ω₀ᴳ(X; Y)` is a homomorphism for each continuous
representation `V`, and each two elements of `ω₀ᴳ(X; Y)` are in the image of such a map. -/
theorem group_II_6_lie :
    (∀ (V : ComplexRep G) (hV : V ∈ continuous G)
      (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)),
      (stableClassOver (V := (ComplexRep.line G).prod V) (line_prod_mem hV) (c + d) :
        stableGroup_II_6_lie hx₀ hy₀) =
          stableClassOver (V := (ComplexRep.line G).prod V) (line_prod_mem hV) c +
            stableClassOver (V := (ComplexRep.line G).prod V) (line_prod_mem hV) d) ∧
    ∀ z w : stableGroup_II_6_lie hx₀ hy₀, ∃ (V : ComplexRep G) (hV : V ∈ continuous G)
      (c d : RepClasses hx₀ hy₀ ((ComplexRep.line G).prod V)),
      stableClassOver (line_prod_mem hV) c = z ∧ stableClassOver (line_prod_mem hV) d = w :=
  ⟨fun _ hV c d ↦ stableClassOver_add hV c d, exists_stableClassOver_eq₂⟩

/-- **The comparison for finite groups**: for a discrete group, in particular for a finite group,
`ω₀ᴳ(X; Y)` is the group `TopComb.StableClasses` of `TomDieck.ChapterII.Section6Stable`. -/
def comparison_II_6_lie [DiscreteTopology G] :
    stableGroup_II_6_lie hx₀ hy₀ ≃+ StableClasses hx₀ hy₀ :=
  StableClassesOver.discreteEquiv

/-! ### The groups `ω_nᴳ(X; Y)`, p. 140–141 -/

/-- **The groups `ω_nᴳ(X; Y)`**, p. 140–141, for the continuous representations of `G`:
`ω₀ᴳ(S^n ∧ X; Y)` for `n ≥ 0` and `ω₀ᴳ(X; S^{-n} ∧ Y)` for `n < 0`. The group `ω_Gⁿ(X; Y)` is the
group for `-n`. -/
abbrev gradedGroup_II_6_lie (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) (n : ℤ) :
    Type _ := GradedStableClassesOver (continuous G) hx₀ hy₀ n

/-- **Naturality**, p. 141: pointed `G`-maps `α : X' → X` and `β : Y → Y'` induce a homomorphism
`ω_nᴳ(X; Y) → ω_nᴳ(X'; Y')`. -/
def functoriality_II_6_lie (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ) :
    gradedGroup_II_6_lie hx₀ hy₀ n →+ gradedGroup_II_6_lie hx₀' hy₀' n :=
  GradedStableClassesOver.mapHom α β n

/-- The homomorphisms of `functoriality_II_6_lie` depend only on the homotopy classes. -/
theorem functoriality_II_6_homotopic_lie {α α' : PointedEquivariantMap G X' X x₀' x₀}
    {β β' : PointedEquivariantMap G Y Y' y₀ y₀'} (hα : PointedEquivariantHomotopic α α')
    (hβ : PointedEquivariantHomotopic β β') (n : ℤ) :
    (functoriality_II_6_lie α β n : gradedGroup_II_6_lie hx₀ hy₀ n →+
      gradedGroup_II_6_lie hx₀' hy₀' n) = functoriality_II_6_lie α' β' n :=
  GradedStableClassesOver.mapHom_congr hα hβ n

/-- **Restriction to a subgroup**, p. 146, and more generally along a continuous homomorphism
`φ : H → G`, for spaces with actions of `G` and `H` such that `h • x = φ(h) • x`: a stable `G`-map
is a stable `H`-map. -/
def restriction_II_6_lie {H : Type v'} [Group H] [TopologicalSpace H] (φ : H →* G)
    (hφ : Continuous φ) [MulAction H X] [MulAction H Y] (hX : ∀ (h : H) (x : X), h • x = φ h • x)
    (hY : ∀ (h : H) (y : Y), h • y = φ h • y) (hx₀' : ∀ h : H, h • x₀ = x₀)
    (hy₀' : ∀ h : H, h • y₀ = y₀) :
    stableGroup_II_6_lie hx₀ hy₀ →+ stableGroup_II_6_lie hx₀' hy₀' :=
  StableClassesOver.resHomContinuous φ hX hY hφ

/-! ### The exact sequences of a mapping cone, p. 142 -/

/-- **Proposition II(6.3)**, p. 142, for the spectrum of spheres and the continuous representations
of `G`: for each pointed `G`-map `f : X → Y`, each pointed `G`-space `A` and each integer `n` the
sequences `ω_nᴳ(A; X) → ω_nᴳ(A; Y) → ω_nᴳ(A; C(f))` and `ω_nᴳ(C(f); A) → ω_nᴳ(Y; A) → ω_nᴳ(X; A)`
are exact. -/
theorem proposition_II_6_3_lie {A : Type*} [TopologicalSpace A] [MulAction G A] {a₀ : A}
    {ha₀ : ∀ g : G, g • a₀ = a₀} (f : PointedEquivariantMap G X Y x₀ y₀) (n : ℤ) :
    Function.Exact
      (functoriality_II_6_lie (.id G a₀) f n :
        gradedGroup_II_6_lie ha₀ hx₀ n →+ gradedGroup_II_6_lie ha₀ hy₀ n)
      (functoriality_II_6_lie (.id G a₀) (MappingCone.incl hx₀ f) n : _ →+
        gradedGroup_II_6_lie ha₀ (MappingCone.smul_base hx₀ f) n) ∧
    Function.Exact
      (functoriality_II_6_lie (MappingCone.incl hx₀ f) (.id G a₀) n :
        gradedGroup_II_6_lie (MappingCone.smul_base hx₀ f) ha₀ n →+ gradedGroup_II_6_lie hy₀ ha₀ n)
      (functoriality_II_6_lie f (.id G a₀) n : _ →+ gradedGroup_II_6_lie hx₀ ha₀ n) :=
  ⟨GradedStableClassesOver.exact_right f n, GradedStableClassesOver.exact_left f n⟩

/-! ### The suspension isomorphisms, p. 143 -/

/-- **Proposition II(6.4)**, p. 143, for the spectrum of spheres and the continuous representations
of `G`: for each continuous real representation `A` the suspension homomorphism
`σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` is an isomorphism. -/
theorem proposition_II_6_4_lie (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A] [ContinuousSMul G A] :
    Function.Bijective (StableClassesOver.suspendHom A :
      stableGroup_II_6_lie hx₀ hy₀ →+
        stableGroup_II_6_lie (suspBase A hx₀) (suspBase A hy₀)) :=
  StableClassesOver.bijective_suspendHom memReal_continuous

/-- The homomorphism `σ_A` of (6.4) on representatives, p. 143: the class of
`f : S^V ∧ X → S^V ∧ Y` is sent to the class of the map `S^V ∧ S^A ∧ X → S^V ∧ S^A ∧ Y` which on
each `S^V ∧ {a} ∧ X` is `f`. -/
theorem description_II_6_4_lie {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] {V : ComplexRep G} (hV : V ∈ continuous G)
    (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) :
    ∃ f' : PointedEquivariantMap G (RepSuspension G V (suspBase A hx₀))
        (RepSuspension G V (suspBase A hy₀)) Smash.base Smash.base,
      StableClassesOver.suspendHom A (stableClassOver hV (.mk f) : stableGroup_II_6_lie hx₀ hy₀) =
        (stableClassOver hV (.mk f') :
          stableGroup_II_6_lie (suspBase A hx₀) (suspBase A hy₀)) ∧
      ∀ (a : A) z, f'.1 (insertPoint hx₀ a z) = insertPoint hy₀ a (f.1 z) :=
  ⟨suspendMap A f, StableClassesOver.suspendHom_stableClassOver A hV _, suspendMap_insertPoint f⟩

variable (hx₀ hy₀) in
/-- **Display II(6.5)**, p. 143, for the continuous representations of `G`: the suspension
isomorphism `ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` of groups for each integer `n`. -/
def display_II_6_5_lie (n : ℤ) :
    gradedGroup_II_6_lie hx₀ hy₀ n ≃+ gradedGroup_II_6_lie hx₀ (trivialBase 1 hy₀) (n + 1) :=
  GradedStableClassesOver.suspendRight (continuous G) hx₀ hy₀ n

variable (hx₀ hy₀) in
/-- **Display II(6.6)**, p. 143, for the continuous representations of `G`: the suspension
isomorphism `ω_Gᵐ(X; Y) ≅ ω_G^{m+1}(S¹ ∧ X; Y)` of groups, where `ω_Gᵐ = ω_{-m}ᴳ`; it is written for
`n = -(m + 1)`. -/
def display_II_6_6_lie (n : ℤ) :
    gradedGroup_II_6_lie hx₀ hy₀ (n + 1) ≃+ gradedGroup_II_6_lie (trivialBase 1 hx₀) hy₀ n :=
  GradedStableClassesOver.suspendLeft (continuous G) hx₀ hy₀ n

/-- **Remark (i)**, p. 143, for the spectrum of spheres: for a class `𝒜` of representations which is
closed under direct sums, subrepresentations and isomorphisms and contains the trivial
representation `ℂ`, Proposition (6.4) holds for the complex representations `A` of the class `𝒜`. -/
theorem remark_II_6_i_lie {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X]
    {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    {hy₀ : ∀ g : G, g • y₀ = y₀} (𝒜 : AdmissibleReps G) {A : ComplexRep G} (hA : A ∈ 𝒜) :
    Function.Bijective (StableClassesOver.suspendHom A : StableClassesOver 𝒜 hx₀ hy₀ →+
      StableClassesOver 𝒜 (suspBase A hx₀) (suspBase A hy₀)) :=
  StableClassesOver.bijective_suspendHom_of_complex hA

/-! ### Homology theories, p. 144–145 -/

section Theories

open CategoryTheory

variable {G : Type v} [Group G] [TopologicalSpace G] (C : ObjectProperty (PointedGSpace.{u} G))
  (A : PointedGSpace.{u} G)

/-- **Stable homotopy is a homology theory in `Y`**, p. 141 and 144, for the continuous
representations of `G`: the functors `Y ↦ ω_nᴳ(A; Y)` with the suspension isomorphisms (6.5) form an
unstable homology theory in the sense of (6.7). -/
def homology_II_6_lie : UnstableHomologyTheory.{u, v, max u v} C :=
  stableHomologyOver (continuous G) C A

/-- **Stable homotopy is a cohomology theory in `X`**, p. 141 and 145, for the continuous
representations of `G`: the functors `X ↦ ω_Gⁿ(X; A)` with the suspension isomorphisms (6.6) form an
unstable cohomology theory. -/
def cohomology_II_6_lie : UnstableCohomologyTheory.{u, v, max u v} C :=
  stableCohomologyOver (continuous G) C A

end Theories

end TomDieck
