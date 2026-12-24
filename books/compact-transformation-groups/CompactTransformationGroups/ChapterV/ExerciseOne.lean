module

public import TopComb.TransformationGroups.ExercisesVOneMonodromyClasses

/-!
# Exercise V.1: `O(n)`-spaces over `D³ × S¹`

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercise V.1 (p. 293): `O(n)`-spaces over `D³ × S¹` with isotropy type `O(n - 1)` on
`S² × S¹` and `O(n - 2)` on the interior, classified by the regular and singular bundles `ρ` and
`σ`, and the set `π₀Γ(η|B₁)` of Theorem V.6.1.

Encodings, as in `CompactTransformationGroups/ChapterV/SecondClassification.lean`: `D³ × S¹` is
`TopComb.SolidTorus` (closed unit ball of `ℝ³` times `Circle`), with boundary
`TopComb.SolidTorusBoundary` (`S² × S¹`) and the radial collar `TopComb.solidTorusCollar`, whose
`X₁ = c.regular` is `{‖y‖ ≤ 3/4} × S¹`. `O(n - 1) ⊆ O(n)` is the isotropy group of `e₀`
(`TopComb.orthogonalStabilizer n 1`) and `O(n - 2)` that of `e₀, e₁`; the orbit structure is
`TopComb.solidTorusOrbitType n`. An `O(n)`-space over `D³ × S¹` is a Hausdorff `O(n)`-space `W`
with `s : TopComb.SpaceOver (TopComb.solidTorusOrbitType n) W`. "`ρ` trivial"
(`TopComb.RegularBundleTrivial`) means that the part of `W` over `X₁` is equivalent over `X₁` to
the product `O(n)/O(n - 2) × X₁`, and "`σ` trivial" (`TopComb.SingularBundleTrivial`) that the part
over `S² × S¹` is equivalent over `S² × S¹` to `O(n)/O(n - 1) × (S² × S¹)`. `Y(ρ, τᵣ)`
(`TopComb.solidTorusModel hn r`) is the space of Theorem V.6.1 for the trivial `ρ` and the section
`(y, z) ↦ zʳ` of `η|B₁`, under the identification `N ⧸ S ≅ S¹` (`TopComb.lineCoordHomeomorph`).
The twisted principal `N`-bundle `P₁` over `X₁` (`TopComb.TwistedPrincipal`) is the mapping torus
of the reflection `m` (`e₁ ↦ -e₁`, `TopComb.flipClass`) times the ball, and `Y(P₁, τ₊)`,
`Y(P₁, τ₋)` (`TopComb.twistedModel hn 1 _`, `TopComb.twistedModel hn (-1) _`) are the spaces of
Theorem V.6.1 for `P₁` and the sections of `η|B₁` which, over the double cover
`(y, u) ↦ (y, u²)` of `S² × S¹`, are `[1, (c(y, u), 1)]` and `[R(e^{iπ/2}), (c(y, u), 1)]`.
-/

@[expose] public section

open Matrix TopComb

namespace CompactTransformationGroups

variable {n : ℕ} (hn : 2 ≤ n)

/-- **Exercise V.1, the spaces with trivial regular bundle** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise V.1 (p. 293)). For `2 ≤ n`, the models `Y(ρ, τ₀)` and
`Y(ρ, τ₁)` are `O(n)`-spaces over `D³ × S¹` with trivial regular bundle `ρ`, with `σ` trivial for
`Y(ρ, τ₀)` and not trivial for `Y(ρ, τ₁)`; and every `O(n)`-space over `D³ × S¹` with isotropy
type `O(n - 1)` on `S² × S¹`, `O(n - 2)` on the interior and trivial `ρ` is equivalent over
`D³ × S¹` to `Y(ρ, τ₀)` exactly when `σ` is trivial, and to `Y(ρ, τ₁)` exactly when `σ` is not
trivial. -/
theorem exercise_V_1_regularBundleTrivial :
    (RegularBundleTrivial (solidTorusModel hn 0).space ∧
      RegularBundleTrivial (solidTorusModel hn 1).space) ∧
    (SingularBundleTrivial (solidTorusModel hn 0).space ∧
      ¬ SingularBundleTrivial (solidTorusModel hn 1).space) ∧
    ∀ {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
      (s : SpaceOver (solidTorusOrbitType n) W), RegularBundleTrivial s →
      (s.Equivalent (solidTorusModel hn 0).space ↔ SingularBundleTrivial s) ∧
        (s.Equivalent (solidTorusModel hn 1).space ↔ ¬ SingularBundleTrivial s) :=
  ⟨⟨regularBundleTrivial_solidTorusModel hn 0, regularBundleTrivial_solidTorusModel hn 1⟩,
    ⟨singularBundleTrivial_solidTorusModel_zero hn,
      not_singularBundleTrivial_solidTorusModel_one hn⟩,
    fun _ h => equivalent_solidTorusModel_iff hn h⟩

/-- **Exercise V.1, `π₀Γ(η|B₁)` is infinite** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.1 (p. 293), last part). For `2 ≤ n` and the trivial regular bundle
`P = N × X₁`, the set `π₀Γ(η|B₁)` of homotopy classes of reductions of `ρ|B₁` to
`S = [N(O(n - 2)) ∩ N(O(n - 1))]/O(n - 2)`, as in Theorem V.6.1, is infinite. -/
theorem exercise_V_1_infinite :
    Infinite (SectionClasses (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
      (regularTopProj solidTorusCollar
        (TrivialPrincipal.hasEquivariantCharts (N := NormalizerQuotient (orthogonalStabilizer n 2))
          (Y := solidTorusCollar.regular)))) :=
  infinite_sectionClasses_solidTorus hn

/-- **Exercise V.1** (Bredon, *Introduction to Compact Transformation Groups*, Exercise V.1
(p. 293)). For `2 ≤ n`, there are precisely four `O(n)`-spaces over `D³ × S¹` with isotropy type
`O(n - 1)` on `S² × S¹` and `O(n - 2)` on the interior, up to equivalence over `D³ × S¹`:
`Y(ρ, τ₀)`, `Y(ρ, τ₁)`, `Y(P₁, τ₊)`, `Y(P₁, τ₋)`. They are pairwise not equivalent, every such
space is equivalent to one of them, and which one is decided by the triviality of `ρ` and of `σ`:
both trivial, only `ρ` trivial, only `σ` trivial, neither trivial, respectively. -/
theorem exercise_V_1 :
    (¬ (solidTorusModel hn 0).space.Equivalent (solidTorusModel hn 1).space ∧
      ¬ (solidTorusModel hn 0).space.Equivalent (twistedModel hn 1 one_inv_circle).space ∧
      ¬ (solidTorusModel hn 0).space.Equivalent
        (twistedModel hn (-1) neg_one_inv_circle).space ∧
      ¬ (solidTorusModel hn 1).space.Equivalent (twistedModel hn 1 one_inv_circle).space ∧
      ¬ (solidTorusModel hn 1).space.Equivalent
        (twistedModel hn (-1) neg_one_inv_circle).space ∧
      ¬ (twistedModel hn 1 one_inv_circle).space.Equivalent
        (twistedModel hn (-1) neg_one_inv_circle).space) ∧
    ∀ {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
      (s : SpaceOver (solidTorusOrbitType n) W),
      (s.Equivalent (solidTorusModel hn 0).space ∨ s.Equivalent (solidTorusModel hn 1).space ∨
        s.Equivalent (twistedModel hn 1 one_inv_circle).space ∨
        s.Equivalent (twistedModel hn (-1) neg_one_inv_circle).space) ∧
      (s.Equivalent (solidTorusModel hn 0).space ↔
        RegularBundleTrivial s ∧ SingularBundleTrivial s) ∧
      (s.Equivalent (solidTorusModel hn 1).space ↔
        RegularBundleTrivial s ∧ ¬ SingularBundleTrivial s) ∧
      (s.Equivalent (twistedModel hn 1 one_inv_circle).space ↔
        ¬ RegularBundleTrivial s ∧ SingularBundleTrivial s) ∧
      (s.Equivalent (twistedModel hn (-1) neg_one_inv_circle).space ↔
        ¬ RegularBundleTrivial s ∧ ¬ SingularBundleTrivial s) := by
  have i0 := (equivalent_solidTorusModels_iff hn (solidTorusModel hn 0).space)
  have i1 := (equivalent_solidTorusModels_iff hn (solidTorusModel hn 1).space)
  have i2 := (equivalent_solidTorusModels_iff hn (twistedModel hn 1 one_inv_circle).space)
  have r0 := regularBundleTrivial_solidTorusModel hn 0
  have r1 := regularBundleTrivial_solidTorusModel hn 1
  have s0 := singularBundleTrivial_solidTorusModel_zero hn
  have s2 := singularBundleTrivial_twistedModel_one hn
  refine ⟨⟨fun h => (i0.2.1.1 h).2 s0, fun h => (i0.2.2.1.1 h).1 r0,
    fun h => (i0.2.2.2.1 h).1 r0, fun h => (i1.2.2.1.1 h).1 r1, fun h => (i1.2.2.2.1 h).1 r1,
    fun h => (i2.2.2.2.1 h).2 s2⟩, ?_⟩
  intro W _ _ _ _ s
  obtain ⟨h0, h1, h2, h3⟩ := equivalent_solidTorusModels_iff hn s
  refine ⟨?_, h0, h1, h2, h3⟩
  by_cases hr : RegularBundleTrivial s <;> by_cases hs : SingularBundleTrivial s
  · exact Or.inl (h0.2 ⟨hr, hs⟩)
  · exact Or.inr (Or.inl (h1.2 ⟨hr, hs⟩))
  · exact Or.inr (Or.inr (Or.inl (h2.2 ⟨hr, hs⟩)))
  · exact Or.inr (Or.inr (Or.inr (h3.2 ⟨hr, hs⟩)))

/-- **Exercise V.1, `π₀Γ(η|B₁)` for the twisted regular bundle** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise V.1 (p. 293)). For `2 ≤ n` and the twisted principal bundle
`P₁` over `X₁`, the set `π₀Γ(η|B₁)` of Theorem V.6.1 has exactly two elements, in contrast with
`TopComb.infinite_sectionClasses_solidTorus` for the trivial bundle. -/
theorem exercise_V_1_twisted_card :
    Nat.card (SectionClasses (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
      (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn))) = 2 :=
  card_sectionClasses_twisted hn

end CompactTransformationGroups
