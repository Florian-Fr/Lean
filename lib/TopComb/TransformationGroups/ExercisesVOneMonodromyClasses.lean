module

public import TopComb.TransformationGroups.ExercisesVOneMonodromySingular

/-!
# Exercise V.1: the four `O(n)`-spaces over `D³ × S¹`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). For `2 ≤ n`, every `O(n)`-space over `D³ × S¹` with orbit type
`O(n)/O(n - 1)` over `S² × S¹` and `O(n)/O(n - 2)` over the interior is equivalent over
`D³ × S¹` to exactly one of the four models `Y(ρ, τ₀)`, `Y(ρ, τ₁)` (trivial regular bundle) and
`Y(P₁, τ₊)`, `Y(P₁, τ₋)` (twisted regular bundle), and the model is determined by the triviality
of the regular bundle `ρ` and of the singular bundle `σ`.

* `TopComb.equivalent_solidTorusModels_iff`: the four characterizations;
* `TopComb.card_sectionClasses_twisted`: for the twisted regular bundle, `π₀Γ(η|B₁)` has
  exactly two elements.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

section Classification

variable {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]

theorem not_regularBundleTrivial_twistedModel (c : Circle) (hc : c⁻¹ = c) :
    ¬ RegularBundleTrivial (twistedModel hn c hc).space := fun h =>
  not_regularBundleTrivial_and_twisted hn _ ⟨h, regularBundleTwisted_twistedModel hn c hc⟩

/-- **The four `O(n)`-spaces over `D³ × S¹`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise V.1 (p. 293)). For `2 ≤ n`, an `O(n)`-space over `D³ × S¹` with orbit type
`O(n)/O(n - 1)` over `S² × S¹` and `O(n)/O(n - 2)` over the interior is equivalent over
`D³ × S¹` to
* `Y(ρ, τ₀)` exactly when `ρ` and `σ` are trivial,
* `Y(ρ, τ₁)` exactly when `ρ` is trivial and `σ` is not,
* `Y(P₁, τ₊)` exactly when `ρ` is not trivial and `σ` is trivial,
* `Y(P₁, τ₋)` exactly when neither `ρ` nor `σ` is trivial.
In particular it is equivalent to exactly one of the four models, and the four models are pairwise
not equivalent. -/
theorem equivalent_solidTorusModels_iff (s : SpaceOver (solidTorusOrbitType n) W) :
    (s.Equivalent (solidTorusModel hn 0).space ↔
        RegularBundleTrivial s ∧ SingularBundleTrivial s) ∧
      (s.Equivalent (solidTorusModel hn 1).space ↔
        RegularBundleTrivial s ∧ ¬ SingularBundleTrivial s) ∧
      (s.Equivalent (twistedModel hn 1 one_inv_circle).space ↔
        ¬ RegularBundleTrivial s ∧ SingularBundleTrivial s) ∧
      (s.Equivalent (twistedModel hn (-1) neg_one_inv_circle).space ↔
        ¬ RegularBundleTrivial s ∧ ¬ SingularBundleTrivial s) := by
  have r0 := regularBundleTrivial_solidTorusModel hn 0
  have r1 := regularBundleTrivial_solidTorusModel hn 1
  have r2 := not_regularBundleTrivial_twistedModel hn 1 one_inv_circle
  have r3 := not_regularBundleTrivial_twistedModel hn (-1) neg_one_inv_circle
  have s0 := singularBundleTrivial_solidTorusModel_zero hn
  have s1 := not_singularBundleTrivial_solidTorusModel_one hn
  have s2 := singularBundleTrivial_twistedModel_one hn
  have s3 := not_singularBundleTrivial_twistedModel_neg_one hn
  have hall : s.Equivalent (solidTorusModel hn 0).space ∨
      s.Equivalent (solidTorusModel hn 1).space ∨
      s.Equivalent (twistedModel hn 1 one_inv_circle).space ∨
      s.Equivalent (twistedModel hn (-1) neg_one_inv_circle).space := by
    rcases regularBundleTrivial_or_twisted hn s with h | h
    · rcases equivalent_or_of_regularBundleTrivial hn h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases equivalent_or_of_regularBundleTwisted hn h with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
  refine ⟨⟨fun h => ⟨r0.of_equivalent h, s0.of_equivalent h⟩, fun ⟨hr, hs⟩ => ?_⟩,
    ⟨fun h => ⟨r1.of_equivalent h, fun hs => s1 (hs.of_equivalent h.symm)⟩, fun ⟨hr, hs⟩ => ?_⟩,
    ⟨fun h => ⟨fun hr => r2 (hr.of_equivalent h.symm), s2.of_equivalent h⟩, fun ⟨hr, hs⟩ => ?_⟩,
    ⟨fun h => ⟨fun hr => r3 (hr.of_equivalent h.symm), fun hs => s3 (hs.of_equivalent h.symm)⟩,
      fun ⟨hr, hs⟩ => ?_⟩⟩ <;>
  rcases hall with h | h | h | h
  all_goals first
    | exact h
    | exact absurd (hr.of_equivalent h.symm) ‹_›
    | exact absurd (hs.of_equivalent h.symm) ‹_›
    | exact absurd (RegularBundleTrivial.of_equivalent h ‹_›) hr
    | exact absurd (SingularBundleTrivial.of_equivalent h ‹_›) hs

end Classification

/-! ### `π₀Γ(η|B₁)` for the twisted regular bundle -/

/-- **`τ₊` and `τ₋` are not homotopic through sections of `η|B₁`**: the models `Y(P₁, τ₊)`
and `Y(P₁, τ₋)` would be equivalent (Theorem V.6.1). -/
theorem sectionClasses_twisted_ne :
    (Quotient.mk _ (twistedConstSection hn 1 one_inv_circle) :
      SectionClasses (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
        (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn))) ≠
      Quotient.mk _ (twistedConstSection hn (-1) neg_one_inv_circle) := by
  intro h
  have h' := congrArg (sectionClassMap (orthogonalStabilizer_two_le_one hn) solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn) (isFiniteDimRealLieGroup_orthogonalGroup n)
    (isClosed_orthogonalStabilizer_two hn) (isClosed_orthogonalStabilizer_one hn)
    (solidTorusOrbitType_boundary n) (solidTorusOrbitType_interior n)
    hereditarilyParacompact_solidTorus) h
  have he : (twistedModel hn 1 one_inv_circle).space.Equivalent
      (twistedModel hn (-1) neg_one_inv_circle).space := Quotient.exact h'
  exact not_singularBundleTrivial_twistedModel_neg_one hn
    ((singularBundleTrivial_twistedModel_one hn).of_equivalent he.symm)

/-- **`π₀Γ(η|B₁)` has exactly two elements** for the twisted regular bundle `P₁` over `X₁`, the
classes of `τ₊` and `τ₋`. -/
theorem card_sectionClasses_twisted :
    Nat.card (SectionClasses (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
      (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn))) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨_, _, sectionClasses_twisted_ne hn, ?_⟩
  ext x
  simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
  exact sectionClasses_twisted_eq hn x

end TopComb
