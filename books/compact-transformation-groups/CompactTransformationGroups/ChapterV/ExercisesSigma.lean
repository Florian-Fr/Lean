module

public import TopComb.TransformationGroups.SigmaSpaceBrieskorn

/-!
# Exercise V.4, second part: `W_0^{2n-1} ≈ S^{n-1} × Sⁿ ≈ Σ_0^{2n-1}`

Statement of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.4 (p. 294), second part.

Encodings. `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`. `W_0^{2n-1}` is `TopComb.WZero n`: the
points `(z₀, z₁, …, zₙ) ∈ ℂⁿ⁺¹` on the variety `1 + z₁² + ⋯ + zₙ² = 0` and on the sphere
`|z₀|² + |z₁|² + ⋯ + |zₙ|² = 2`, written, as in the exercise, `zⱼ = xⱼ + i yⱼ` with
`x = (x₁, …, xₙ), y = (y₁, …, yₙ) ∈ ℝⁿ`, so that a point is a triple `(z₀, x, y)`
(`TopComb.wZeroSet n`); `O(n)` acts on `ℂⁿ` as a subgroup of `U(n)`, that is
`A(z₀, x, y) = (z₀, Ax, Ay)`. `S^{n-1} × Sⁿ ⊆ ℝⁿ × (ℝ × ℝⁿ)` is `TopComb.SphereProd n`, with the
diagonal action, `O(n)` acting on `Sⁿ` via `O(n) ⊆ O(n + 1)`. `Σ_0^{2n-1}` is
`TopComb.SigmaSpace n 0` (see `CompactTransformationGroups/ChapterISigmaSpaces.lean`). An
equivalence of `O(n)`-spaces is an `EquivariantHomeomorph`.

* Exercise V.4, second part: `exercise_V_4_sigma`.
-/

@[expose] public section

noncomputable section

open Matrix Complex TopComb

namespace CompactTransformationGroups

/-- **Exercise V.4, second part** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.4, p. 294). `W_0^{2n-1} ≈ S^{n-1} × Sⁿ ≈ Σ_0^{2n-1}` as `O(n)`-spaces, where `O(n)`
acts diagonally on `S^{n-1} × Sⁿ`. -/
theorem exercise_V_4_sigma {n : ℕ} :
    (∀ (z : ℂ) (x y : EuclideanSpace ℝ (Fin n)), (z, x, y) ∈ wZeroSet n ↔
      1 + ∑ j, ((x j : ℂ) + (y j : ℂ) * I) ^ 2 = 0 ∧
        ‖z‖ ^ 2 + ∑ j, ‖(x j : ℂ) + (y j : ℂ) * I‖ ^ 2 = 2) ∧
    (∀ (A : orthogonalGroup (Fin n) ℝ) (p : WZero n),
      (A • p).val = (p.val.1, A • p.val.2.1, A • p.val.2.2)) ∧
    (∀ (A : orthogonalGroup (Fin n) ℝ) (q : SphereProd n),
      (A • q).val = (A • q.val.1, (q.val.2.1, A • q.val.2.2))) ∧
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (WZero n) (SphereProd n)) ∧
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SphereProd n) (SigmaSpace n 0)) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨WZero.sphereProdEquiv⟩,
    ⟨SigmaSpace.zeroEquiv.symm⟩⟩

end CompactTransformationGroups
