module

public import TopComb.TransformationGroups.LensClassificationTheorem

/-!
# Theorems V.6.4 and V.9.2: `Σ_k^{2n-1}`, `W_k^{2n-1}` and `H₁` of the fixed set of `O(n - 2)`

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Theorem V.6.4 (p. 260), the second half of Example V.6.3 (pp. 257–260) and Theorem V.9.2
(p. 275).

Encodings.
* `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, and `H = O(n - 2)` is
  `TopComb.orthogonalStabilizer n 2`, the matrices fixing `e₀` and `e₁`; `Y^H` is
  `MulAction.fixedPoints H Y`.
* `D²` is `Metric.closedBall (0 : ℂ) 1`; an `O(n)`-space `Y` over `D²` with isotropy types
  `O(n - 1)` on `S¹` and `O(n - 2)` on `int(D²)` is a
  `TopComb.SpaceOver (TopComb.diskOrbitStructure n) Y`, and equivalence over `D²` is
  `TopComb.SpaceOver.Equivalent`. The spaces `Y` are Hausdorff `O(n)`-spaces in `Type` with a
  continuous action.
* `Σ_k^{2n-1}` over `D²` is `TopComb.sigmaSpaceOver hn k` on `TopComb.SigmaSpace n k`
  (`CompactTransformationGroups/ChapterISigmaSpaces.lean`).
* `W_k^{2n-1}` is `TopComb.OrthBrieskorn n k 1`, the points `(z₀, z) ∈ ℂ × ℂⁿ` with
  `|z₀|² + ‖z‖² = 1` and `z₀^k + z₁² + ⋯ + zₙ² = 0`, `O(n)` acting on `z` as a subgroup of `U(n)`;
  over `D²` it is `TopComb.orthBrieskornSpaceOver hn hk` (`ChapterV/LensSpaces.lean`).
* `H₁(X; ℤ)` is integral singular homology `TopComb.SingularH₁ X`, and `ℤ_k` is `ZMod k`, so that
  `ℤ_0 = ZMod 0 = ℤ`. "Equivalent" `O(n)`-spaces are equivariantly homeomorphic.

* Theorem V.6.4: `theorem_V_6_4`.
* Example V.6.3, second half: `example_V_6_3_sigma`.
* Theorem V.9.2: `theorem_V_9_2`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix TopComb

namespace CompactTransformationGroups

/-- **Theorem V.6.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.6.4
(p. 260)). Let `n ≥ 2`, `H = O(n - 2)`, and let `Y` be a Hausdorff `O(n)`-space over `D²` with
isotropy types `O(n - 1)` over `S¹` and `O(n - 2)` over the interior. Then `Y` is equivalent over
`D²` to `Σ_k^{2n-1}` for exactly one `k ≥ 0`, and `H₁(Y^H; ℤ) ≈ ℤ_k`, where `ℤ_0 = ℤ`. Two such
spaces are equivalent over `D²` exactly when the groups `H₁(Y^H; ℤ)` are isomorphic. -/
theorem theorem_V_6_4 {n : ℕ} (hn : 2 ≤ n) :
    (∀ (Y : Type) [TopologicalSpace Y] [MulAction (orthogonalGroup (Fin n) ℝ) Y]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) Y] [T2Space Y]
      (s : SpaceOver (diskOrbitStructure n) Y),
      (∃ k : ℕ, (sigmaSpaceOver hn (k : ℤ)).Equivalent s ∧
        Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) Y) ≃+ ZMod k)) ∧
      ∃! k : ℕ, (sigmaSpaceOver hn (k : ℤ)).Equivalent s) ∧
    ∀ (Y Y' : Type) [TopologicalSpace Y] [MulAction (orthogonalGroup (Fin n) ℝ) Y]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) Y] [T2Space Y]
      [TopologicalSpace Y'] [MulAction (orthogonalGroup (Fin n) ℝ) Y']
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) Y'] [T2Space Y']
      (s : SpaceOver (diskOrbitStructure n) Y) (s' : SpaceOver (diskOrbitStructure n) Y'),
      s.Equivalent s' ↔ Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) Y) ≃+
        SingularH₁ (fixedPoints (orthogonalStabilizer n 2) Y')) :=
  ⟨fun _ _ _ _ _ s => ⟨exists_sigmaSpaceOver_equivalent_addEquiv hn s,
      existsUnique_sigmaSpaceOver_equivalent hn s⟩,
    fun _ _ _ _ _ _ _ _ _ _ s s' => equivalent_iff_nonempty_addEquiv_singularH₁ hn s s'⟩

/-- **Example V.6.3**, second half (Bredon, *Introduction to Compact Transformation Groups*,
Example V.6.3 (pp. 257–260)). For `n ≥ 2`, the `O(n)`-spaces `Σ_k^{2n-1}` over `D²`, `k ∈ ℤ`,
exhaust the `O(n)`-spaces over `D²` with isotropy types `O(n - 1)` on `S¹` and `O(n - 2)` on
`int(D²)`: the space `Y_k` corresponding to `k ∈ ℤ₊` is `Σ_k^{2n-1}`, distinct `k ∈ ℤ₊` giving
inequivalent spaces, and `Σ_k^{2n-1}` corresponds to `|k|`. -/
theorem example_V_6_3_sigma {n : ℕ} (hn : 2 ≤ n) :
    (∀ (Y : Type) [TopologicalSpace Y] [MulAction (orthogonalGroup (Fin n) ℝ) Y]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) Y] [T2Space Y]
      (s : SpaceOver (diskOrbitStructure n) Y),
      ∃! k : ℕ, (sigmaSpaceOver hn (k : ℤ)).Equivalent s) ∧
    ∀ k : ℤ, (sigmaSpaceOver hn k).Equivalent (sigmaSpaceOver hn (k.natAbs : ℤ)) :=
  ⟨fun _ _ _ _ _ s => existsUnique_sigmaSpaceOver_equivalent hn s, fun k =>
    (sigmaSpaceOver_equivalent_iff hn k _).2 (by rw [Nat.abs_cast, Int.abs_eq_natAbs])⟩

/-- **Theorem V.9.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.9.2
(p. 275)). The `O(n)`-space `Σ_k^{2n-1}` of Chapter I, Section 7 is equivalent to the `O(n)`-space
`W_k^{2n-1}` for `k ≠ 0`, here `k ≥ 1` (also as `O(n)`-spaces over `D²`), `n ≥ 2`. -/
theorem theorem_V_9_2 {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (sigmaSpaceOver hn (k : ℤ)).Equivalent (orthBrieskornSpaceOver hn hk) ∧
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k)
      (OrthBrieskorn n k 1)) :=
  ⟨sigmaSpaceOver_equivalent_orthBrieskornSpaceOver hn hk,
    nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn hn hk⟩

end CompactTransformationGroups
