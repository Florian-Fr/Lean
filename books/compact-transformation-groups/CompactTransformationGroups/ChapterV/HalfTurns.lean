module

public import TopComb.TransformationGroups.HalfTurnExhaust

/-!
# Example V.7.4: `O(n)`-spaces over `D²` and half turns

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Example V.7.4 (pp. 263–265).

Encodings. `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`; `S^{n-1} × Dⁿ` is
`TopComb.SigmaPiece n`, `S^{n-1} × S^{n-1}` is `TopComb.SigmaTorus n` (see
`CompactTransformationGroups/ChapterISigmaSpaces.lean`). `D²` is `closedBall (0 : ℂ) 1` and the
orbit structure of `D²` (type `O(n - 1)` on `S¹`, `O(n - 2)` inside) is
`TopComb.diskOrbitStructure n`; "`W` is an `O(n)`-space over `D²`" is
`TopComb.SpaceOver (TopComb.diskOrbitStructure n) W`, and equivalence over `D²` is
`TopComb.SpaceOver.Equivalent`. The self-equivalences of `S^{n-1} × S^{n-1}` over `I` (the
equivariant self-homeomorphisms preserving `x · y`) form `TopComb.halfTurnGroup n`; for `φ` in it,
`W(φ) = S^{n-1} × Dⁿ ∪_φ S^{n-1} × Dⁿ` over `D²` is `TopComb.halfTurnSpaceOver hn φ`, the two copies
lying over the lower and upper halves of `D²`. `Σ_k^{2n-1}` over `D²` is
`TopComb.sigmaSpaceOver hn k`, and `φ^k` is `TopComb.sigmaPhiPow n k`.

The class of `φ` in `[I, ∂I; N, S]/(π₀(S) × π₀(S)) ≅ π₁(O(2), O(1) × O(1), e)/ℤ₂ ≅ ℤ₊`,
`N = O(2)`, `S = O(1) × O(1)`, is encoded by its number of half turns `TopComb.halfTurnCount hn φ`
up to sign: on the cross section `t ↦ (e₀, cos(πt) e₀ + sin(πt) e₁)` of the torus over `I`, `φ`
acts by `t ↦ R(θ(t)) diag(1, ±1) ∈ O(2)` (`TopComb.IsHalfTurnFrame`), and the number of half
turns is `(θ(1) - θ(0))/π`. The first part of `example_V_7_4` says that such paths `θ` exist and
that the number does not depend on the path, so it determines `TopComb.halfTurnCount`.

"`W` is an `O(n)`-space over `D²`" carries no further hypothesis beyond `W` Hausdorff and the
action continuous. That every such `W` is some `W(φ)` rests on the uniqueness of the `O(n)`-space
over a half of `D²`, which the book takes from Corollary V.6.2. Here it is proved for each half (a
square `I × I` with the half circle as `0 × I`) from the Tube Theorem and the triviality of
principal bundles over `I`.

* Example V.7.4, the classification of the `O(n)`-spaces over `D²`, of the `W(φ)` and of the `Σ_k`:
  `example_V_7_4`.
-/

@[expose] public section

noncomputable section

open Metric Matrix TopComb

universe u

namespace CompactTransformationGroups

/-- **Example V.7.4** (Bredon, *Introduction to Compact Transformation Groups*, Example V.7.4,
pp. 263–265). For `n ≥ 2`, every self-equivalence `χ` of `S^{n-1} × S^{n-1}` over `I` acts on the
cross section by a path `t ↦ R(θ(t)) diag(1, ±1)`, and `θ(1) - θ(0)` is `π` times the number of half
turns of `χ`, for every such path. `W(φ)` and `W(ψ)` are equivalent over `D²` if and only if `φ` and
`ψ` have the same number of half turns up to sign; `φ^k` makes `-k` half turns, so that every `W(φ)`
is equivalent over `D²` to `Σ_k^{2n-1}` for its number `k ≥ 0` of half turns up to sign;
`Σ_k^{2n-1}` and `Σ_l^{2n-1}` are equivalent over `D²` if and only if `|k| = |l|`; and every
`O(n)`-space over `D²` (with orbit type `O(n - 1)` over `S¹` and `O(n - 2)` inside) is equivalent
over `D²` to some `Σ_k^{2n-1}`, `k ≥ 0`. -/
theorem example_V_7_4 {n : ℕ} (hn : 2 ≤ n) :
    (∀ χ : halfTurnGroup n, (∃ θ d, IsHalfTurnFrame hn χ θ d) ∧
      ∀ θ d, IsHalfTurnFrame hn χ θ d → θ 1 - θ 0 = halfTurnCount hn χ * Real.pi) ∧
    (∀ φ ψ : halfTurnGroup n, (halfTurnSpaceOver hn φ).Equivalent (halfTurnSpaceOver hn ψ) ↔
      (halfTurnCount hn φ).natAbs = (halfTurnCount hn ψ).natAbs) ∧
    (∀ k : ℤ, halfTurnCount hn (sigmaPhiPow n k) = -k) ∧
    (∀ φ : halfTurnGroup n, (halfTurnSpaceOver hn φ).Equivalent
      (sigmaSpaceOver hn ((halfTurnCount hn φ).natAbs : ℤ))) ∧
    (∀ k l : ℤ, (sigmaSpaceOver hn k).Equivalent (sigmaSpaceOver hn l) ↔ |k| = |l|) ∧
    (∀ (W : Type u) [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
      [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
      (s : SpaceOver (diskOrbitStructure n) W), ∃ k : ℕ, (sigmaSpaceOver hn k).Equivalent s) :=
  ⟨fun χ => ⟨exists_isHalfTurnFrame hn χ, fun _ _ h => h.sub_eq hn⟩,
    fun φ ψ => (halfTurnSpaceOver_equivalent_iff hn φ ψ).trans
      (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natCast_inj]),
    halfTurnCount_sigmaPhiPow hn, halfTurnSpaceOver_equivalent_sigmaSpaceOver hn,
    sigmaSpaceOver_equivalent_iff hn,
    fun _ _ _ _ _ s => exists_sigmaSpaceOver_equivalent_of_spaceOver hn s⟩

end CompactTransformationGroups
