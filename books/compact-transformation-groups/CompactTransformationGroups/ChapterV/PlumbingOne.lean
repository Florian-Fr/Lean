module

public import TopComb.TransformationGroups.PlumbingOneTangent
public import TopComb.TransformationGroups.UnitaryOverDiskClutching

/-!
# Theorem V.8.1 for `k = 1` and the classification in Example V.5.2

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.8.1 (p. 271) for the tree `A_1`, and of the classification of `U(n)`-spaces over `D³` in
Example V.5.2 (pp. 251–252).

Encodings.
* `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, acting on `ℝⁿ⁺¹ = ℝ × ℝⁿ` as the subgroup of
  `O(n + 1)` fixing the first basis vector, and `O(n - 2) ⊆ O(n)` is
  `TopComb.orthogonalStabilizer n 2`.
* The plumbing `P^{2n}(A_1)` of a single copy of the tangent disk bundle `E(τ_n)` of `Sⁿ` is
  `E(τ_n)` itself, and its boundary `∂P^{2n}(A_1)` is the unit tangent sphere bundle of `Sⁿ`,
  the space `TopComb.UnitTangentSphere n` of pairs `((a, x), (b, y))` of unit vectors of `ℝ × ℝⁿ`
  with `a b + ⟪x, y⟫ = 0` (the Stiefel manifold `V_{n+1,2}`), with `O(n)` acting diagonally.
* `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k` (`CompactTransformationGroups/ChapterISigmaSpaces.lean`);
  "equivalent `O(n)`-spaces" are equivariantly homeomorphic. Over `D²` (as in
  `CompactTransformationGroups/ChapterV/LensClassification.lean`), `Σ_k^{2n-1}` is
  `TopComb.sigmaSpaceOver hn k`, and the unit tangent sphere bundle is
  `TopComb.unitTangentSphereSpaceOver hn`, the orbit of `((a, x), (b, y))` lying over
  `|a + i b| (a + i b)`.
* `H₁(X; ℤ)` is integral singular homology `TopComb.SingularH₁ X`.
* In Example V.5.2, `n = m + 2` and `U(n)` is `Matrix.unitaryGroup (Fin 2 ⊕ Fin m) ℂ`; `U(n - 1)`
  is the stabilizer `TopComb.unitaryStabOne m` of the first basis vector and `U(n - 2)` the
  stabilizer `TopComb.unitaryStabTwo m` of the first two. `D³` is the closed unit ball
  `TopComb.DiskThree` of `ℝ³`, with boundary `TopComb.SphereTwo` and the collar
  `TopComb.diskThreeCollar` (`(b, s) ↦ (1 - s/4) b`). A `U(n)`-space over `D³` with orbit type
  `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior is a
  `TopComb.SpaceOver (TopComb.diskOrbitType m) W`, and its singular bundle `σ` over `S²` is
  `s.singularPart TopComb.diskThreeCollar`.
* The Chern class `c₁(σ) ∈ H²(S²; ℤ) = ℤ` of the principal `S¹`-bundle associated with `σ` is
  read as the clutching degree `TopComb.clutchingDegree`: the degree of the map `φ : S¹ → S¹` with
  `a₋(z) = diag(φ(z), 1, …, 1) a₊(z)` on the equator, for sections `a₊`, `a₋` of `σ` over the
  closed hemispheres with isotropy group `U(n - 1)`.

* Theorem V.8.1 for `k = 1`: `theorem_V_8_1_one`.
* Example V.5.2, classification: `example_V_5_2_classification`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix TopComb

open scoped RealInnerProductSpace

namespace CompactTransformationGroups

/-- **Theorem V.8.1 for `k = 1`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.8.1 (p. 271)). The `O(n)`-space `∂P^{2n}(A_1)`, the unit tangent sphere bundle of
`Sⁿ ⊆ ℝ × ℝⁿ` with `O(n) ⊆ O(n + 1)` acting, is equivalent to the `O(n)`-space `Σ_2^{2n-1}` of
Chapter I, Section 7, here for `n ≥ 2`; the equivalence is one over `D²`, and the first homology
group of the fixed set of `O(n - 2)` has order `k + 1 = 2`. -/
theorem theorem_V_8_1_one {n : ℕ} (hn : 2 ≤ n) :
    (∀ a b : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n), ((a, x), (b, y)) ∈ unitTangentSphereSet n ↔
      a ^ 2 + ‖x‖ ^ 2 = 1 ∧ b ^ 2 + ‖y‖ ^ 2 = 1 ∧ a * b + ⟪x, y⟫ = 0) ∧
    (∀ (A : orthogonalGroup (Fin n) ℝ) (p : UnitTangentSphere n),
      (A • p).val = ((p.val.1.1, A • p.val.1.2), (p.val.2.1, A • p.val.2.2))) ∧
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n)
      (SigmaSpace n 2)) ∧
    (sigmaSpaceOver hn 2).Equivalent (unitTangentSphereSpaceOver hn) ∧
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) (UnitTangentSphere n)) ≃+
      ZMod 2) :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => rfl,
    nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace hn,
    sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver hn,
    nonempty_addEquiv_singularH₁_unitTangentSphere hn⟩

/-- **Example V.5.2, classification** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (pp. 251–252)). Let `(G, K, H) = (U(n), U(n - 1), U(n - 2))` and let `W`, `W'` be
Hausdorff `G`-spaces over `D³` with orbit type `G/K` over `S²` and `G/H` over the interior. Then
`W` and `W'` are equivalent over `D³` exactly when their singular bundles over `S²` are
equivalent, and exactly when these have the same Chern class `c₁`, read as the clutching degree.
Such `W` are completely determined by `c₁(σ)`. -/
theorem example_V_5_2_classification {m : ℕ} {W W' : Type*} [TopologicalSpace W]
    [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
    [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W] [TopologicalSpace W']
    [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W']
    [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W'] [T2Space W']
    (s : SpaceOver (diskOrbitType m) W) (s' : SpaceOver (diskOrbitType m) W') :
    (s.Equivalent s' ↔
      (s.singularPart diskThreeCollar).Equivalent (s'.singularPart diskThreeCollar)) ∧
    (s.Equivalent s' ↔
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) =
        clutchingDegree (s'.singularPart diskThreeCollar) (diskOrbitType_onI_zero m)) :=
  ⟨unitaryOverDisk_equivalent_iff s s', unitaryOverDisk_equivalent_iff_clutchingDegree_eq s s'⟩

end CompactTransformationGroups
