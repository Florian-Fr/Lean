module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SemifreeDisks.BallLinearization

/-!
# Semifree circle actions on disks

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Section VI.9: Theorem VI.9.1 (p. 347).

Encodings. The disk `Dⁿ` is the closed unit ball of `ℝⁿ` with its structure of a smooth manifold
with boundary, modelled on the half space (`𝓡∂ n`), and a smooth action of `S¹` on it is
`ContMDiffSMul (𝓡 1) (𝓡∂ n) ∞ Circle`. All maps are smooth up to the boundary. The action is
semifree if each point is fixed by the group or has trivial isotropy group. The fixed point set is
the image of a smooth embedding `j : Dᵏ → Dⁿ`; no condition is imposed on the position of the disk.
An orthogonal action is given by a continuous homomorphism `σ : S¹ → O(n)`, and a smooth equivalence
is a diffeomorphism of `Dⁿ` that is equivariant for the two actions.

The half space of dimension `0` is not a model of manifolds with boundary in Mathlib. The case
`k = 0`, in which there is one fixed point, therefore has its own statement
(`theorem_VI_9_1_fixedPoint`).

The page treats `k = n - 2` by reference to 6.3 and V.6.2 and assumes `k < n - 2` in the proof. The
statements here contain all `k ≤ n`; the case `k = n - 2` is not a separate one, since the
`h`-cobordism argument in the orbit space applies to it as well.
-/

@[expose] public section

noncomputable section

open Set Metric TopComb Manifold

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {n : ℕ} [NeZero n]
  [MulAction Circle (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)]
  [ContMDiffSMul (𝓡 1) (𝓡∂ n) ∞ Circle (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)]

/-- **Theorem VI.9.1** (p. 347), for `k ≥ 1`. Let `S¹` act semifreely and smoothly on `Dⁿ`, `n ≥ 7`,
and let the fixed point set be a `k`-disk, smoothly embedded in `Dⁿ` in any way. The action is
smoothly equivalent to an orthogonal action. The case `k = n - 2`, for which the page refers to 6.3
and V.6.2, is included. -/
theorem theorem_VI_9_1 (hn : 7 ≤ n)
    (hsemi : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    {k : ℕ} [NeZero k]
    {j : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hj : IsSmoothEmbedding (𝓡∂ k) (𝓡∂ n) ∞ j)
    (hfix : ∀ x, (∀ g : Circle, g • x = x) ↔ x ∈ range j) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ)
      (F : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      Continuous σ ∧ ∀ (g : Circle) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) :=
  SemifreeDisks.exists_orthogonal_ball_of_isSmoothEmbedding hn hsemi hj hfix

/-- **Theorem VI.9.1** (p. 347), for `k = 0`. A smooth semifree action of `S¹` on `Dⁿ`, `n ≥ 7`,
with exactly one fixed point is smoothly equivalent to an orthogonal action. -/
theorem theorem_VI_9_1_fixedPoint (hn : 7 ≤ n)
    (hsemi : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (x₀ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hfix : ∀ x, (∀ g : Circle, g • x = x) ↔ x = x₀) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ)
      (F : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      Continuous σ ∧ ∀ (g : Circle) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) :=
  SemifreeDisks.exists_orthogonal_ball_of_fixedPoint hn hsemi x₀ hfix

/-- **Remark to Theorem VI.9.1** (p. 347). The conclusion holds if the fixed point set is the image
of a smooth injective map `j : Dᵏ → Dⁿ`, `k ≥ 1`, whose differential is injective at each point,
the points of the boundary sphere included. -/
theorem theorem_VI_9_1_of_injective_mfderiv (hn : 7 ≤ n)
    (hsemi : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    {k : ℕ} [NeZero k]
    {j : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hj : ContMDiff (𝓡∂ k) (𝓡∂ n) ∞ j) (hinj : Function.Injective j)
    (himm : ∀ y, Function.Injective (mfderiv (𝓡∂ k) (𝓡∂ n) j y))
    (hfix : ∀ x, (∀ g : Circle, g • x = x) ↔ x ∈ range j) :
    ∃ (σ : Circle →* Matrix.orthogonalGroup (Fin n) ℝ)
      (F : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      Continuous σ ∧ ∀ (g : Circle) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        (F (g • x) : EuclideanSpace ℝ (Fin n)) = orthogonalOp σ g (F x) :=
  SemifreeDisks.exists_orthogonal_ball_of_immersion hn hsemi hj hinj himm hfix

end CompactTransformationGroups
