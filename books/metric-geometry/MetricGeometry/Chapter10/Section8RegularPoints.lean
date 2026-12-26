module

public import TopComb.AlexandrovRegularPoints.Overview

/-!
# Chapter 10, Section 8: regular points

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Theorems 10.8.4 and 10.8.5,
pp. 378–379.

`IsRegularPoint n p` means that the space of directions at `p` is isometric to the unit sphere of
`ℝⁿ` (Definition 10.9.7). `lipschitzEDist V W` is the Lipschitz distance of Section 7.2 between the
sets `V` and `W` with their induced metrics, `correspondenceEGHDist` is the Gromov-Hausdorff
distance, and `IsTangentCone p o` means that the pointed spaces `(λX, p)` converge to the space of
`o` with the base point `o` for `λ → ∞`. The space `(1/r) X` is `ScaledSpace r⁻¹ X`, and
`toScaled r⁻¹ p` is the point `p` in it.
-/

@[expose] public section

open Set Metric Filter TopComb.AlexandrovSpaces TopComb.AlexandrovDirections
open TopComb.MetricConvergence TopComb.PointedConvergence
open scoped ENNReal Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {k : ℝ} {n : ℕ}

variable (k) in
/-- **Theorem 10.8.4** (p. 378): for a point `p` of an `n`-dimensional Alexandrov space the
following assertions are equivalent. (1) The point `p` is regular. (2) For every `ε > 0` there is a
neighbourhood of `p` at a Lipschitz distance less than `ε` from an open set in `ℝⁿ`. (3) The
Gromov-Hausdorff tangent cone at `p` is `ℝⁿ`. The last item is the other form of (3): the balls of
radius `r` about `p`, with the distances multiplied by `1/r`, converge to the unit ball of `ℝⁿ` for
`r → 0`. -/
theorem theorem_10_8_4 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) (p : X) : List.TFAE
    [IsRegularPoint n p,
      ∀ ε > 0, ∃ U ∈ 𝓝 p, ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
        lipschitzEDist U W < ENNReal.ofReal ε,
      IsTangentCone p (0 : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun r : ℝ => correspondenceEGHDist (closedBall (toScaled r⁻¹ p) 1)
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) (𝓝[>] 0) (𝓝 0)] := by
  have h := H.isRegularPoint_tfae k hn p
  tfae_have 1 ↔ 2 := h.out 1 3
  tfae_have 1 ↔ 3 := h.out 1 4
  tfae_have 1 ↔ 4 := h.out 1 5
  tfae_finish

variable (k) in
/-- **Theorem 10.8.5** (p. 379): the set of regular points of an `n`-dimensional Alexandrov space is
dense and is an intersection of countably many open sets. -/
theorem theorem_10_8_5 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) :
    Dense {p : X | IsRegularPoint n p} ∧
      ∃ S : ℕ → Set X, (∀ i, IsOpen (S i)) ∧ {p : X | IsRegularPoint n p} = ⋂ i, S i := by
  obtain ⟨h1, h2⟩ := H.setOf_isRegularPoint_eq_iInter k hn
  exact ⟨H.dense_isRegularPoint k hn, _, fun i => (h2 i).1, h1⟩

end MetricGeometry
