module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Algebra.Order.Star.Real

/-!
# Chapter 15: The Laplace matrix of a graph

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5, p. 374.
-/

public section

open Matrix

namespace LecturesOnDiscreteGeometry

/-- **The Laplace matrix of a graph** (p. 374). It has the degrees on the diagonal, the entry `-1`
for the pairs of adjacent vertices and `0` otherwise. It is symmetric and positive semidefinite,
with `xᵀ L x = ∑ (x_u - x_v)²` over the edges `uv` (half of the sum over the ordered pairs); the
all-ones vector lies in its kernel, and so `0` is its smallest eigenvalue. -/
theorem page_374_laplace_matrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ u v, G.lapMatrix ℝ u v = if u = v then (G.degree u : ℝ) else if G.Adj u v then -1 else 0) ∧
      (G.lapMatrix ℝ).PosSemidef ∧
      (∀ x : V → ℝ, x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
        (∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2) ∧
      G.lapMatrix ℝ *ᵥ 1 = 0 ∧
      ∀ (l : ℝ) (x : V → ℝ), x ≠ 0 → G.lapMatrix ℝ *ᵥ x = l • x → 0 ≤ l := by
  have hpos := G.posSemidef_lapMatrix (R := ℝ)
  refine ⟨fun u v => ?_, hpos, fun x => ?_, G.lapMatrix_mulVec_one_eq_zero ℝ, fun l x hx h => ?_⟩
  · rcases eq_or_ne u v with rfl | huv
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    · by_cases h : G.Adj u v <;>
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv, h]
  · rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ]
  · have h1 := hpos.dotProduct_mulVec_nonneg x
    rw [h, dotProduct_smul, star_trivial, smul_eq_mul] at h1
    have h2 : 0 < x ⬝ᵥ x := by
      rw [← star_trivial x]
      exact dotProduct_star_self_pos_iff.2 hx
    exact nonneg_of_mul_nonneg_left h1 h2

end LecturesOnDiscreteGeometry
