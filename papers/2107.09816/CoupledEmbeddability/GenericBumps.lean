module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TopComb.Coupled.Basic

@[expose] public section

/-! # Smooth perturbations separating rectangle corners -/

open Manifold Set TopComb.Coupled
open scoped ContDiff

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {p q : ℕ} {M N : Type*}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace (E p) M]
  [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace (E q) N]
  [IsManifold 𝓘(ℝ, E p) ∞ M] [IsManifold 𝓘(ℝ, E q) ∞ N]

local notation "ScalarMap" =>
  C^∞⟮ModelWithCorners.prod 𝓘(ℝ, E p) 𝓘(ℝ, E q), M × N; 𝓘(ℝ), ℝ⟯

/-- A smooth scalar can be chosen to equal one at the first corner of a nondegenerate rectangle
and zero at the other three. Its rectangular difference is one. -/
theorem exists_smooth_rectangle_bump {x₁ x₂ : M} {y₁ y₂ : N} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ ψ : ScalarMap, rectangularDifference ψ x₁ x₂ y₁ y₂ = 1 := by
  let s : Set (M × N) := {(x₂, y₂), (x₁, y₂), (x₂, y₁)}
  let t : Set (M × N) := {(x₁, y₁)}
  have hs : IsClosed s := Set.Finite.isClosed (by simp [s])
  have hst : Disjoint s t := by
    rw [Set.disjoint_singleton_right]
    simp [s, Prod.mk.injEq, hx, hy]
  obtain ⟨ψ, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_of_isClosed
    ((𝓘(ℝ, E p)).prod (𝓘(ℝ, E q))) (n := ⊤) hs isClosed_singleton hst
  have h₂₂ : ψ (x₂, y₂) = 0 := h₀ (by simp [s])
  have h₁₂ : ψ (x₁, y₂) = 0 := h₀ (by simp [s])
  have h₂₁ : ψ (x₂, y₁) = 0 := h₀ (by simp [s])
  have h₁₁ : ψ (x₁, y₁) = 1 := h₁ (by simp)
  exact ⟨ψ, by simp [rectangularDifference, h₁₁, h₂₂, h₁₂, h₂₁]⟩

end CoupledEmbeddability
