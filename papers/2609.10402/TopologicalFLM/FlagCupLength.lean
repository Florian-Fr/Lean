module

public import TopComb.Cohomology.Flags.Blocks
public import TopologicalFLM.FlagPresentation
public import TopComb.Cohomology.Grassmann.DegreeTwo
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TopComb.Cohomology.Flags.CupLength

/-! Independent two-dimensional blocks give a product of integral degree-two
classes on the full flag manifold that evaluates to one on an integral cycle. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

variable {n : ℕ}
variable (L : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
variable (J : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+2)))
open scoped InnerProductSpace
variable (hL : L.toLinearMap.range ≤ J.toLinearMap.rangeᗮ)

/-- Every finite simplicial model of the full flag manifold satisfies the degree-two
vertex estimate in degree `2⌊n/2⌋`. -/
theorem flags_cup_length_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (n : ℕ)
    (e : HomotopyEquiv K.Realization (Flags n)) : Estimates 2 (2*(n/2)) (Fintype.card V) := by
  by_cases h : 2*(n/2) = 0
  · rw [h]
    have := flags_nonempty n
    exact estimate_zero K 2 e
  obtain ⟨a,p,c,hc⟩ := flags_integral_cup_length n
  have ha : a ≠ 0 := by intro hz; simp [hz] at hc
  exact homotopy_generated_bound K (nodes K (Nat.pos_of_ne_zero h) (pull_ne e ha)) e p.generated ha

end TopologicalFLM.Geometry
