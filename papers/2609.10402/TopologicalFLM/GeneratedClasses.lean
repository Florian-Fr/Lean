module

public import TopologicalFLM.CohomologyFactor
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TopComb.Cohomology.Generated

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov
open TopComb TopComb.Postnikov

open CategoryTheory MonoidalCategory
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M A B : Coeff} {p q d r : ℕ}

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
/-- Corollary 24 in the graded subalgebra formulation. -/
theorem generated_bound (hn : 2 ≤ Fintype.card V) {x : H K.Realization M d}
    (hx : Generated K.Realization r M d x) (h : x ≠ 0) : Estimates r d (Fintype.card V) := by
  obtain ⟨Z,j,_,_,hj⟩ := cohomology_surj K (r := r) hn
  obtain ⟨w,hw⟩ := hx.lift hj
  refine estimates hn (not_lt.mp (fun hh => ?_))
  have := vanishes Z M hh
  apply h;rw [←hw,Subsingleton.elim w 0,map_zero]

theorem homotopy_generated_bound (hn : 2 ≤ Fintype.card V) (e : ContinuousMap.HomotopyEquiv K.Realization X)
    {x : H X M d} (hx : Generated X r M d x) (h : x ≠ 0) : Estimates r d (Fintype.card V) :=
  generated_bound K hn (hx.map e.toFun) (pull_ne e h)
end TopologicalFLM.Postnikov
