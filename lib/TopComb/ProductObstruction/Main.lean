module

public import TopComb.ProductObstruction.Spaces

/-! # A counterexample to the image assertion of Theorem B -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex TopComb.Persistence TopComb.OperationStability
open TopComb.RipsOperations TopComb.DiscreteCohomology
open scoped Classical TensorProduct

namespace TopComb.ProductObstruction

variable {I X k : Type} [MetricSpace X] [Field k]

/-- For two countably infinite metric spaces the image decomposition of
Theorem B of arXiv:2503.17130 fails over every finite field. This includes
every total Steenrod operation with identity component. -/
theorem not_image_product [Finite k] (P : TotalOperation k) :
    ¬ P.ImageProduct (Site true) (Site false) := by
  rintro ⟨e, he⟩
  let u := Sites.matrixCoordinates P (sites true) (sites false)
  let v := grid.coordinates P
  let E := u.symm.trans ((e 1).trans v)
  apply no_equiv k E
  intro n x
  obtain ⟨y, rfl⟩ := u.surjective x
  have hE : E (u y) = v (e 1 y) := by simp [E]
  rw [hE]
  refine (Sites.tensor_range P (first n) (second n) y).trans ?_
  refine Iff.trans ?_ (Sites.image_range P (product_stage n) (e 1 y)).symm
  have hr : 1 ≤ height (n + 1) := height_ge _
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (he hr z).symm⟩
  rintro ⟨z, hz⟩
  obtain ⟨w, rfl⟩ := (e _).surjective z
  exact ⟨w, (e 1).injective ((he hr w).trans hz)⟩

/-- The same fixed pair works in every prime characteristic. -/
theorem prime_counterexample (p : ℕ) [Fact p.Prime] (P : TotalOperation (ZMod p)) :
    ¬ P.ImageProduct (Site true) (Site false) :=
  not_image_product P

end TopComb.ProductObstruction
