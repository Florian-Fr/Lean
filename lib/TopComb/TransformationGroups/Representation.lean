module

public import TauCeti.RepresentationTheory.Compact.Semisimple
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Representations of compact groups

Two results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter 0, Section 3, from TauCeti's theory of continuous representations:

* `exists_orthogonal_congr_euclideanSpace`: a continuous representation of a compact group on a
  finite-dimensional real normed space `V` is equivalent to an orthogonal representation on
  `ℝⁿ`, `n = dim V` (Theorem 0.3.5 of the book);
* `exists_isInternal_isSimpleModule_of_continuous`: such a representation is completely
  reducible: its `ℝ[G]`-module is the internal direct sum of simple submodules (Proposition
  0.3.6), by TauCeti's `isSemisimpleRepresentation_of_continuous`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TopComb

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous representation of a compact group on a finite-dimensional real normed space `V`
is equivalent to an orthogonal representation on `ℝⁿ`, `n = dim V` (Theorem 0.3.5 of Bredon,
*Introduction to Compact Transformation Groups*): some linear isomorphism
`e : V ≃ EuclideanSpace ℝ (Fin n)` makes every `e ∘ π g ∘ e⁻¹` preserve the standard inner
product. -/
theorem exists_orthogonal_congr_euclideanSpace (π : ContRepresentation ℝ G V)
    (hπ : Continuous π) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∀ (g : G)
      (v w : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
        ⟪e (π g (e.symm v)), e (π g (e.symm w))⟫_ℝ = ⟪v, w⟫_ℝ := by
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace π hπ
  refine ⟨e, fun g v w => ?_⟩
  simpa [ContinuousLinearEquiv.congr_apply] using he.inner_map_map g v w

/-- A continuous representation of a compact group on a finite-dimensional real normed space is
completely reducible (Proposition 0.3.6 of Bredon, *Introduction to Compact Transformation
Groups*): its module over the group algebra `ℝ[G]` is the internal direct sum (an independent
set with supremum `⊤`) of simple submodules, the irreducible subrepresentations. -/
theorem exists_isInternal_isSimpleModule_of_continuous (π : ContRepresentation ℝ G V)
    (hπ : Continuous π) :
    ∃ s : Set (Submodule (MonoidAlgebra ℝ G) π.toRepresentation.asModule),
      sSupIndep s ∧ sSup s = ⊤ ∧ ∀ W ∈ s, IsSimpleModule (MonoidAlgebra ℝ G) W := by
  have hcoeff : ∀ (f : Module.Dual ℝ V) (v : V), Continuous fun g => f (π g v) := fun f v =>
    (LinearMap.continuous_of_finiteDimensional f).comp
      ((ContinuousLinearMap.apply ℝ V v).continuous.comp hπ)
  have hss := Representation.isSemisimpleRepresentation_of_continuous π.toRepresentation hcoeff
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hss
  exact IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℝ G)
    π.toRepresentation.asModule

end TopComb
