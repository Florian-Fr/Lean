module

public import TopologicalFLM.FacetAlgorithms

@[expose] public section
noncomputable section

namespace TopologicalFLM.Algorithms
open TopComb

open CategoryTheory MonoidalCategory TauCeti
attribute [local instance 1500] ModuleCat.instLinear

/-- The class of the constant singular zero-cocycle with value one. -/
def canonicalUnit (F X : Type) [Field F] [TopologicalSpace X] : HF F X 0 :=
  ((TopCat.of X).singularCochainComplex (RF F) F (RF F)).homologyπ 0
    ((TopCat.of X).constSingularCocycle F (𝟙 (RF F)))

theorem canonicalUnit_unital (F X : Type) [Field F] [TopologicalSpace X] :
    (coho (canonicalUnit F X)).Unital := by
  constructor
  · intro d x
    simp only [coho, dite_eq_left (Nat.zero_add d)]
    exact (TopCat.of X).singularCup_constSingularCocycle_left F (u := (λ_ (RF F)).inv)
      (μ := (λ_ (RF F)).hom) (e := 𝟙 (RF F)) (η := 𝟙 (RF F))
      (by monoidal) (by monoidal) (Nat.zero_add d) x
  · intro d x
    simp only [coho, dite_eq_left (Nat.add_zero d)]
    exact (TopCat.of X).singularCup_constSingularCocycle_right F (u := (λ_ (RF F)).inv)
      (μ := (λ_ (RF F)).hom) (e := 𝟙 (RF F)) (η := 𝟙 (RF F))
      (by monoidal) (by monoidal) (Nat.add_zero d) x

/-- Every skeletal restriction preserves the canonical class used by the algorithm. -/
theorem canonicalUnit_input {V : Type} (K : AbstractSimplicialComplex V) (F : Type) [Field F] :
    UnitInput K (canonicalUnit F K.Realization) := by
  intro n
  have h : restrict (inclusion K n) F 0 (canonicalUnit F K.Realization) =
      canonicalUnit F (K.skeleton n).Realization :=
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle (TopCat.ofHom (inclusion K n)) F (𝟙 (RF F))
  rw [h]
  exact canonicalUnit_unital F _

namespace TapeMachine
open Sheets

/-- The finite-field algorithm of Theorem 29(2) applied to ordinary cohomology with its
canonical unit. The full-face algorithm is supplied by the standard routine `FaceRing`. -/
theorem algebra_from_facets_canonical {F : Type} [Field F] [Wire F] [Fintype F]
    (t : FaceRing F) (r : ℕ) (hr : 1 ≤ r) :
    Faithful (Output F) ∧ ∃ p k, ∀ {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V},
    2 ≤ Fintype.card V → ∀ (e : V → Label), Function.Injective e →
    ∀ fs, Presents K fs → ∃ z : Output F, Executes p (coeff r) k (ringInput e fs) z ∧
      CorrectRing t.toLinearKit (canonicalUnit F K.Realization) r z ∧
      Realizes (coho (canonicalUnit F K.Realization)) r z ∧
      Maximum (LengthAt (coho (canonicalUnit F K.Realization))
        ((coho (canonicalUnit F K.Realization)).space r 1)) z.2.2 ∧
      (Full (coho (canonicalUnit F K.Realization)) r →
        Whole (coho (canonicalUnit F K.Realization)) z ∧
        Maximum (LengthAt (coho (canonicalUnit F K.Realization)) (fun _ => ⊤)) z.2.2) := by
  obtain ⟨h,p,k,hp⟩ := algebra_from_facets t r hr
  exact ⟨h,p,k,fun {V} _ _ {K} hn => hp hn _ (canonicalUnit_input K F)⟩

end TapeMachine
end TopologicalFLM.Algorithms
