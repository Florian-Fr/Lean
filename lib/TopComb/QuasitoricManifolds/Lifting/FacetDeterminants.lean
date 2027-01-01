module

public import TopComb.QuasitoricManifolds.DavisJanuszkiewicz
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Characteristic functions of pure complexes and determinants

The article *A finite-geometric obstruction and a polytopal separation of Buchstaber invariants*
defines a characteristic map of a pure simplicial complex `K` of dimension `n - 1` as an assignment
of vectors in `R^n` to the vertices such that the vectors of every facet form a basis. The library
defines characteristic functions by a condition on all faces
(`TopComb.QuasitoricManifolds.IsCharacteristic`). For pure complexes the two definitions agree.

## Main results

* `TopComb.QuasitoricManifolds.spansFace_image_iff`: for an enumeration of a set of `d` vertices the
  condition says that a determinant is a unit.
* `TopComb.QuasitoricManifolds.isCharacteristic_iff_isBasis`: for a pure complex of dimension `n`, a
  matrix with `n + 1` rows is a characteristic function if and only if the vectors of every facet
  form a basis.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
-/

@[expose] public section

open Matrix Finset TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

variable {ι R : Type*} [CommRing R] {d : ℕ} {Λ : Matrix (Fin d) ι R}

/-- For an enumeration `i` of a set of `d` vertices, the columns form a basis if and only if the
determinant is a unit. -/
theorem spansFace_image_iff [DecidableEq ι] {i : Fin d → ι} (hi : Function.Injective i) :
    SpansFace Λ (univ.image i) ↔ IsUnit (Λ.submatrix id i).det := by
  let e : Fin d ≃ (univ.image i : Finset ι) :=
    (Equiv.ofInjective i hi).trans (Equiv.subtypeEquivRight fun x => by simp)
  exact spansFace_iff_isUnit_det e

/-- The columns of `Λ` in a set of `d` vertices form a basis if and only if they are linearly
independent and span the module. -/
theorem spansFace_iff_isBasis {σ : Finset ι} (hσ : σ.card = d) :
    SpansFace Λ σ ↔ LinearIndependent R (fun v : σ => Λ.col v) ∧
      Submodule.span R (Set.range fun v : σ => Λ.col v) = ⊤ := by
  classical
  let e : Fin d ≃ σ := (finCongr hσ.symm).trans σ.equivFin.symm
  rw [spansFace_iff_isUnit_det e]
  have h₁ := (Pi.basisFun R (Fin d)).is_basis_iff_det (v := fun j => Λ.col (e j))
  have h₂ : (Pi.basisFun R (Fin d)).det (fun j => Λ.col (e j)) =
      (Λ.submatrix id fun j => (e j : ι)).det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [← h₂, ← h₁]
  refine and_congr ?_ ?_
  · exact linearIndependent_equiv e (f := fun v : σ => Λ.col v)
  · have : (Set.range fun j => Λ.col (e j)) = Set.range fun v : σ => Λ.col v :=
      e.surjective.range_comp fun v : σ => Λ.col v
    rw [this]

/-- **Characteristic maps of pure complexes.** For a pure complex of dimension `n`, a matrix with
`n + 1` rows is a characteristic function if and only if the vectors of the vertices of every facet
form a basis. This is the definition of integral and of mod `p` characteristic maps in
arXiv:2610.07631. -/
theorem isCharacteristic_iff_isBasis {K : PreAbstractSimplicialComplex ι} {n : ℕ} (hK : K.IsPure n)
    {Λ : Matrix (Fin (n + 1)) ι R} :
    IsCharacteristic K Λ ↔ ∀ σ, Maximal (· ∈ K) σ →
      LinearIndependent R (fun v : σ => Λ.col v) ∧
        Submodule.span R (Set.range fun v : σ => Λ.col v) = ⊤ := by
  constructor
  · exact fun h σ hσ => (spansFace_iff_isBasis (hK.card_eq_of_maximal hσ)).mp (h σ hσ.prop)
  · intro h σ hσ
    obtain ⟨τ, hτ, hστ, hc⟩ := hK.exists_coface hσ
    refine ((spansFace_iff_isBasis hc).mpr (h τ ⟨hτ, fun ρ hρ hτρ => ?_⟩)).mono hστ
    exact (eq_of_subset_of_card_le hτρ (by rw [hc]; exact hK.card_le hρ)).ge

end TopComb.QuasitoricManifolds
