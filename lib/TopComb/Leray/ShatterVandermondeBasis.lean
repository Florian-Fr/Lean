module

public import TopComb.Leray.ShatterKoszulParameters
public import TopComb.Leray.ShatterKoszulBasisChange
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Completing Vandermonde parameters to a basis of linear forms

For n variables, all n Vandermonde rows are a basis. Taking the first t rows as the
parameters and the later n-t rows as their complement gives exactly the two
families of forms needed for the two successive Koszul complexes.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Leray.ShatterKoszul

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The coefficient vectors of the Vandermonde forms. -/
def vandermondeRows (a : ι → K) (t : ℕ) (i : Fin t) : ι → K := fun j => a j ^ (i : ℕ)

/-- The full square Vandermonde matrix spans all coefficient vectors. -/
theorem vandermondeRows_span_top {a : ι → K} (ha : Function.Injective a) :
    Submodule.span K (Set.range (vandermondeRows a (Fintype.card ι))) = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨c,hc⟩ := vandermonde_restrict_surjective (t := Fintype.card ι) ha (univ : Finset ι) (by simp)
    (fun j => y j)
  have he : (∑ i, c i • vandermondeRows a (Fintype.card ι) i) = y := by
    funext j
    simpa [vandermondeRows] using hc ⟨j,mem_univ _⟩
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- The full family of n Vandermonde rows is a basis of the coefficient vector
space, not a hypothesized generic matrix. -/
def vandermondeFullBasis {a : ι → K} (ha : Function.Injective a) :
    Basis (Fin (Fintype.card ι)) K (ι → K) :=
  basisOfTopLeSpanOfCardEqFinrank (vandermondeRows a (Fintype.card ι))
    (vandermondeRows_span_top ha).ge (by simp)

theorem vandermondeFullBasis_apply {a : ι → K} (ha : Function.Injective a)
    (i : Fin (Fintype.card ι)) :
    vandermondeFullBasis ha i = vandermondeRows a (Fintype.card ι) i := by
  rw [vandermondeFullBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- The first t rows are independent, for every t at most n. -/
theorem vandermondeRows_linearIndependent {a : ι → K} (ha : Function.Injective a)
    {t : ℕ} (ht : t ≤ Fintype.card ι) : LinearIndependent K (vandermondeRows a t) := by
  have h := (vandermondeFullBasis ha).linearIndependent.comp (Fin.castLE ht) (Fin.castLE_injective ht)
  convert h using 1
  funext i j
  rw [Function.comp_apply, vandermondeFullBasis_apply]
  rfl

/-- The complement basis is given explicitly by powers t through n-1. -/
def vandermondeSplitBasis {a : ι → K} (ha : Function.Injective a) {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    Basis (Fin t ⊕ Fin (Fintype.card ι-t)) K (ι → K) :=
  (vandermondeFullBasis ha).reindex
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))).symm)

theorem vandermondeSplitBasis_inl {a : ι → K} (ha : Function.Injective a) {t : ℕ}
    (ht : t ≤ Fintype.card ι) (i : Fin t) :
    vandermondeSplitBasis ha ht (Sum.inl i) = vandermondeRows a t i := by
  rw [vandermondeSplitBasis, Basis.reindex_apply, Equiv.symm_symm, vandermondeFullBasis_apply]
  rfl

theorem vandermondeSplitBasis_inr {a : ι → K} (ha : Function.Injective a) {t : ℕ}
    (ht : t ≤ Fintype.card ι) (i : Fin (Fintype.card ι-t)) :
    vandermondeSplitBasis ha ht (Sum.inr i) = fun j => a j ^ (t + (i : ℕ)) := by
  rw [vandermondeSplitBasis, Basis.reindex_apply, Equiv.symm_symm, vandermondeFullBasis_apply]
  rfl

/-- The completed row family, using a sum index to distinguish the two Koszul factors. -/
def completedForms (a : ι → K) (t : ℕ) : Fin t ⊕ Fin (Fintype.card ι-t) → ι → K :=
  Sum.elim (vandermondeRows a t) (fun i j => a j ^ (t + (i : ℕ)))

theorem vandermondeSplitBasis_eq_completedForms {a : ι → K} (ha : Function.Injective a)
    {t : ℕ} (ht : t ≤ Fintype.card ι) :
    ⇑(vandermondeSplitBasis ha ht) = completedForms a t := by
  funext i
  cases i with
  | inl i => exact vandermondeSplitBasis_inl ha ht i
  | inr i => exact vandermondeSplitBasis_inr ha ht i


end TopComb.Leray.ShatterKoszul

namespace TopComb.Leray.ShatterKoszul

universe u

variable {ι K : Type u} [Fintype ι] [Field K]

/-- The general basis-change formula, applied to coordinate forms and identity on the
coefficient vector space, is exactly the given basis of linear forms. -/
theorem transformedForms_coordinateBasis {J : Type*} [DecidableEq ι]
    (b : Basis J K (ι → K)) (j : J) :
    RestrictionDiagram.transformedForms (ι:=ι) b (Pi.basisFun K ι) LinearMap.id
      (RestrictionDiagram.coordinateForms (ι:=ι) (K:=K)) j = b j := by
  funext v
  simp only [RestrictionDiagram.transformedForms, LinearMap.id_apply, Basis.coord_apply,
    Pi.basisFun_repr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp [RestrictionDiagram.coordinateForms]
  · intro i _ hiv
    simp [RestrictionDiagram.coordinateForms, Ne.symm hiv]
  · simp

/-- The completed Vandermonde family is exactly the transformed coordinate forms in the
verified invertible Koszul basis change. -/
theorem transformedForms_vandermondeSplitBasis {a : ι → K} (ha : Function.Injective a)
    {t : ℕ} (ht : t ≤ Fintype.card ι) [DecidableEq ι] :
    RestrictionDiagram.transformedForms (ι:=ι) (vandermondeSplitBasis ha ht) (Pi.basisFun K ι)
      LinearMap.id (RestrictionDiagram.coordinateForms (ι:=ι) (K:=K)) = completedForms a t := by
  funext j
  rw [transformedForms_coordinateBasis, vandermondeSplitBasis_eq_completedForms ha ht]

end TopComb.Leray.ShatterKoszul
