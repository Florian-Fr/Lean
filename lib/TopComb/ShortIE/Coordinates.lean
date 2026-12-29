module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Finset.Max

/-! # Coordinate complements

For the lower bound of arXiv:1207.2591, count subspaces by first
choosing a complementary coordinate subspace. The number of choices
of the coordinate set is at most two to the ambient dimension.
-/

@[expose] public section
noncomputable section
namespace TopComb.ShortIE

open Finset Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {d k : ℕ}

/-- The coordinate subspace supported on `S`. -/
def coordinate (b : Basis (Fin d) K E) (S : Finset (Fin d)) : Submodule K E :=
  Submodule.span K (b '' (S : Set (Fin d)))

theorem coordinate_complement (b : Basis (Fin d) K E) (W : Submodule K E) :
    ∃ S, IsCompl W (coordinate b S) := by
  classical
  let P := univ.filter fun S => Disjoint W (coordinate b S)
  have hn : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [coordinate]⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image P card hn
  have hd := (mem_filter.mp hs).2
  refine ⟨S,hd,codisjoint_iff.mpr ?_⟩
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_contra h
  have hi : i ∉ S := by
    intro hi
    exact h (show b i ∈ W ⊔ coordinate b S from
      (show coordinate b S ≤ W ⊔ coordinate b S from le_sup_right)
        (Submodule.subset_span ⟨i,hi,rfl⟩))
  have ht : insert i S ∈ P := by
    have he : coordinate b (insert i S) = coordinate b S ⊔ Submodule.span K {b i} := by
      rw [coordinate,coordinate,coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [he]
    exact hd.disjoint_sup_right_of_disjoint_sup_left
      (Submodule.disjoint_span_singleton_of_notMem h)
  have := hm _ ht
  rw [card_insert_of_notMem hi] at this
  omega

theorem half_dimension (b : Basis (Fin (2*k)) K E) :
    ∃ W : Submodule K E, finrank K W = k := by
  let e := Fin.castLEEmb (show k ≤ 2*k by omega)
  have h := b.linearIndependent.comp e e.injective
  exact ⟨_,(finrank_span_eq_card h).trans (Fintype.card_fin _)⟩

end TopComb.ShortIE
