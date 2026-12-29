module

public import TopComb.Leray.ShatterVandermondeBasis

/-! # Complementary forms vanishing on an individual support

For each small support, the restrictions of the first t Vandermonde
rows span all linear forms on that support. Subtract the appropriate
combination from each complementary row. The resulting full basis is
obtained by an invertible shear, leaving the partial forms unchanged.
-/

@[expose] public section
noncomputable section
open Module Finset

universe u

namespace TopComb.Leray.ShatterKoszul

variable {ι F : Type u} [Fintype ι] [Field F] [CharP F 2]

/-- The additive part of the complementary-row shear: it vanishes on
all left basis vectors, and maps every right basis vector into their span. -/
def complementCorrection {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) : (ι → F) →ₗ[F] (ι → F) :=
  b.constr F (Sum.elim (fun _ => 0) (fun j => ∑ i, c j i • b (Sum.inl i)))

omit [Fintype ι] [CharP F 2] in
@[simp] theorem complementCorrection_inl {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) (i : I) : complementCorrection b c (b (Sum.inl i))=0 := by
  rw [complementCorrection,Basis.constr_basis]
  rfl

omit [Fintype ι] [CharP F 2] in
@[simp] theorem complementCorrection_inr {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) (j : J) : complementCorrection b c (b (Sum.inr j))=∑ i, c j i • b (Sum.inl i) := by
  rw [complementCorrection,Basis.constr_basis]
  rfl

omit [Fintype ι] [CharP F 2] in
theorem complementCorrection_square {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) : (complementCorrection b c).comp (complementCorrection b c)=0 := by
  apply b.ext
  intro ij
  cases ij with
  | inl i => simp
  | inr j => simp [LinearMap.comp_apply,map_sum,map_smul]

/-- In characteristic two the shear id+C is its own inverse, since C²=0. -/
def complementShear {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) : (ι → F) ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofInvolutive (LinearMap.id+complementCorrection b c) (by
    intro x
    change (x+complementCorrection b c x)+complementCorrection b c (x+complementCorrection b c x)=x
    have h := LinearMap.congr_fun (complementCorrection_square b c) x
    change complementCorrection b c (complementCorrection b c x)=0 at h
    rw [map_add,h,add_zero,add_assoc,← two_smul F,show (2:F)=0 by exact CharP.cast_eq_zero F 2,zero_smul,add_zero])

omit [Fintype ι] in
@[simp] theorem complementShear_inl {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) (i : I) : complementShear b c (b (Sum.inl i))=b (Sum.inl i) := by
  change b (Sum.inl i)+complementCorrection b c (b (Sum.inl i))=b (Sum.inl i)
  simp

omit [Fintype ι] in
@[simp] theorem complementShear_inr {I J : Type*} [Fintype I] (b : Basis (I ⊕ J) F (ι → F))
    (c : J → I → F) (j : J) : complementShear b c (b (Sum.inr j))=b (Sum.inr j)+∑ i, c j i • b (Sum.inl i) := by
  change b (Sum.inr j)+complementCorrection b c (b (Sum.inr j))=_
  simp

/-- A full basis extending the first t Vandermonde forms exists
whose extra rows vanish on the specified support S. -/
theorem exists_adjustedComplement {a : ι → F} (ha : Function.Injective a)
    {t : ℕ} (ht : t≤Fintype.card ι) (S : Finset ι) (hS : S.card≤t) :
    ∃ b : Basis (Fin t ⊕ Fin (Fintype.card ι-t)) F (ι → F),
      (∀ i, b (Sum.inl i)=vandermondeRows a t i) ∧
      (∀ j i, i∈S → b (Sum.inr j) i=0) := by
  let b := vandermondeSplitBasis ha ht
  have hrep (j : Fin (Fintype.card ι-t)) : ∃ c : Fin t → F, ∀ i : S,
      ∑ k, c k*a i^(k:ℕ)=b (Sum.inr j) i :=
    vandermonde_restrict_surjective ha S hS (fun i => b (Sum.inr j) i)
  choose c hc using hrep
  refine ⟨b.map (complementShear b c),?_,?_⟩
  · intro i
    rw [Basis.map_apply,complementShear_inl]
    exact vandermondeSplitBasis_inl ha ht i
  · intro j i hi
    rw [Basis.map_apply,complementShear_inr]
    have hh := hc j ⟨i,hi⟩
    have he : (∑ k, c j k • b (Sum.inl k)) i=b (Sum.inr j) i := by
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      simp_rw [show ∀ k, b (Sum.inl k)=vandermondeRows a t k from vandermondeSplitBasis_inl ha ht]
      exact hh
    change b (Sum.inr j) i+(∑ k, c j k • b (Sum.inl k)) i=0
    rw [he,← two_smul F,show (2:F)=0 by exact CharP.cast_eq_zero F 2,zero_smul]

end TopComb.Leray.ShatterKoszul
