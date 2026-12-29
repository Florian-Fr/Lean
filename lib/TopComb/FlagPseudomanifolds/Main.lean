module

public import TopComb.FlagPseudomanifolds.Cross
public import TopComb.FlagPseudomanifolds.Faces
public import TopComb.FlagPseudomanifolds.Subdivision
public import TopComb.FlagPseudomanifolds.Lower

/-! # Flag pseudomanifolds and homology spheres

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical


open BannerComplexes DoublyCohenMacaulay
variable {ι : Type*} [Fintype ι] [de : DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

theorem aug_count (K : PreAbstractSimplicialComplex ι) (i : ℕ) :
    K.augFaceCount i = #(supers K ∅ i) := by
  rcases i with _|i
  · rw [augFaceCount_zero]
    have he : supers K ∅ 0 = {∅} := by
      ext t
      rw [mem_supers,card_eq_zero,mem_singleton]
      exact ⟨fun h => h.2.2,by rintro rfl; exact ⟨.inl rfl,empty_subset _,rfl⟩⟩
    rw [he,card_singleton]
  rw [augFaceCount_succ,faceCount_def,← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq,mem_coe,mem_supers_pos (Nat.succ_pos i),empty_subset,true_and]

/-- Theorems 1.1 and 1.2 and Proposition 2.2. Here `n` is the dimension
of the complex. Each ridge, including the empty one for dimension zero,
has exactly two extensions. -/
theorem pseudomanifold (hk : K.IsPseudomanifold n) (hne : K ≠ ⊥) (hf : K.IsFlag)
    (hr : ∀ s, s = ∅ ∨ s ∈ K → #s = n → #(more K s) = 2) :
    (vertexGraph K).IsVertexConnected ((2*n : ℕ) : ℕ∞) ∧
    HasCrossSubdivision K (n+1) ∧
    ∀ i ≤ n+1, (cross (n+1)).augFaceCount i ≤ K.augFaceCount i := by
  have hp := hk.isWeakPseudomanifold.isPure
  have h : ClosedFlag K (n+1) := by
    refine ⟨hf,fun s hs => ?_,fun s hs he => hr s hs (by omega)⟩
    rcases hs with rfl|hs
    · obtain ⟨s,hs⟩ := exists_mem_of_ne_bot hne
      obtain ⟨t,ht,_,hc⟩ := isPure_iff.mp hp s hs
      exact ⟨t,ht,empty_subset _,hc⟩
    exact isPure_iff.mp hp _ hs
  refine ⟨?_,subdivision h,fun i hi => ?_⟩
  · by_cases hn : n = 0
    · rw [hn,mul_zero,Nat.cast_zero,SimpleGraph.isVertexConnected_zero]
      obtain ⟨v,hv⟩ := Pseudomanifold.exists_singleton_mem_of_ne_bot hne
      exact ⟨⟨v,hv⟩⟩
    apply connected (by omega) hk _ hne hf
    apply pseudomanifoldBoundary_eq_bot_iff.mpr
    intro s hs
    obtain ⟨hs,he⟩ := isBoundaryRidge_iff.mp hs
    obtain ⟨hs,hc⟩ := isRidge_iff.mp hs
    have ht := hr s (.inr hs) hc
    rw [more_count hc] at ht
    rw [← (Set.toFinite _).cast_ncard_eq,ht] at he
    exact absurd he (by decide)
  · rw [cross_count,aug_count]
    exact face_count h hi

variable {k : Type*} [Field k]

/-- Theorem 1.3, comparison with the cross-polytope boundary. -/
theorem h_numbers (h : IsDoublyCohenMacaulay k K n) (hf : K.IsFlag) (i : ℕ) :
    (cross (n+1)).hNumber (n+1) i ≤ K.hNumber (n+1) i := by
  let o := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [Subsingleton.elim de o.toDecidableEq] at h
  rw [cross_number]
  exact lower h hf i

/-- The homology sphere assertion of the abstract over any field. -/
theorem sphere_numbers (h : IsGorensteinStar k K n) (hf : K.IsFlag) (i : ℕ) :
    (cross (n+1)).hNumber (n+1) i ≤ K.hNumber (n+1) i := by
  let o := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [Subsingleton.elim de o.toDecidableEq] at h
  rw [cross_number]
  exact sphere_lower h hf i

end TopComb.FlagPseudomanifolds
