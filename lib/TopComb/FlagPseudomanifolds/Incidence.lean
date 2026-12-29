module

public import TopComb.Combinatorics.Pseudomanifold.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import TopComb.CohenMacaulay.Basic

/-! # Incidences in closed flag complexes

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

/-- Vertices extending a face by one element. -/
def more (K : PreAbstractSimplicialComplex ι) (S : Finset ι) : Finset ι :=
  univ.filter fun v => v ∉ S ∧ insert v S ∈ K

theorem mem_more {v : ι} : v ∈ more K S ↔ v ∉ S ∧ insert v S ∈ K := by simp [more]

/-- Closed weak pseudomanifold of dimension `d−1`, with flag condition.
At `d = 1` the empty ridge has two extensions. -/
structure ClosedFlag (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop where
  flag : K.IsFlag
  pure : ∀ S : Finset ι, S = ∅ ∨ S ∈ K → ∃ T ∈ K, S ⊆ T ∧ #T = d
  two : ∀ S : Finset ι, S = ∅ ∨ S ∈ K → #S + 1 = d → #(more K S) = 2

omit [Fintype ι] [DecidableEq ι] in
theorem down (h : T ∈ K) (hs : S ⊆ T) (hne : S.Nonempty) : S ∈ K :=
  (K.isRelLowerSet_faces h).2 hs hne

omit [Fintype ι] in
theorem pair_mem (h : T ∈ K) {v w : ι} (hv : v ∈ T) (hw : w ∈ T) : {v,w} ∈ K :=
  down h (insert_subset hv (singleton_subset_iff.mpr hw)) (insert_nonempty _ _)

omit [Fintype ι] in
theorem insert_flag (hf : K.IsFlag) (h : S ∈ K) {x : ι} (hx : {x} ∈ K)
    (he : ∀ y ∈ S, {x,y} ∈ K) : insert x S ∈ K := by
  apply isFlag_iff.mp hf (insert_nonempty _ _)
  intro T ht hT hc
  by_cases h' : x ∈ T
  · have hle : T.erase x ⊆ S := by
      intro y hy
      exact (mem_insert.mp (hT (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hc' : #(T.erase x) ≤ 1 := by rw [card_erase_of_mem h']; omega
    rw [← insert_erase h']
    rcases (T.erase x).eq_empty_or_nonempty with ht'|ht'
    · rwa [ht',insert_empty_eq]
    obtain ⟨y,hy⟩ := card_eq_one.mp (le_antisymm hc' (card_pos.mpr ht'))
    rw [hy] at hle ⊢
    exact he y (singleton_subset_iff.mp hle)
  · exact down h (fun y hy => (mem_insert.mp (hT hy)).resolve_left
      (fun h => h' (h ▸ hy))) ht

theorem more_count (hc : #S = n) : #(more K S) = (K.incidentFacets n S).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun v _ => insert v S) ?_ ?_ ?_
  · intro v hv
    obtain ⟨h,h'⟩ := mem_more.mp hv
    exact mem_incidentFacets_iff.mpr ⟨h',subset_insert _ _,by rw [card_insert_of_notMem h,hc]⟩
  · intro u v hu hv he
    exact (mem_insert.mp (show u ∈ insert v S by rw [← he]; simp)).resolve_right
      (mem_more.mp hu).1
  · intro T ht
    obtain ⟨hT,hs,h⟩ := mem_incidentFacets_iff.mp ht
    obtain ⟨v,hv⟩ := card_eq_one.mp (show #(T \ S) = 1 by rw [card_sdiff_of_subset hs]; omega)
    have he : insert v S = T := by rw [insert_eq,← hv,sdiff_union_of_subset hs]
    have hv' : v ∈ T \ S := by simp [hv]
    exact ⟨v,mem_more.mpr ⟨(mem_sdiff.mp hv').2,he.symm ▸ hT⟩,he⟩

theorem closedFlag (hn : 1 ≤ n) (hK : K.IsWeakPseudomanifold n)
    (hb : K.pseudomanifoldBoundary n = ⊥) (hne : K ≠ ⊥) (hf : K.IsFlag) :
    ClosedFlag K (n+1) := by
  refine ⟨hf,fun S hs => ?_,fun S hs hc => ?_⟩
  · rcases hs with rfl|hs
    · obtain ⟨s,hs⟩ := exists_mem_of_ne_bot hne
      obtain ⟨T,hT,_,hc⟩ := isPure_iff.mp hK.isPure s hs
      exact ⟨T,hT,empty_subset _,hc⟩
    exact isPure_iff.mp hK.isPure S hs
  · have hc' : #S = n := by omega
    have hs' := hs.resolve_left (by rintro rfl; simp at hc'; omega)
    rw [more_count hc']
    exact ((isInteriorRidge_iff_ncard_of_finite (Set.toFinite _)).mp
      (Pseudomanifold.isInteriorRidge_of_closed hK hb (isRidge_iff.mpr ⟨hs',hc'⟩))).2

theorem ClosedFlag.card_le (h : ClosedFlag K d) (hs : S ∈ K) : #S ≤ d := by
  obtain ⟨T,_,ht,hc⟩ := h.pure S (Or.inr hs)
  exact (card_le_card ht).trans hc.le

end TopComb.FlagPseudomanifolds
