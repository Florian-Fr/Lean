module

public import TopComb.FaceRingLocalCohomology.Gorenstein
public import TopComb.GTheorem.Generic
public import TopComb.DoublyCohenMacaulay.Basic

/-! # Homology spheres are doubly Cohen–Macaulay

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

open TauCeti FaceRingLocalCohomology DoublyCohenMacaulay SetChain
open StellarMoves (mem_deletion_singleton)
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {K L : PreAbstractSimplicialComplex ι}
  {n : ℕ} {k : Type*} [Field k]

omit [Fintype ι] [LinearOrder ι] in
private theorem aug_delete {s : Finset ι} {v : ι} :
    s ∈ augFaces (deletion K {v}) ↔ s ∈ augFaces K ∧ v ∉ s := by
  constructor
  · rintro (rfl|hs)
    · exact ⟨empty_mem_augFaces,notMem_empty _⟩
    exact ⟨.inr (mem_deletion_singleton.mp hs).1,(mem_deletion_singleton.mp hs).2⟩
  · rintro ⟨rfl|hs,hv⟩
    · exact empty_mem_augFaces
    exact .inr (mem_deletion_singleton.mpr ⟨hs,hv⟩)

theorem delete_sphere (h : IsGorensteinStar k K n) (v : ι) :
    IsCohenMacaulay k (deletion K {v}) := by
  have hs := isSphereLike_augFaces_iff.mpr h
  apply isCohenMacaulay_of_forall_acyc (D := n+1)
  · exact fun s h => hs.card_le s (aug_delete.mp h).1
  intro s ht j hj
  have hv := (aug_delete.mp ht).2
  have he : Leray.link (augFaces (deletion K {v})) s = linkAvoiding (augFaces K) s {v} := by
    ext t
    rw [Leray.mem_link,mem_linkAvoiding,aug_delete,disjoint_singleton_right,mem_union]
    tauto
  rw [he]
  by_cases he : j + #s + 1 < n+1
  · exact acyc_linkAvoiding hs.isLowerSet hs.acyc {v} s j (by rwa [card_singleton])
  have h' := hs.acyc_linkAvoiding (singleton_nonempty v) s (by rw [card_singleton]; omega)
  rwa [card_singleton,show n+1-#s-1=j by omega] at h'

/-- The deletion of each vertex has the same dimension, including in dimension zero. -/
theorem doubly_sphere (h : IsGorensteinStar k K n) : IsDoublyCohenMacaulay k K n := by
  refine ⟨h.isCohenMacaulay,h.exists_card_eq,h.1,fun v _ => delete_sphere h v,?_⟩
  intro v hv
  obtain ⟨T,hT,hvT,hc⟩ := isPure_iff.mp h.isPure _ hv
  replace hvT := singleton_subset_iff.mp hvT
  have hS : T.erase v ∈ augFaces K := augFaces_down T (.inr hT) _ (erase_subset _ _)
  have h' := GTheorem.ncard_facets_of_isGorensteinStar h hS
    (by rw [card_erase_of_mem hvT,hc]; omega)
  obtain ⟨U,⟨hu,hs,hu'⟩,hne⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
    (by rw [h']; decide : 1 < {U | U ∈ K ∧ T.erase v ⊆ U ∧ #U = n+1}.ncard)).exists_ne T
  refine ⟨U,hu,fun h => hne ?_,hu'⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by omega)
  exact (insert_erase hvT) ▸ insert_subset h hs

end TopComb.FlagPseudomanifolds
