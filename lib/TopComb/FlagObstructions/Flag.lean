module

public import TopComb.FlagObstructions.Classification
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex

/-!
# Obstructions to shellability among flag complexes

Theorem 18 of arXiv:0810.0311 is expressed directly for a finite flag complex. The relevant
graph is the complement of its one-skeleton on the given set of vertices.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex SimpleGraph TauCeti.SetLike
open TopComb.ShellabilityObstructions TopComb.IndCx

namespace TopComb.FlagObstructions

variable {V : Type} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  {A : Finset V} {G : SimpleGraph V}

/-- Note 2 of arXiv:0810.0311, for a flag complex with finite vertex set. -/
theorem eq_indPre_compl (hf : K.IsFlag) (ha : (A : Set V) = K.vertices) :
    K = indPre K.oneSkeletonᶜ A := by
  refine SetLike.ext fun s => ?_
  constructor
  · intro hs
    refine ⟨face_nonempty hs,coe_subset.mp ((subset_vertices hs).trans_eq ha.symm),
      fun i hi j hj e => ?_⟩
    obtain ⟨hne,h⟩ := (compl_adj _ _ _).mp e
    exact h (oneSkeleton_adj.mpr ⟨hne,mem_of_subset hs
      (insert_subset hi (singleton_subset_iff.mpr hj)) (insert_nonempty _ _)⟩)
  rintro ⟨hne,hs,hind⟩
  rw [isFlag_def] at hf
  apply hf hne
  intro t ht hts hc
  have ht' := card_pos.mpr ht
  rcases show #t = 1 ∨ #t = 2 by omega with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    have hi : i ∈ K.vertices := by rw [← ha]; exact hs (hts (mem_singleton_self i))
    exact hi
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  refine (oneSkeleton_adj.mp ?_).2
  by_contra hn
  exact hind i (hts (by simp)) j (hts (by simp)) ((compl_adj _ _ _).mpr ⟨hij,hn⟩)

omit [DecidableEq V] in
private theorem sub_indPre {B : Finset V} (h : B ⊆ A) :
    subcomplexOn (indPre G A) (B : Set V) = indPre G B := by
  refine SetLike.ext fun s => ?_
  rw [mem_subcomplexOn,coe_subset]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun e => ⟨⟨e.1,e.2.1.trans h,e.2.2⟩,e.2.1⟩⟩

/-- Theorem 18 of R. Woodroofe, *Vertex decomposable graphs and obstructions to shellability*,
arXiv:0810.0311. A finite flag complex is an obstruction exactly when the complement of
its graph on the vertices is a cycle of length four or at least six. -/
theorem flag_obstruction_iff (hf : K.IsFlag) (ha : (A : Set V) = K.vertices) :
    (¬ IsNonpureShellable K ∧ ∀ S ⊂ K.vertices, IsNonpureShellable (K.restrict S)) ↔
      ∃ n, (n = 4 ∨ 6 ≤ n) ∧ ∃ f : cycleGraph n ↪g K.oneSkeletonᶜ, points f = A := by
  classical
  rw [← obstruction_iff,← ha]
  have he := eq_indPre_compl hf ha
  refine and_congr (by rw [← he]) ?_
  constructor
  · intro h B hb
    rw [← sub_indPre (G := K.oneSkeletonᶜ) hb.1,← he]
    exact isNonpureShellable_restrict_iff_subcomplexOn.mp (h B (coe_ssubset.mpr hb))
  intro h S hs
  have hfS := A.finite_toSet.subset hs.1
  have he' : (hfS.toFinset : Set V) = S := hfS.coe_toFinset
  have hsub : hfS.toFinset ⊂ A := coe_ssubset.mp (he'.symm ▸ hs)
  have hh := h _ hsub
  rw [← sub_indPre (G := K.oneSkeletonᶜ) hsub.1,← he,he'] at hh
  exact isNonpureShellable_restrict_iff_subcomplexOn.mpr hh

end TopComb.FlagObstructions
