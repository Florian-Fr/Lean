module

public import TopComb.Probability.RandomGraph.DeferredArrivalBudget

/-!
# Independence of the exceptional older-edge count from the arrival certificate

The total number of older edges other than the d prescribed parent
edges depends only on the actual graph, the root, and the final arrived
vertex set, not on which compatible serial certificate is used.
-/

@[expose] public section
noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [DecidableEq V]

namespace ArrivalRanks

variable {G : SimpleGraph V} {d : ℕ} {root A : Finset V}

omit [Fintype V] in
/-- The ordered older-neighbor pairs count each internal edge not
wholly in the root exactly once. -/
theorem olderNeighbors_sum_eq_internal_edges (C : ArrivalRanks G d root A) :
    (∑ x ∈ A \ root, (C.olderNeighbors x).card) =
      (knownInternal G A \ knownInternal G root).card := by
  let P := (A \ root).sigma C.olderNeighbors
  let e (p : Sigma fun _ : V => V) : Sym2 V := s(p.1,p.2)
  have hP : P.image e = knownInternal G A \ knownInternal G root := by
    ext E
    induction E using Sym2.ind with
    | _ x y =>
      constructor
      · intro h
        obtain ⟨⟨u,v⟩,hp,hE⟩ := mem_image.mp h
        obtain ⟨hu,hv⟩ := mem_sigma.mp hp
        obtain ⟨huA,hur⟩ := mem_sdiff.mp hu
        obtain ⟨hvA,hrank,hAdj⟩ := mem_filter.mp hv
        have hmem : s(u,v) ∈ knownInternal G A \ knownInternal G root := mem_sdiff.mpr
          ⟨(mem_knownInternal_iff G A u v).mpr ⟨huA,hvA,hAdj⟩,
            fun hm => hur ((mem_knownInternal_iff G root u v).mp hm).1⟩
        exact hE ▸ hmem
      · intro h
        obtain ⟨hm,hn⟩ := mem_sdiff.mp h
        obtain ⟨hxA,hyA,hAdj⟩ := (mem_knownInternal_iff G A x y).mp hm
        have hne : C.rank x ≠ C.rank y := by
          intro he
          by_cases hz : C.rank x=0
          · exact hn ((mem_knownInternal_iff G root x y).mpr
              ⟨(C.rank_zero x hxA).mp hz,(C.rank_zero y hyA).mp (he.symm.trans hz),hAdj⟩)
          · exact hAdj.ne (C.rank_inj x hxA y hyA (Nat.pos_of_ne_zero hz) he)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hyr : y ∉ root := fun hr => by
            have := (C.rank_zero y hyA).mpr hr
            omega
          exact mem_image.mpr ⟨⟨y,x⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hyA,hyr⟩,
            mem_filter.mpr ⟨hxA,hlt,hAdj.symm⟩⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · have hxr : x ∉ root := fun hr => by
            have := (C.rank_zero x hxA).mpr hr
            omega
          exact mem_image.mpr ⟨⟨x,y⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hxA,hxr⟩,
            mem_filter.mpr ⟨hyA,hlt,hAdj⟩⟩,rfl⟩
  have hinj : Set.InjOn e (P : Set (Sigma fun _ : V => V)) := by
    intro p hp q hq he
    obtain ⟨u,v⟩ := p
    obtain ⟨x,y⟩ := q
    have hp' := (mem_filter.mp (mem_sigma.mp hp).2).2.1
    have hq' := (mem_filter.mp (mem_sigma.mp hq).2).2.1
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · change C.rank v < C.rank u at hp'
      change C.rank u < C.rank v at hq'
      omega
  rw [← hP,card_image_of_injOn hinj,card_sigma]

omit [Fintype V] in
/-- The total extra count plus the number of prescribed edges is the
fixed count of all internal edges outside the root. -/
theorem extraTotal_add_prescribed_eq_edges (C : ArrivalRanks G d root A) :
    C.extraTotal + d*(A \ root).card = (knownInternal G A \ knownInternal G root).card := by
  rw [← C.olderNeighbors_sum_eq_internal_edges]
  unfold extraTotal
  rw [show d*(A \ root).card = ∑ _ ∈ A \ root, d by simp [Nat.mul_comm],← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hxA,hxr⟩ := mem_sdiff.mp hx
  rw [card_sdiff_of_subset (C.parent_subset_olderNeighbors x hxA hxr),C.parent_card x hxA hxr]
  have h := card_le_card (C.parent_subset_olderNeighbors x hxA hxr)
  rw [C.parent_card x hxA hxr] at h
  omega

omit [Fintype V] in
/-- Any two arrival certificates on the same graph and arrived set
give the same total exceptional-edge budget. -/
theorem extraTotal_eq (C C' : ArrivalRanks G d root A) : C.extraTotal = C'.extraTotal := by
  have h := C.extraTotal_add_prescribed_eq_edges
  have h' := C'.extraTotal_add_prescribed_eq_edges
  omega

end ArrivalRanks
end TopComb.RandomGraph
