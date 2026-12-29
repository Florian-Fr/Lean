module

public import TopComb.Probability.RandomGraph.NewmanDensityCollapseOps

/-! # Isolating a crosspolytope block

A closed star with the common outside neighbor from Claim 4.4 is an
actual crosspolytope boundary, attached to the rest at at most that
neighbor. A genuine high collapse sequence on the rest therefore
extends without destroying the boundary.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- With a common unique outside neighbor, the induced boundary is the
crosspolytope, and an almost-collapse of the complement of the closed star
extends to the entire flag complex. -/
theorem almostHighCollapsible_of_closed_cross_star {d : ℕ} (hd : 0 < d)
    {K : Set (Finset α)} (hflag : IsFlagFaces K) (hK : DownwardFaces K)
    {u : α} (hu : u ∈ newmanVertices K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ newmanVertexLink K u ↔ ∃ c,s ⊆ crosspolytopeFacet e c)
    (hdeg : ∀ a ∈ newmanNeighbors K u, newmanDegree K a = 2*(d+1))
    {w : α} (hwn : w ∉ insert u (newmanNeighbors K u))
    (hout : ∀ a ∈ newmanNeighbors K u, newmanOutsideNeighbors K u a = {w})
    (hrest : AlmostHighCollapsible (d+1)
      (inducedFaces K (↑(insert u (newmanNeighbors K u)) : Set α)ᶜ)) :
    AlmostHighCollapsible (d+1) K := by
  classical
  let N := newmanNeighbors K u
  let S := insert u N
  let W := insert w S
  let B := inducedFaces K (↑W : Set α)
  let R := inducedFaces K (↑S : Set α)ᶜ
  have huN : u ∉ N := fun h => (mem_newmanNeighbors.mp h).1 rfl
  have hwS : w ∉ S := hwn
  have hwN : w ∉ N := fun h => hwS (mem_insert_of_mem h)
  have hwne : w ≠ u := fun h => hwS (h ▸ Finset.mem_insert_self _ _)
  have hN : N = univ.map e := by
    change newmanNeighbors K u = _
    rw [← newmanVertices_link,newman_crossVertices e he]
  have hNc : N.card = 2*(d+1) := by
    rw [hN,card_map,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  have hSc : S.card = 2*(d+1)+1 := by
    change (insert u N).card = _
    rw [card_insert_of_notMem huN,hNc]
  have hWc : W.card = 2*(d+1)+2 := by
    change (insert w S).card = _
    rw [card_insert_of_notMem hwS,hSc]
  have hNsub : N ⊆ newmanVertices K := fun a ha =>
    mem_of_mem_erase (newmanNeighbors_subset_erase hK u ha)
  have hwAdj (a : α) (ha : a ∈ N) : w ∈ newmanNeighbors K a := by
    have hm : w ∈ newmanOutsideNeighbors K u a := by rw [hout a ha]; simp
    exact (mem_sdiff.mp hm).1
  have hwV : w ∈ newmanVertices K := by
    have hn : N.Nonempty := card_pos.mp (by rw [hNc]; omega)
    obtain ⟨a,ha⟩ := hn
    exact mem_of_mem_erase (newmanNeighbors_subset_erase hK a (hwAdj a ha))
  have hWV : W ⊆ newmanVertices K := by
    exact insert_subset hwV (insert_subset hu hNsub)
  have hBv : newmanVertices B = W := by
    rw [newmanVertices_induced]
    ext a
    simp only [mem_filter,Finset.mem_coe]
    exact ⟨And.right,fun ha => ⟨hWV ha,ha⟩⟩
  have hneighborW (a : α) (ha : a ∈ S) : newmanNeighbors K a ⊆ W := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact fun b hb => mem_insert_of_mem (mem_insert_of_mem hb)
    · intro b hb
      by_cases hbs : b ∈ S
      · exact mem_insert_of_mem hbs
      · have hm : b ∈ newmanOutsideNeighbors K u a := mem_sdiff.mpr ⟨hb,hbs⟩
        rw [hout a ha] at hm
        exact (Finset.mem_singleton.mp hm).symm ▸ Finset.mem_insert_self _ _
  have hBdeg (a : α) (ha : a ∈ S) : newmanDegree B a = 2*(d+1) := by
    have haW : a ∈ W := mem_insert_of_mem ha
    have heq : newmanNeighbors B a = newmanNeighbors K a := by
      rw [newmanNeighbors_induced (W := (↑W : Set α)) haW]
      ext b
      simp only [mem_filter,Finset.mem_coe]
      exact ⟨And.left,fun h => ⟨h,hneighborW a ha h⟩⟩
    simp only [newmanDegree,heq]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hNc
    · exact hdeg a ha
  have hwBdeg : newmanDegree B w = 2*(d+1) := by
    have heq : newmanNeighbors B w = N := by
      rw [newmanNeighbors_induced (W := (↑W : Set α)) (Finset.mem_insert_self _ _)]
      ext a
      constructor
      · intro ha
        simp only [mem_filter,Finset.mem_coe] at ha
        obtain ⟨han,haW⟩ := ha
        rcases Finset.mem_insert.mp haW with h|haS
        · exact ((mem_newmanNeighbors.mp han).1 h).elim
        · rcases Finset.mem_insert.mp haS with h|haN
          · exact (hwN (newmanNeighbors_symm.mp (h ▸ han))).elim
          · exact haN
      · intro ha
        simp only [mem_filter,Finset.mem_coe]
        exact ⟨newmanNeighbors_symm.mp (hwAdj a ha),
          mem_insert_of_mem (mem_insert_of_mem ha)⟩
    rw [newmanDegree,heq,hNc]
  have hBdegAll : ∀ a ∈ newmanVertices B, newmanDegree B a = 2*(d+1) := by
    intro a ha
    rw [hBv] at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hwBdeg
    · exact hBdeg _ ha
  have hBdown : DownwardFaces B := inducedFaces_downwardClosed _ _ hK
  have hBmiss : ∀ a ∈ newmanVertices B, ∃ b ∈ (newmanVertices B).erase a,
      b ∉ newmanNeighbors B a := by
    intro a ha
    have hca := hBdegAll a ha
    rw [hBv] at ha
    rw [hBv]
    by_contra! h
    have hsub : W.erase a ⊆ newmanNeighbors B a := h
    have hle := card_le_card hsub
    rw [card_erase_of_mem ha,hWc] at hle
    change _ ≤ newmanDegree B a at hle
    omega
  have hBc : NewmanCrosspolytopeFaces (d+1) B :=
    crosspolytopeFaces_of_min_degree (hflag.induced _) hBdown (by rw [hBv,hWc])
      ⟨w,by rw [hBv]; exact Finset.mem_insert_self _ _⟩
      (fun a ha => (hBdegAll a ha).ge) hBmiss
  have hBtop : CrosspolytopeTopFamily (d+1) B := by
    obtain ⟨e',he'⟩ := hBc
    intro s hs hsc
    obtain ⟨c,hc⟩ := (he' _).mp hs
    exact ⟨e',c,eq_of_subset_of_card_le hc (by rw [crosspolytopeFacet_card]; omega),
      fun b => (he' _).mpr ⟨b,Finset.Subset.rfl⟩⟩
  have hKR : K = R ∪ B := by
    ext s
    constructor
    · intro hs
      by_cases hmeet : ∃ a ∈ s, a ∈ S
      · obtain ⟨a,ha,haS⟩ := hmeet
        apply Or.inr
        refine ⟨hs,?_⟩
        intro b hb
        by_cases hba : b = a
        · exact hba.symm ▸ mem_insert_of_mem haS
        · exact hneighborW a haS (mem_newmanNeighbors.mpr ⟨hba,hK _ hs _
            (insert_subset ha (singleton_subset_iff.mpr hb))⟩)
      · apply Or.inl
        exact ⟨hs,fun a ha => fun hn => hmeet ⟨a,ha,hn⟩⟩
    · exact fun h => h.elim (fun h => h.1) (fun h => h.1)
  have hsep : ∀ s ∈ R, d+1 ≤ s.card → ∀ t ∈ B, ¬ s ⊆ t := by
    intro s hs hsc t ht hst
    have hsw : s ⊆ {w} := by
      intro a ha
      have haW : a ∈ W := ht.2 (hst ha)
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp haW).resolve_right (hs.2 ha))
    have hle := card_le_card hsw
    simp only [card_singleton] at hle
    omega
  rw [hKR]
  exact almostHighCollapsible_union_cross hrest hBtop hsep

end TopComb.RandomGraph
