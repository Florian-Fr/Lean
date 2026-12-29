module

public import TopComb.Elser.Ears
import TopComb.Elser.Criterion

/-! # An ear decomposition with prescribed tree, arXiv:1905.11330 -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}
variable {T R B : Finset E} {u v z : V}

theorem outside_tree (hg : G.Conn) (hl : G.Loopless) (hc : G.Solid)
    (hn : 3 ≤ #G.v) (ht : G.Tree T) : ∃ e ∈ G.e, e ∉ T := by
  by_contra! hh
  obtain ⟨a,ha⟩ := has_edge hg (by omega)
  obtain ⟨hx,hy⟩ := G.ends _ ha
  have hne := hl _ ha
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show #({G.l a,G.r a} : Finset V) < #G.v by simp [hne]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hz'
  have h₁ := hc (G.l a) hx (G.r a) (mem_erase.mpr ⟨hne.symm,hy⟩)
    z (mem_erase.mpr ⟨hz'.1,hz⟩)
  have h₂ := hc (G.r a) hy (G.l a) (mem_erase.mpr ⟨hne,hx⟩)
    z (mem_erase.mpr ⟨hz'.2,hz⟩)
  apply ht.essential a (hh a ha)
  intro P hp
  refine (h₂ P ?_).trans (h₁ P ?_).symm
  · intro b hb
    obtain ⟨hb,_,hne⟩ := mem_filter.mp hb
    exact hp b (mem_erase.mpr ⟨by rintro rfl; contradiction,hh _ hb⟩)
  intro b hb
  obtain ⟨hb,hne,_⟩ := mem_filter.mp hb
  exact hp b (mem_erase.mpr ⟨by rintro rfl; contradiction,hh _ hb⟩)

theorem first_cycle (ht : G.Tree T) (hl : G.Loopless) (he : e ∈ G.e) (hne : e ∉ T) :
    ∃ B, G.Stage T B ∧ G.Ears T [B] B := by
  obtain ⟨hx,hy⟩ := G.ends e he
  have hne' := hl e he
  obtain ⟨D,hd,hp⟩ := (ht.conn _ hx _ hy).minimal hne'
  have h : e ∉ D := fun h => hne (hd h)
  have heq : G.verts (insert e D) ⊆ G.verts D := by
    simp only [Graph.verts,image_insert]
    exact union_subset
      (insert_subset (hp.2.1.incident hne') subset_union_left)
      (insert_subset (hp.2.1.symm.incident hne'.symm) subset_union_right)
  have hs : D ⊆ T ∩ insert e D := subset_inter hd (subset_insert _ _)
  refine ⟨insert e D,⟨insert_subset he (hd.trans ht.sub),?_,fun u hu v hv =>
    ((hp.connected (heq hu)).symm.trans (hp.connected (heq hv))).mono hs⟩,
    .start ⟨e,mem_insert_self ..,by rwa [erase_insert h]⟩ ?_⟩
  · exact one_lt_card.mpr ⟨_,left_vert _ (mem_insert_self ..),_,
      right_vert _ (mem_insert_self ..),hne'⟩
  apply card_eq_one.mpr
  exact ⟨e,Subset.antisymm (fun _ h => mem_singleton.mpr ((mem_insert.mp
    (mem_sdiff.mp h).1).resolve_right fun h' => (mem_sdiff.mp h).2 (hd h')))
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_insert_self ..,hne⟩))⟩

/-- Theorem 7.2. Every spanning tree in a two-connected loopless graph
admits a compatible ear decomposition. -/
theorem ear_decomposition (hg : G.Conn) (hl : G.Loopless) (hc : G.Solid)
    (hn : 3 ≤ #G.v) (ht : G.Tree T) : ∃ L, G.Ears T L G.e := by
  obtain ⟨e,he,hne⟩ := outside_tree hg hl hc hn ht
  obtain ⟨B,hs,hL⟩ := first_cycle ht hl he hne
  let F := G.e.powerset.filter fun A => G.Stage T A ∧ ∃ L, G.Ears T L A
  have hf : F.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hs.sub,hs,_,hL⟩⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image F card hf
  obtain ⟨_,ha,L,hl'⟩ := mem_filter.mp ha
  by_cases heq : A = G.e
  · exact ⟨L,heq ▸ hl'⟩
  obtain ⟨D,hd,hs',h'⟩ := ha.add ht hl hc heq hl'
  exact ((card_lt_card hd).not_ge (hmax _
    (mem_filter.mpr ⟨mem_powerset.mpr hs'.sub,hs',_,h'⟩))).elim

end TopComb.Elser
