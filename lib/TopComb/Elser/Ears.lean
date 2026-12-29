module

public import TopComb.Elser.Extension

/-! # Ear decompositions compatible with a given spanning tree -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}
variable {T R B : Finset E} {u v z : V}

/-- Successive ears with accumulated edge set B. The initial term is
a cycle. At each step just the two endpoints of the added path are old,
and every term contains exactly one edge outside the spanning tree. -/
inductive Graph.Ears (G : Graph V E) (T : Finset E) :
    List (Finset E) → Finset E → Prop
  | start {D : Finset E} (cycle : G.Cycle D) (chord : #(D \ T) = 1) : Ears G T [D] D
  | step {L : List (Finset E)} {B D : Finset E} {x y : V}
      (prev : Ears G T L B) (path : G.Path D x y) (disj : Disjoint B D)
      (meet : G.verts B ∩ G.verts D = {x,y}) (chord : #(D \ T) = 1) :
      Ears G T (L ++ [D]) (B ∪ D)

theorem Graph.Stage.add (hs : G.Stage T B) (ht : G.Tree T) (hl : G.Loopless)
    (hc : G.Solid) (hb : B ≠ G.e) {L} (hL : G.Ears T L B) :
    ∃ D, B ⊂ B ∪ D ∧ G.Stage T (B ∪ D) ∧ G.Ears T (L ++ [D]) (B ∪ D) := by
  obtain ⟨a,ha,x,hx,y,hy,hne,hxy⟩ := hs.chord ht hl hc hb
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨D,hd,hp⟩ := hxy.minimal hne
  have hna : a ∉ T := fun h => hne (hs.unique ht hx hy
    (hxy.mono (insert_subset (mem_sdiff.mpr ⟨h,ha'⟩) (Subset.refl _))))
  have hu : D.erase a ⊆ T \ B := fun i hi => (mem_insert.mp
    (hd (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  have had : a ∈ D := by
    by_contra h
    rw [erase_eq_of_notMem h] at hu
    exact hne (hs.unique ht hx hy (hp.2.1.mono hu))
  have hd' : Disjoint B D := by
    rw [disjoint_left]
    intro i hi hi'
    rcases mem_insert.mp (hd hi') with rfl|h
    · contradiction
    exact (mem_sdiff.mp h).2 hi
  have hi : G.verts B ∩ G.verts D = {x,y} := by
    refine Subset.antisymm ?_ (insert_subset
      (mem_inter.mpr ⟨hx,hp.2.1.incident hne⟩) (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨hy,hp.2.1.symm.incident hne.symm⟩)))
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_inter.mp hw
    rcases hp.ends had hw' with h|h
    · exact mem_insert.mpr (Or.inl (hs.unique ht hx hw (h.mono hu)).symm)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hs.unique ht hy hw (h.mono hu)).symm))
  have hch : #(D \ T) = 1 := by
    apply card_eq_one.mpr
    refine ⟨a,Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨had,hna⟩))⟩
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact mem_singleton.mpr ((mem_insert.mp (hd hz)).resolve_right
      fun h => hz' (mem_sdiff.mp h).1)
  refine ⟨D,⟨subset_union_left,fun h => ha' (h (mem_union_right _ had))⟩,?_,
    hL.step hp hd' hi hch⟩
  have he : G.verts (B ∪ D) = G.verts B ∪ G.verts D := by
    simp [Graph.verts,image_union,union_left_comm,union_comm]
  refine ⟨union_subset hs.sub (hd.trans (insert_subset ha (sdiff_subset.trans ht.sub))),
    hs.size.trans (card_le_card (he.symm ▸ subset_union_left)),?_⟩
  have hjoin (z) (hz : z ∈ G.verts (B ∪ D)) : G.Link (T ∩ (B ∪ D)) x z := by
    have hj (w) (hw : w ∈ G.verts B) := (hs.joined _ hx _ hw).mono
      (inter_subset_inter (Subset.refl T) (show B ⊆ B ∪ D from subset_union_left))
    have hh : D.erase a ⊆ T ∩ (B ∪ D) := fun _ hm => mem_inter.mpr
      ⟨(mem_sdiff.mp (hu hm)).1,mem_union_right _ (mem_erase.mp hm).2⟩
    rw [he] at hz
    rcases mem_union.mp hz with h|h
    · exact hj z h
    rcases hp.ends had h with hx'|hy'
    · exact hx'.mono hh
    exact (hj y hy).trans (hy'.mono hh)
  exact fun u h v h' => (hjoin u h).symm.trans (hjoin v h')

end TopComb.Elser
