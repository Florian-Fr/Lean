module

public import TopComb.Elser.Paths
public import TopComb.Elser.Marks

/-! # Extending a connected subtree by a path with one new chord -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}
variable {T R B : Finset E} {u v z : V}

theorem left_vert (G : Graph V E) (h : e ∈ B) : G.l e ∈ G.verts B :=
  mem_union_left _ (mem_image_of_mem _ h)

theorem right_vert (G : Graph V E) (h : e ∈ B) : G.r e ∈ G.verts B :=
  mem_union_right _ (mem_image_of_mem _ h)

theorem vert_sub (G : Graph V E) (hs : B ⊆ G.e) : G.verts B ⊆ G.v := by
  intro z hz
  rcases mem_union.mp hz with h|h <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  · exact (G.ends a (hs ha)).1
  exact (G.ends a (hs ha)).2

/-- A connected set of used edges whose tree edges span its vertices. -/
structure Graph.Stage (G : Graph V E) (T B : Finset E) : Prop where
  sub : B ⊆ G.e
  size : 2 ≤ #(G.verts B)
  joined : G.Joined (T ∩ B) (G.verts B)

theorem Graph.Stage.unique (hs : G.Stage T B) (ht : G.Tree T) (hx : x ∈ G.verts B)
    (hy : y ∈ G.verts B) (h : G.Link (T \ B) x y) : x = y := by
  apply ht.separate inter_subset_left (hs.joined x hx y hy)
  exact h.mono fun a ha => mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun hb =>
    (mem_sdiff.mp ha).2 (mem_inter.mp hb).2⟩

theorem Graph.Stage.root (hs : G.Stage T B) (ht : G.Tree T) (hx : x ∈ G.v) :
    ∃ y ∈ G.verts B, G.Link (T \ B) x y := by
  let P := fun z => ∃ y ∈ G.verts B, G.Link (T \ B) z y
  have hp (z) (hz : z ∈ G.verts B) : P z := ⟨z,hz,link_refl _ _ _⟩
  have hf : G.Flat T P := by
    intro a ha
    by_cases h : a ∈ B
    · exact iff_of_true (hp _ (left_vert G h)) (hp _ (right_vert G h))
    have he := link_edge G (mem_sdiff.mpr ⟨ha,h⟩)
    constructor
    · rintro ⟨y,hy,hl⟩
      exact ⟨y,hy,he.symm.trans hl⟩
    rintro ⟨y,hy,hl⟩
    exact ⟨y,hy,he.trans hl⟩
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs.size)
  exact (ht.conn z (vert_sub G hs.sub hz) x hx P hf).mp (hp z hz)

theorem Graph.Stage.chord (hs : G.Stage T B) (ht : G.Tree T) (hl : G.Loopless)
    (hc : G.Solid) (hb : B ≠ G.e) :
    ∃ e ∈ G.e \ B, ∃ x ∈ G.verts B, ∃ y ∈ G.verts B, x ≠ y ∧
      G.Link (insert e (T \ B)) x y := by
  obtain ⟨e,he,h'⟩ := not_subset.mp (show ¬ G.e ⊆ B from fun h => hb (Subset.antisymm hs.sub h))
  by_cases h : G.v ⊆ G.verts B
  · exact ⟨e,mem_sdiff.mpr ⟨he,h'⟩,_,h (G.ends _ he).1,_,h (G.ends _ he).2,
      hl _ he,link_edge G (mem_insert_self ..)⟩
  obtain ⟨z,hz,hz'⟩ := not_subset.mp h
  obtain ⟨x,hx,hxz⟩ := hs.root ht hz
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ G.verts B, y ≠ x := by
    by_contra! hn
    have hh := card_le_card (show G.verts B ⊆ {x} from fun y h => mem_singleton.mpr (hn y h))
    rw [card_singleton] at hh
    have := hs.size
    omega
  have hxv := vert_sub _ hs.sub hx
  let P := G.Link (T \ B) x
  have hno : ¬ (G.drop x).Flat (G.drop x).e P := by
    intro hf
    have hzy := hc x hxv z (mem_erase.mpr ⟨by rintro rfl; contradiction,hz⟩)
      y (mem_erase.mpr ⟨hne,vert_sub _ hs.sub hy⟩) P hf
    exact hne (hs.unique ht hx hy (hzy.mp hxz.symm)).symm
  unfold Graph.Flat at hno
  obtain ⟨a,ha,hf⟩ := (not_forall.mp hno).imp fun _ h => not_imp.mp h
  obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp ha
  have hne' : a ∉ B := fun h => hf (iff_of_false
    (fun h' => h₁ (hs.unique ht hx (left_vert _ h) h').symm)
    (fun h' => h₂ (hs.unique ht hx (right_vert _ h) h').symm))
  obtain ⟨u,hu,hu'⟩ := hs.root ht (G.ends a ha).1
  obtain ⟨v,hv,hv'⟩ := hs.root ht (G.ends a ha).2
  refine ⟨a,mem_sdiff.mpr ⟨ha,hne'⟩,u,hu,v,hv,?_,
    ((hu'.symm.mono (subset_insert _ _)).trans (link_edge _ (mem_insert_self ..))).trans
      (hv'.mono (subset_insert _ _))⟩
  rintro rfl
  exact hf ⟨fun h => (h.trans hu').trans hv'.symm,fun h => (h.trans hv').trans hu'.symm⟩

end TopComb.Elser
