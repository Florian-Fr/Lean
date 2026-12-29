module

public import TopComb.Elser.Sides

/-! # Edge paths and spanning trees in the cut description of connectivity -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}
variable {T R B : Finset E} {u v z : V}

/-- Vertices incident to an edge family. -/
def Graph.verts (G : Graph V E) (D : Finset E) := D.image G.l ∪ D.image G.r

/-- A path is an inclusion-minimal connecting edge set with distinct endpoints. -/
def Graph.Path (G : Graph V E) (D : Finset E) (x y : V) :=
  x ≠ y ∧ G.Link D x y ∧ ∀ e ∈ D, ¬ G.Link (D.erase e) x y

/-- A cycle consists of an edge and a path joining its ends. -/
def Graph.Cycle (G : Graph V E) (D : Finset E) :=
  ∃ e ∈ D, G.Path (D.erase e) (G.l e) (G.r e)

/-- A spanning tree consists of a connected spanning edge set in which
deleting any edge disconnects its two ends. -/
structure Graph.Tree (G : Graph V E) (T : Finset E) : Prop where
  sub : T ⊆ G.e
  conn : G.Joined T G.v
  essential : ∀ e ∈ T, ¬ G.Link (T.erase e) (G.l e) (G.r e)

theorem Graph.Link.mono (h : G.Link D x y) (hs : D ⊆ B) : G.Link B x y :=
  fun P hp => h P (fun _ ha => hp _ (hs ha))

theorem Graph.Link.incident (h : G.Link D x y) (hne : x ≠ y) : x ∈ G.verts D := by
  by_contra hn
  have hf : G.Flat D (fun z => z = x) := by
    intro a ha
    exact iff_of_false (fun he => hn (mem_union_left _ (mem_image.mpr ⟨a,ha,he⟩)))
      (fun he => hn (mem_union_right _ (mem_image.mpr ⟨a,ha,he⟩)))
  exact hne ((h _ hf).mp rfl).symm

theorem Graph.Link.minimal (h : G.Link B x y) (hne : x ≠ y) :
    ∃ D ⊆ B, G.Path D x y := by
  let F := B.powerset.filter fun D => G.Link D x y
  obtain ⟨D,hd,hm⟩ := exists_min_image F card ⟨B,by simp [F,h]⟩
  obtain ⟨hs,h'⟩ := mem_filter.mp hd
  have hs := mem_powerset.mp hs
  exact ⟨D,hs,hne,h',fun a ha hn => (card_erase_lt_of_mem ha).not_ge
    (hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),hn⟩))⟩

theorem flat_link (G : Graph V E) (B : Finset E) (x : V) : G.Flat B (G.Link B x) :=
  fun _ ha => ⟨fun h => h.trans (link_edge G ha),fun h => h.trans (link_edge G ha).symm⟩

theorem Graph.Path.symm (h : G.Path D x y) : G.Path D y x :=
  ⟨h.1.symm,h.2.1.symm,fun a ha h' => h.2.2 a ha h'.symm⟩

theorem Graph.Path.cross (h : G.Path D x y) (he : e ∈ D) :
    G.Link (D.erase e) x (G.l e) ∨ G.Link (D.erase e) x (G.r e) := by
  by_contra! hn
  apply h.2.2 _ he
  have hf : G.Flat D (G.Link (D.erase e) x) := by
    intro a ha
    by_cases hh : a = e
    · subst a; exact iff_of_false hn.1 hn.2
    exact flat_link _ _ _ a (mem_erase.mpr ⟨hh,ha⟩)
  exact (h.2.1 _ hf).mp (link_refl _ _ _)

theorem Graph.Path.cross_pair (h : G.Path D x y) (he : e ∈ D) :
    (G.Link (D.erase e) x (G.l e) ∧ G.Link (D.erase e) y (G.r e)) ∨
    (G.Link (D.erase e) x (G.r e) ∧ G.Link (D.erase e) y (G.l e)) := by
  rcases h.cross he with hl|hr <;> rcases h.symm.cross he with hl'|hr'
  · exact (h.2.2 _ he (hl.trans hl'.symm)).elim
  · exact Or.inl ⟨hl,hr'⟩
  · exact Or.inr ⟨hr,hl'⟩
  exact (h.2.2 _ he (hr.trans hr'.symm)).elim

theorem Graph.Path.connected (h : G.Path D x y) (hz : z ∈ G.verts D) :
    G.Link D x z := by
  have hp (a) (ha : a ∈ D) : G.Link D x (G.l a) ∧ G.Link D x (G.r a) := by
    rcases h.cross ha with h|h
    · exact ⟨h.mono (erase_subset _ _),(h.mono (erase_subset _ _)).trans (link_edge G ha)⟩
    exact ⟨(h.mono (erase_subset _ _)).trans (link_edge G ha).symm,h.mono (erase_subset _ _)⟩
  rcases mem_union.mp hz with hz|hz <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  · exact (hp a ha).1
  exact (hp a ha).2


theorem Graph.Path.ends (h : G.Path D x y) (he : e ∈ D) (hz : z ∈ G.verts D) :
    G.Link (D.erase e) x z ∨ G.Link (D.erase e) y z := by
  let P := fun v => G.Link (D.erase e) x v ∨ G.Link (D.erase e) y v
  have hf : G.Flat D P := by
    intro a ha
    by_cases hh : a = e
    · subst a
      rcases h.cross_pair he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact iff_of_true (Or.inl h₁) (Or.inr h₂)
      exact iff_of_true (Or.inr h₂) (Or.inl h₁)
    have h' := mem_erase.mpr ⟨hh,ha⟩
    exact or_congr (flat_link _ _ _ _ h') (flat_link _ _ _ _ h')
  exact (h.connected hz P hf).mp (Or.inl (link_refl _ _ _))

theorem Graph.Tree.separate (h : G.Tree T) (hd : D ⊆ T)
    (hh : G.Link D x y) (h' : G.Link (T \ D) x y) : x = y := by
  by_contra hn
  obtain ⟨B,hB,hp⟩ := h'.minimal hn
  obtain ⟨e,he⟩ : B.Nonempty := by
    have := hp.2.1.incident hn
    by_contra! h
    simp [Graph.verts,h] at this
  have h₁ : D ⊆ T.erase e :=
    subset_erase.mpr ⟨hd,(mem_sdiff.mp (hB he)).2⟩
  have h₂ : B.erase e ⊆ T.erase e := erase_subset_erase _ (hB.trans sdiff_subset)
  apply h.essential _ (mem_sdiff.mp (hB he)).1
  rcases hp.cross_pair he with ⟨hl,hr⟩|⟨hr,hl⟩
  · exact ((hl.mono h₂).symm.trans (hh.mono h₁)).trans (hr.mono h₂)
  exact ((hl.mono h₂).symm.trans (hh.mono h₁).symm).trans (hr.mono h₂)

end TopComb.Elser
