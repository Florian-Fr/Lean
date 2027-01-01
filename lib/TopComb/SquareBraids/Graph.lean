module

public import TopComb.SquareBraids.Holes
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The simplicial model with one vacancy

The dual cell has one ingredient. Its support identifies the cell
with a nonempty face of the graph on the board vertices.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open Finset

variable {V : Type u} {G : Board V} {r : ℕ}

/-- The graph of a board as a simplicial complex. -/
def graph (G : Board V) : AbstractSimplicialComplex V where
  faces := {s | s.card = 1 ∨ G.allowed s ∧ s.card = 2}
  singleton_mem _ := Or.inl (card_singleton _)
  isRelLowerSet_faces := by
    intro s hs
    have hh : s.card = 1 ∨ G.allowed s ∧ s.card = 2 := hs
    have hl : 0 < s.card ∧ s.card ≤ 2 := by rcases hh with h|h <;> omega
    refine ⟨card_pos.mp hl.1,?_⟩
    intro t ht hne
    by_cases he : t = s
    · exact he.symm ▸ hs
    have hlt := card_lt_card (show t ⊂ s from ⟨ht,fun h => he (Subset.antisymm ht h)⟩)
    have := card_pos.mpr hne
    exact Or.inl (by omega)

theorem mem_graph {s : Finset V} :
    s ∈ graph G ↔ s.card = 1 ∨ G.allowed s ∧ s.card = 2 := Iff.rfl

theorem bound_graph (s : Finset V) (hs : s ∈ graph G) : s.card ≤ 2 := by
  rcases mem_graph.mp hs with h|h
  · exact h.le.trans (by decide)
  exact h.2.le

/-- Bundled faces of the board graph. -/
abbrev Faces (G : Board V) := {s // s ∈ graph G}

theorem supported (c : Cell (edges G) 1) : c.support ∈ graph G := by
  rcases one c with ⟨x,h,g⟩|⟨e,h,g,he⟩
  · exact mem_graph.mpr (.inl (by simp [Cell.support,h,g]))
  exact mem_graph.mpr (.inr (by simpa [Cell.support,h,g] using he))

theorem support_onto (s : Faces G) : ∃ c : Cell (edges G) 1, c.support = s.val := by
  obtain ⟨s,hs⟩ := s
  rcases mem_graph.mp hs with h|h
  · exact ⟨⟨∅,s,by simp,by simp,by simp,by simp [h]⟩,by simp [Cell.support]⟩
  exact ⟨⟨{s},∅,by simpa [edges] using h,by simp,by simp,by simp⟩,by simp [Cell.support]⟩

variable [Fintype V]

theorem support_le (c d : Cell (edges G) 1) :
    c ≤ d ↔ c.support ⊆ d.support := by
  change c.Face d ↔ _
  have hv : d.vacant ⊆ c.vacant ↔ c.support ⊆ d.support := compl_le_compl_iff_le
  refine ⟨fun h => hv.mp h.2.2.1,fun h => ?_⟩
  by_cases hh : c.support.card = d.support.card
  · have he := eq_of_subset_of_card_le h hh.ge
    suffices c = d by rw [this]; exact (show d ≤ d from le_rfl)
    rcases one c with ⟨x,hx,gx⟩|⟨x,hx,gx,hx'⟩ <;>
      rcases one d with ⟨y,hy,gy⟩|⟨y,hy,gy,hy'⟩ <;>
      simp [Cell.support,hx,gx,hy,gy] at he
    · subst y; exact Cell.ext (gx.trans gy.symm) (hx.trans hy.symm)
    · rw [← he,card_singleton] at hy'; omega
    · rw [he,card_singleton] at hx'; omega
    · subst y; exact Cell.ext (gx.trans gy.symm) (hx.trans hy.symm)
  obtain ⟨x,hx,gx⟩ : ∃ x, c.fixed = {x} ∧ c.moving = ∅ := by
    rcases one c with hc|⟨e,he,ge,_,he'⟩
    · exact hc
    have hb := bound_graph _ (supported d)
    have := card_le_card h
    simp [Cell.support,he,ge,he'] at hh this hb
    omega
  obtain ⟨y,hy,gy,_,hy'⟩ :
      ∃ y, d.fixed = ∅ ∧ d.moving = {y} ∧ G.allowed y ∧ y.card = 2 := by
    rcases one d with ⟨e,he,ge⟩|hd
    · simp [Cell.support,hx,gx,he,ge] at hh
    exact hd
  refine ⟨by simp [gx],by simp [hy],hv.mpr h,?_⟩
  simp [Cell.support,hx,gx,hy,gy] at h
  intro e he _
  rw [gy,mem_singleton] at he
  subst e
  refine ⟨⟨x,h,by simp [hx]⟩,?_⟩
  obtain ⟨z,hz,gz⟩ := exists_mem_ne (show 1 < y.card by omega) x
  exact ⟨z,hz,by simp [Cell.vacant,Cell.support,hx,gx,gz]⟩

/-- The single-particle cubical face poset is the face poset of the graph. -/
def particle (G : Board V) : Cell (edges G) 1 ≃o Faces G where
  toEquiv := Equiv.ofBijective (fun c => ⟨c.support,supported c⟩) (by
    constructor
    · intro c d h
      have he : c.support = d.support := congrArg Subtype.val h
      exact le_antisymm ((support_le c d).mpr he.le) ((support_le d c).mpr he.ge)
    · intro s
      obtain ⟨c,hc⟩ := support_onto s
      exact ⟨c,Subtype.ext hc⟩)
  map_rel_iff' := (support_le _ _).symm

/-- The reduction of UX to the graph in the proof of Theorem 1.2. -/
def vacancy (hG : NoTriple G) (hr : r + 1 = Fintype.card V) : Cell G r ≃o Faces G :=
  (holes hG hr (by decide)).trans (particle G)

end TopComb.SquareBraids
