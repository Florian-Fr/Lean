module

public import TopComb.SquareBraids.Dual

/-!
# Configurations with at most two holes

For a cubical board with at most two unoccupied vertices, every
ingredient is a vertex or an edge. This gives the restriction to
the graph in Remark 4.2 and the graph duality for two holes.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open Finset

variable {V : Type u} {G : Board V} {r t : ℕ}

/-- The board restricted to edges. -/
def edges (G : Board V) : Board V where
  allowed e := G.allowed e ∧ e.card = 2
  two _ h := h.2.ge

theorem graph_edges : GraphOnly (edges G) := fun _ h => h.2

/-- A board with no three-vertex ingredients. -/
def NoTriple (G : Board V) := ∀ e, G.allowed e → e.card ≠ 3

variable [Fintype V]

/-- The restriction of a crowded cell to the edge board. -/
def restrict (hG : NoTriple G) (h : Fintype.card V ≤ r + 2) (c : Cell G r) :
    Cell (edges G) r where
  moving := c.moving
  fixed := c.fixed
  valid e he := by
    have hc := c.valid e he
    have := hG e hc
    have := G.two e hc
    have := c.crowded h e he
    exact ⟨hc,by omega⟩
  apart := c.apart
  free := c.free
  count := c.count

/-- Inclusion from the edge board. -/
def extend (c : Cell (edges G) r) : Cell G r where
  moving := c.moving
  fixed := c.fixed
  valid _ he := (c.valid _ he).1
  apart := c.apart
  free := c.free
  count := c.count

/-- Remark 4.2 for a board whose non-edge ingredients have at least four vertices. -/
def crowdedIso (hG : NoTriple G) (h : Fintype.card V ≤ r + 2) :
    Cell G r ≃o Cell (edges G) r where
  toFun := restrict hG h
  invFun := extend
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Duality on a board with zero, one, or two vacancies. -/
def holes (hG : NoTriple G) (h : r + t = Fintype.card V) (ht : t ≤ 2) :
    Cell G r ≃o Cell (edges G) t :=
  (crowdedIso hG (by omega)).trans (duality graph_edges h)

omit [Fintype V] in
/-- A single particle can be supported either at a vertex or on an edge. -/
theorem one (c : Cell (edges G) 1) :
    (∃ x, c.fixed = {x} ∧ c.moving = ∅) ∨
      ∃ e, c.fixed = ∅ ∧ c.moving = {e} ∧ G.allowed e ∧ e.card = 2 := by
  have h := c.count
  by_cases he : c.moving = ∅
  · left
    rw [he,card_empty,Nat.add_zero] at h
    obtain ⟨x,hx⟩ := card_eq_one.mp h
    exact ⟨x,hx,he⟩
  right
  have h₀ : c.moving.card ≠ 0 := mt card_eq_zero.mp he
  obtain ⟨e,he⟩ := card_eq_one.mp (show c.moving.card = 1 by omega)
  exact ⟨e,card_eq_zero.mp (by omega),he,c.valid _ (by rw [he]; simp)⟩

end TopComb.SquareBraids
