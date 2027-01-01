module

public import TopComb.SquareBraids.Graph
public import TopComb.SquareBraids.Arcs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# The rectangular puzzle board

A board with p+1 columns and q+1 rows has p(q+1) horizontal and
(p+1)q vertical edges. Each face of dimension two uses four distinct
sites.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open Finset

variable {p q : ℕ}

/-- Grid sites in lexicographic order. -/
abbrev Site (p q : ℕ) := Fin (p+1) ×ₗ Fin (q+1)

/-- Horizontal and vertical elementary steps. -/
abbrev Move (p q : ℕ) := (Fin p × Fin (q+1)) ⊕ (Fin (p+1) × Fin q)

/-- Ordered endpoints of a grid edge. -/
def ends : Move p q → Site p q × Site p q
  | .inl (x,y) => (toLex (x.castSucc,y),toLex (x.succ,y))
  | .inr (x,y) => (toLex (x,y.castSucc),toLex (x,y.succ))

theorem increasing (e : Move p q) : (ends e).1 < (ends e).2 := by
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> simp [ends,Prod.Lex.toLex_lt_toLex]

theorem inj_ends : Function.Injective (ends (p := p) (q := q)) := by
  rintro (⟨x,y⟩|⟨x,y⟩) (⟨a,b⟩|⟨a,b⟩) h <;> simp [ends] at h ⊢ <;> grind

/-- A unit square specified by its lower-left corner. -/
def box (x : Fin p) (y : Fin q) : Finset (Site p q) :=
  {toLex (x.castSucc,y.castSucc),toLex (x.succ,y.castSucc),
    toLex (x.castSucc,y.succ),toLex (x.succ,y.succ)}

theorem box_card (x : Fin p) (y : Fin q) : (box x y).card = 4 := by
  have hx : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
  have hy : y.castSucc ≠ y.succ := Fin.castSucc_lt_succ.ne
  simp [box,hx,hy]

/-- The cubical complex Puz on the rectangle. -/
def puzzle (p q : ℕ) : Board (Site p q) where
  allowed e := (∃ i : Move p q, e = {(ends i).1,(ends i).2}) ∨
    ∃ x : Fin p, ∃ y : Fin q, e = box x y
  two _ h := by
    rcases h with ⟨i,rfl⟩|⟨x,y,rfl⟩
    · exact (card_pair (increasing i).ne).ge
    rw [box_card]
    decide

theorem squareBoard : NoTriple (puzzle p q) := by
  rintro _ (⟨i,rfl⟩|⟨x,y,rfl⟩)
  · rw [card_pair (increasing i).ne]
    decide
  rw [box_card]
  decide

/-- The grid complex. -/
abbrev grid (p q : ℕ) := graph (puzzle p q)

theorem grid_edge (e : Move p q) : (grid p q).IsEdge (ends e).1 (ends e).2 :=
  (AbstractSimplicialComplex.isEdge_iff _).mpr ⟨{(ends e).1,(ends e).2},mem_graph.mpr (.inr
    ⟨Or.inl ⟨e,rfl⟩,card_pair (increasing e).ne⟩),by simp, by simp⟩

theorem grid_range (c : Arcs (grid p q)) : ∃ e, ends e = c.val := by
  obtain ⟨⟨a,b⟩,hab,h'⟩ := c
  change a < b at hab
  obtain ⟨s,hs,ha,hb⟩ := (AbstractSimplicialComplex.isEdge_iff _).mp h'
  change a ∈ s at ha
  change b ∈ s at hb
  have hsub : ({a,b} : Finset _) ⊆ s := insert_subset ha (singleton_subset_iff.mpr hb)
  have h := card_le_card hsub
  rw [card_pair hab.ne] at h
  rcases mem_graph.mp hs with he|⟨hc,he⟩
  · omega
  rcases hc with ⟨e,rfl⟩|⟨x,y,rfl⟩
  · simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (lt_irrefl _ hab).elim
    · exact ⟨e,rfl⟩
    · exact ((increasing e).not_gt hab).elim
    exact (lt_irrefl _ hab).elim
  rw [box_card] at he
  omega

theorem grid_count :
    Nat.card (Arcs (grid p q)) = p * (q+1) + (p+1) * q := by
  let f : Move p q → Arcs (grid p q) := fun e => ⟨ends e,increasing e,grid_edge e⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => inj_ends (congrArg (fun c => c.val) h),fun c => ?_⟩
    obtain ⟨e,he⟩ := grid_range c
    exact ⟨e,Subtype.ext he⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [Move,Nat.card_eq_fintype_card]

end TopComb.SquareBraids
