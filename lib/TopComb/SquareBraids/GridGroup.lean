module

public import TopComb.SquareBraids.Grid
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import Mathlib.Tactic.Ring

/-!
# The one-vacancy fundamental group

The one-hole cubical face poset is the face poset of a graph. Its
simplicial realization has one free generator for each elementary
square, by counting the edges omitted from a breadth-first tree.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open Finset AbstractSimplicialComplex

variable {V : Type u} [LinearOrder V] {p q : ℕ}

/-- Graphs have no triangle relators in the edge presentation. -/
theorem no_relations (G : Board V) (v : V) : edgeRels (graph G) v = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨a,b,c,hab,hbc,ht,_,_⟩
  obtain ⟨s,hs,ha,hb,hc⟩ := (graph G).isTriangle_iff.mp ht
  have h₁ : ({a,b,c} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨a,b,c,hab.ne,(hab.trans hbc).ne,hbc.ne,rfl⟩
  have h₂ : ({a,b,c} : Finset V) ⊆ s :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have := card_le_card h₂
  have := bound_graph _ hs
  omega

/-- Explicit free presentation of the fundamental group of a board graph. -/
def graphGroup (G : Board V) (v : V) :
    FundamentalGroup (graph G).Realization ((graph G).vertex v) ≃*
      FreeGroup (EdgeGen (graph G) v) := by
  have he : Subgroup.normalClosure (edgeRels (graph G) v) = ⊥ :=
    by rw [no_relations,Subgroup.normalClosure_empty]
  exact ((graph G).edgePathGroupMulEquivFundamentalGroup v).symm.trans
    ((edgePresentationEquiv (graph G) v).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq he).trans QuotientGroup.quotientBot))

/-- The lower-left corner, viewed as the empty site. -/
def corner (p q : ℕ) : Site p q := toLex (0,0)

theorem connected (z : Site p q) : EdgeReachable (grid p q) (corner p q) z := by
  obtain ⟨⟨x,y⟩,rfl⟩ := toLex.surjective z
  have h (x : Fin (p+1)) : EdgeReachable (grid p q) (corner p q) (toLex (x,0)) := by
    induction x using Fin.induction with
    | zero => exact EdgeReachable.refl _
    | succ x ih => exact ih.of_isEdge (grid_edge (Sum.inl (x,0)))
  induction y using Fin.induction with
  | zero => exact h _
  | succ y ih => exact ih.of_isEdge (grid_edge (Sum.inr (x,y)))

theorem sites : Fintype.card (Site p q) = (p+1)*(q+1) := by
  rw [Fintype.card_congr ofLex]
  simp

theorem rank :
    Nat.card (EdgeGen (grid p q) (corner p q)) = p*q := by
  have h := arc_count (grid p q) (corner p q) connected
  rw [grid_count,sites] at h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at h
  omega

/-- The face poset of the one-vacancy discrete model of Theorem 1.2. -/
def oneHole (p q : ℕ) :
    Cell (puzzle p q) ((p+1)*(q+1)-1) ≃o Faces (puzzle p q) :=
  vacancy squareBoard (by
    rw [sites]
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))

/-- Theorem 1.2 for the simplicial realization of UX in one-hole coordinates. -/
def gridGroup (p q : ℕ) :
    FundamentalGroup (grid p q).Realization ((grid p q).vertex (corner p q)) ≃*
      FreeGroup (Fin (p*q)) :=
  (graphGroup _ _).trans (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card]; exact rank)))

end TopComb.SquareBraids
