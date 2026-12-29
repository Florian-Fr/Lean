module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Deletion and link diagrams (arXiv:2011.10939, §3) -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset

/-- An induced cycle whose length is a multiple of three. Vertices on the cycle
are indexed from zero, with the last and first vertices adjacent. -/
def HasCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ 3 ∣ n ∧ ∃ x : ℕ → V,
    ∀ i j, i < j → j < n →
      x i ≠ x j ∧ (G.Adj (x i) (x j) ↔ i + 1 = j ∨ (i = 0 ∧ j + 1 = n))

/-- The four patterns of Lemma 3.1. The label `-1` denotes vanishing homology.
A nonnegative label records the cardinality of faces in the homological degree,
so the empty simplex has label zero. -/
def Legal (p l d : ℤ) : Prop :=
  (l = -1 ∧ p = d ∧ -1 ≤ p) ∨ (p = -1 ∧ l = d ∧ 0 ≤ l) ∨ (d = -1 ∧ p = l + 1 ∧ 0 ≤ l)

variable {V : Type*} [DecidableEq V]

/-- Diagram of a minimal obstruction. The entries at `(X,Y)` concern independent
sets containing `X` and avoiding `Y`. -/
structure Diagram (G : SimpleGraph V) where
  /-- Degree of a section, or the vanishing label. -/
  val : Finset V → Finset V → ℤ
  /-- Every one-vertex link and deletion carries homology. -/
  first : ∀ x, 0 ≤ val {x} ∅ ∧ 0 ≤ val ∅ {x}
  /-- Adding a vertex to the link and to the deletion gives a legal triple. -/
  tri : ∀ X Y, X.Nonempty ∨ Y.Nonempty → ∀ v, v ∉ X → v ∉ Y →
    Legal (val X Y) (val (insert v X) Y) (val X (insert v Y))
  /-- A prescribed edge is incompatible with independence. -/
  edge : ∀ {u v}, G.Adj u v → ∀ X Y, val (insert u (insert v X)) Y = -1
  /-- A vertex with all its neighbors removed makes a cone. -/
  cone : ∀ v Y, v ∉ Y → (∀ u, G.Adj v u → u ∈ Y) → val ∅ Y = -1
  /-- There is no isolated vertex. -/
  neighbor : ∀ v, ∃ u, G.Adj v u

namespace Diagram

variable {G : SimpleGraph V} (D : Diagram G)

/-- First link label. -/
def l (x : V) := D.val {x} ∅

/-- First deletion label. -/
def b (x : V) := D.val ∅ {x}

/-- Two-vertex link label, used to detect the auxiliary cliques. -/
def pair (x y : V) := D.val {x,y} ∅

theorem pair_comm (x y : V) : D.pair x y = D.pair y x := by
  rw [pair, pair, Finset.pair_comm]

theorem link_pair {x y : V} (h : x ≠ y) :
    Legal (D.l x) (D.pair x y) (D.val {x} {y}) := by
  rw [D.pair_comm]
  exact D.tri _ _ (.inl (singleton_nonempty x)) y (by simp [h.symm]) (by simp)

theorem del_pair {x y : V} (h : x ≠ y) :
    Legal (D.b y) (D.val {x} {y}) (D.val ∅ {x,y}) :=
  D.tri _ _ (.inr (singleton_nonempty y)) x (by simp) (by simp [h])

theorem edge_pair {x y : V} (h : G.Adj x y) : D.pair x y = -1 :=
  D.edge h ∅ ∅

theorem edge_label {x y : V} (h : G.Adj x y) : D.l x + 1 = D.b y := by
  have h₁ := D.link_pair h.ne
  have h₂ := D.del_pair h.ne
  have h₃ := D.edge_pair h
  have hx : 0 ≤ D.l x := (D.first _).1
  have hy : 0 ≤ D.b y := (D.first _).2
  unfold Legal at *
  omega

end Diagram
end TopComb.TernaryGraphs
