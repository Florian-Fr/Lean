module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Hom.Basic

/-!
# Unordered cubical configurations

An ingredient is either a vertex or a positive-dimensional closed cell
specified by its vertex set. Pairwise disjointness is checked on those
sets. This gives the cells of the discretized spaces of §3.2 of
Alvarado-Garduño, González and Kahle, arXiv:2504.12201v2.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open Finset

variable {V : Type u}

/-- Positive-dimensional ingredients in a cubical board. -/
structure Board (V : Type u) where
  /-- Allowed vertex sets of ingredients other than vertices. -/
  allowed : Finset V → Prop
  /-- A positive-dimensional ingredient has at least two vertices. -/
  two : ∀ s, allowed s → 2 ≤ s.card

/-- A cell of the space of unordered configurations of `r` particles. -/
@[ext] structure Cell (G : Board V) (r : ℕ) where
  /-- Positive-dimensional ingredients. -/
  moving : Finset (Finset V)
  /-- Vertex ingredients. -/
  fixed : Finset V
  valid : ∀ e ∈ moving, G.allowed e
  apart : (moving : Set (Finset V)).PairwiseDisjoint id
  free : Disjoint fixed (moving.biUnion id)
  count : fixed.card + moving.card = r

namespace Cell

variable {G : Board V} {r : ℕ} (c : Cell G r)

/-- All board vertices used by a cell. -/
def support := c.fixed ∪ c.moving.biUnion id

theorem card_support : c.support.card =
    c.fixed.card + ∑ e ∈ c.moving, e.card := by
  rw [support,card_union_of_disjoint c.free,card_biUnion c.apart]
  rfl

theorem card_bound : r + c.moving.card ≤ c.support.card := by
  have h := sum_le_sum (s := c.moving) (fun e he => G.two e (c.valid e he))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [card_support]
  have := c.count
  omega

variable [Fintype V]

theorem room : r + c.moving.card ≤ Fintype.card V :=
  c.card_bound.trans (card_le_univ _)

/-- The unused vertices. -/
def vacant := c.supportᶜ

theorem crowded (h : Fintype.card V ≤ r + 2) (e : Finset V) (he : e ∈ c.moving) :
    e.card ≤ 3 := by
  have hc := c.count
  have hx := card_le_univ c.support
  rw [card_support,← add_sum_erase _ _ he] at hx
  have hl := sum_le_sum (s := c.moving.erase e) fun a ha =>
    G.two a (c.valid a (mem_of_mem_erase ha))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem he] at hl
  omega

end Cell

end TopComb.SquareBraids
