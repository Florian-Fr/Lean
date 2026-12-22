module

public import TopComb.TopObstruction.Rim
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Maps on skeleta of standard simplices

Relabel vertices by pushing the weights forward. The labels need not be distinct.
-/

noncomputable section

open Convexity Finset

namespace TopComb.TopObstruction

/-- The points on `k` vertices with at most `m` nonzero coordinates. -/
abbrev Layer (m k : ℕ) := {p : ObSimplex k // p.weights.support.card ≤ m}

namespace Layer

variable {m k l : ℕ}

theorem support_map (p : ObSimplex k) (a : Fin k → Fin l) :
    (p.map a).weights.support = p.weights.support.image a := by
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i)]

theorem card_map (p : ObSimplex k) (a : Fin k → Fin l) :
    (p.map a).weights.support.card ≤ p.weights.support.card := by
  rw [support_map]
  exact card_image_le

theorem card_map_eq (p : ObSimplex k) (i : Fin (k + 1)) :
    (p.map i.succAbove).weights.support.card = p.weights.support.card := by
  rw [support_map, card_image_of_injective _ Fin.succAbove_right_injective]

/-- Relabel the vertices, possibly identifying some of them. -/
def push (m : ℕ) (a : Fin k → Fin l) : C(Layer m k, Layer m l) :=
  ⟨fun p => ⟨p.1.map a, (card_map _ _).trans p.2⟩,
    ((StdSimplex.continuous_map ℝ a).comp continuous_subtype_val).subtype_mk _⟩

/-- A facet inclusion. -/
def facet (i : Fin (k + 1)) : C(ObSimplex k, Rim k) :=
  ⟨fun p => ⟨p.map i.succAbove,
    (card_map _ _).trans ((card_le_univ _).trans (Fintype.card_fin k).le)⟩,
    (StdSimplex.continuous_map ℝ i.succAbove).subtype_mk _⟩

theorem exists_facet (i : Fin (k + 1)) (p : Rim k) (hi : i ∉ p.1.weights.support) :
    ∃ a, facet i a = p := by
  have h : p.val ∈ Set.range (StdSimplex.map i.succAbove) := by
    apply (StdSimplex.mem_range_map_iff _ _).mpr
    intro j hj
    have : j = i := by
      by_contra h
      exact hj (Fin.exists_succAbove_eq h)
    subst j
    simpa using hi
  obtain ⟨a, ha⟩ := h
  exact ⟨a, Subtype.ext ha⟩

end Layer

end TopComb.TopObstruction
