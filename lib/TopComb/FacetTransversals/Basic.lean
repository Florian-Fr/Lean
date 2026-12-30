module

public import TopComb.HypergraphMatching.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Transversal numbers of finite facet families

A pure simplicial complex of dimension `d - 1` is encoded by its `d`-uniform family
of facets, as in Section 2.4 of I. Novik and H. Zheng, *Transversal numbers of
simplicial polytopes, spheres, and pure complexes*, arXiv:2407.19693.
-/

@[expose] public section

open Finset TopComb.HypergraphMatching

namespace TopComb.FacetTransversals

variable {α : Type*} {V T : Finset α} {F : Finset (Finset α)} {d : ℕ}

/-- A transversal is a subset of the ground set that meets every facet. -/
def IsTransversal (V : Finset α) (F : Finset (Finset α)) (T : Finset α) : Prop :=
  T ⊆ V ∧ ∀ e ∈ F, ∃ x ∈ e, x ∈ T

/-- The minimum size of a transversal. For facets of positive size the minimum is attained. -/
noncomputable def transversalNumber (V : Finset α) (F : Finset (Finset α)) : ℕ :=
  sInf {t | ∃ T, IsTransversal V F T ∧ #T = t}

theorem IsTransversal.number_le (h : IsTransversal V F T) : transversalNumber V F ≤ #T :=
  Nat.sInf_le ⟨T, h, rfl⟩

/-- Every family of facets of positive size admits a minimum transversal. -/
theorem exists_min_transversal (hF : Uniform V d F) (hd : 0 < d) :
    ∃ T, IsTransversal V F T ∧ #T = transversalNumber V F := by
  have h : IsTransversal V F V := by
    refine ⟨Subset.rfl, fun e he => ?_⟩
    obtain ⟨x, hx⟩ := card_pos.1 ((hF e he).2.symm ▸ hd : 0 < #e)
    exact ⟨x, hx, (hF e he).1 hx⟩
  exact Nat.sInf_mem (s := {t | ∃ T, IsTransversal V F T ∧ #T = t}) ⟨_, V, h, rfl⟩

theorem IsTransversal.not_subset_sdiff [DecidableEq α] (h : IsTransversal V F T)
    {e : Finset α} (he : e ∈ F) : ¬ e ⊆ V \ T := by
  obtain ⟨x, hx, hxT⟩ := h.2 _ he
  exact fun hsub => (mem_sdiff.1 (hsub hx)).2 hxT

end TopComb.FacetTransversals
