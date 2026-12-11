module

public import TopologicalFLM.Patterns
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.OneInclusion
open TopComb

variable {T : Type*} [DecidableEq T]
abbrev W (T : Type*) := Finset T → ℝ
def Sh (s : Finset T) (w : W T) (u : Finset T) :=
  ∀ v ⊆ u, ∃ z ⊆ s, 0 < w z ∧ u ∩ z = v

def edge (s : Finset T) (w : W T) (j : T) :=
  ∑ z ∈ (s.erase j).powerset, min (w z) (w (insert j z))

theorem sort_le (a b c d : ℝ) :
    min a b + min c d ≤ min (max a c) (max b d) + min (min a c) (min b d) := by
  grind

/-- Weighted one-inclusion inequality. Sort each pair of weights along a
coordinate. The upper layer loses a unit of VC dimension. -/
theorem weighted_edges (s : Finset T) (w : W T) (d : ℝ) (hw : ∀ z, 0 ≤ w z)
    (hd : ∀ u ⊆ s, Sh s w u → (u.card : ℝ) ≤ d) :
    ∑ j ∈ s, edge s w j ≤ d * ∑ z ∈ s.powerset, w z := by
  induction s using Finset.induction_on generalizing w d with
  | empty =>
    simp only [sum_empty,powerset_empty,sum_singleton]
    rcases (hw ∅).eq_or_lt with e|h
    · rw [← e,mul_zero]
    have key := hd ∅ Subset.rfl (by
      intro v hv; rw [subset_empty.mp hv]; exact ⟨∅,Subset.rfl,h,rfl⟩)
    exact mul_nonneg (by simpa using key) h.le
  | @insert i s hi ih =>
    let A : W T := fun z => max (w z) (w (insert i z))
    let B : W T := fun z => min (w z) (w (insert i z))
    have ha := ih A d (fun z => (hw z).trans (le_max_left _ _)) (by
      intro u hu h
      have iu : i ∉ u := fun e => hi (hu e)
      apply hd u (hu.trans (subset_insert _ _))
      intro v hv
      obtain ⟨z,hz,hp,he⟩ := h v hv
      rcases lt_max_iff.mp hp with l|l
      · exact ⟨z,hz.trans (subset_insert _ _),l,he⟩
      refine ⟨insert i z,insert_subset_insert i hz,l,?_⟩
      rw [← he]; ext; simp; grind)
    have hb := ih B (d-1) (fun z => le_min (hw z) (hw _)) (by
      intro u hu h
      have iu : i ∉ u := fun e => hi (hu e)
      have key := hd (insert i u) (insert_subset_insert i hu) (by
        intro v hv
        have e : v.erase i ⊆ u := by intro j hj; have := hv (mem_of_mem_erase hj); grind
        obtain ⟨z,hz,hp,he⟩ := h (v.erase i) e
        have iz : i ∉ z := fun e => hi (hz e)
        by_cases iv : i ∈ v
        · refine ⟨insert i z,insert_subset_insert i hz,(lt_min_iff.mp hp).2,?_⟩
          ext j; have := congrArg (fun t => j ∈ t) he; grind
        refine ⟨z,hz.trans (subset_insert _ _),(lt_min_iff.mp hp).1,?_⟩
        ext j; have := congrArg (fun t => j ∈ t) he; grind)
      rw [card_insert_of_notMem iu,Nat.cast_add,Nat.cast_one] at key
      linarith)
    have split (j : T) (hj : j ∈ s) : edge (insert i s) w j ≤ edge s A j + edge s B j := by
      have ne : i ≠ j := fun e => hi (e ▸ hj)
      have hn : i ∉ s.erase j := fun e => hi (mem_of_mem_erase e)
      unfold edge
      rw [erase_insert_of_ne ne,sum_powerset_insert hn,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum; intro z _
      rw [insert_comm j i]
      exact sort_le _ _ _ _
    have total : ∑ z ∈ (insert i s).powerset, w z =
        (∑ z ∈ s.powerset, A z) + ∑ z ∈ s.powerset, B z := by
      rw [sum_powerset_insert hi,← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl (fun z _ => (max_add_min _ _).symm)
    have e : edge (insert i s) w i = ∑ z ∈ s.powerset, B z := by simp [edge,hi,B]
    have key := sum_le_sum split
    rw [sum_add_distrib] at key
    rw [sum_insert hi,e,total]
    linarith
end TopologicalFLM.OneInclusion
