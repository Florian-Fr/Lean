module

public import TopComb.TernaryGraphs.Diagram
public import TopComb.TernaryGraphs.Homology

/-! # The four link and deletion patterns (arXiv:2011.10939, Lemma 3.1) -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} [LinearOrder V] [Fintype V] {S : Set (Finset V)}
  {K : Type*} [Field K] {p l d : ℤ} {v : V}

theorem tag_empty : Tag K (∅ : Set (Finset V)) (-1) :=
  tag_vanishing (fun _ _ _ h => h.elim) fun _ => acyc_of_card_ne (by simp)

theorem tag_link_star (hS : IsLowerSet S) (hl : Tag K (vertexLink S v) (-1))
    (hd : Tag K (vertexDeletion S v) d) : Tag K S d := by
  have he : weight S = weight (vertexDeletion S v) := by
    rw [weight_split S v, hl.star.mpr rfl, sub_zero]
  refine ⟨hd.lo, by rw [he]; exact hd.bound, by rw [he]; exact hd.star, ?_⟩
  intro i hi
  cases i with
  | zero =>
    by_cases hv : {v} ∈ S
    · exact acyc_zero _ hv
    have h : vertexDeletion S v = S := by
      ext s
      exact ⟨fun hs => hs.1, fun hs =>
        ⟨hs, fun h => hv (hS (singleton_subset_iff.mpr h) hs)⟩⟩
    rw [h] at hd
    exact hd.vanish _ hi
  | succ i =>
    exact acyc_of_link _ (fun _ hs _ ht => hS ht hs) v
      (hd.vanish _ hi) (hl.vanish i (by omega))

theorem tag_del_star (hS : IsLowerSet S) (hl : Tag K (vertexLink S v) l) (hn : l ≠ -1)
    (hd : Tag K (vertexDeletion S v) (-1)) : Tag K S (l + 1) := by
  have he : weight S = -weight (vertexLink S v) := by
    rw [weight_split S v, hd.star.mpr rfl, zero_sub]
  have hp := hl.lo
  have hv : {v} ∈ S := by
    by_contra hv
    have hem : vertexLink S v = ∅ := Set.eq_empty_of_forall_notMem fun s hs =>
      hv (hS (singleton_subset_iff.mpr (mem_insert_self v s)) hs.2)
    rw [hem] at hl
    have hem' : IsLowerSet (∅ : Set (Finset V)) := fun _ _ _ h => h.elim
    exact hn (hl.unique hem' tag_empty)
  refine ⟨by omega, by rw [he, abs_neg]; exact hl.bound, ?_, ?_⟩
  · rw [he, neg_eq_zero, hl.star]
    omega
  intro i hi
  cases i with
  | zero => exact acyc_zero _ hv
  | succ i =>
    exact acyc_of_link _ (fun _ hs _ ht => hS ht hs) v
      (hd.vanish _ (by omega)) (hl.vanish i (by omega))

/-- If the parent is an obstruction, both proper sections must carry homology. -/
theorem obstruction (hS : IsLowerSet S) (h : ¬ Good K S)
    (hl : Tag K (vertexLink S v) l) (hd : Tag K (vertexDeletion S v) d) :
    0 ≤ l ∧ 0 ≤ d := by
  have h₁ : l ≠ -1 := by rintro rfl; exact h ⟨_, tag_link_star hS hl hd⟩
  have h₂ : d ≠ -1 := by rintro rfl; exact h ⟨_, tag_del_star hS hl h₁ hd⟩
  have := hl.lo
  have := hd.lo
  omega

/-- The triangle rule. When both children carry homology, the difference of
their face sums has absolute value either zero or two. The parent bound forces
vanishing, and exactness forces the two labels to coincide. -/
theorem triangle_rule (hS : IsLowerSet S) (hp : Tag K S p)
    (hl : Tag K (vertexLink S v) l) (hd : Tag K (vertexDeletion S v) d) : Legal p l d := by
  by_cases hn : l = -1
  · subst l
    exact .inl ⟨rfl, hp.unique hS (tag_link_star hS hl hd), hp.lo⟩
  have hlo : 0 ≤ l := by have := hl.lo; omega
  by_cases hm : d = -1
  · subst d
    exact .inr (.inr ⟨rfl, hp.unique hS (tag_del_star hS hl hn hd), hlo⟩)
  have hz : p = -1 := by
    apply hp.star.mp
    have h₁ := abs_le.mp hp.bound
    have h₂ := abs_le.mp hl.bound
    have h₃ := abs_le.mp hd.bound
    have h₄ := weight_split S v
    have h₅ := mt hl.star.mp hn
    have h₆ := mt hd.star.mp hm
    omega
  refine .inr (.inl ⟨hz, ?_, hlo⟩)
  by_contra he
  have ha : ∀ j, Acyc K (vertexLink S v) j := by
    intro j
    by_cases hj : (j : ℤ) = l
    · exact acyc_vertexLink hS (hp.vanish _ (by omega)) (hd.vanish _ (by omega))
    exact hl.vanish _ hj
  have hs := isLowerSet_vertexLink (v := v) hS
  exact hn (hl.unique hs (tag_vanishing hs ha))

end TopComb.TernaryGraphs
