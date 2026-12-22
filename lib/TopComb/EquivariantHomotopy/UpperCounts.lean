module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reconstruction of finite families from counts above each element

For the inversion step in tom Dieck II(5.16), p. 137. The poset of closed subgroups
need not be locally finite. Only the union of the two finite images matters.
-/

@[expose] public section

namespace TopComb

open Finset
open scoped Classical

variable {α ι κ : Type*} [PartialOrder α] [Fintype ι] [Fintype κ]

private theorem card_above_eq_sum (f : ι → α) (s : Finset α) (hs : ∀ i, f i ∈ s) (a : α) :
    #{i | a ≤ f i} = ∑ b ∈ s.filter (a ≤ ·), #{i | f i = b} := by
  simpa only [mem_filter, hs, true_and] using
    (sum_card_fiberwise_eq_card_filter univ (s.filter (a ≤ ·)) f).symm

/-- If two finite families have the same counts above each element of their
combined image, the multiplicities of each element in them agree. -/
theorem card_fiber_eq_of_card_above_eq (f : ι → α) (g : κ → α)
    (h : ∀ a ∈ Set.range f ∪ Set.range g, #{i | a ≤ f i} = #{j | a ≤ g j}) (a : α) :
    #{i | f i = a} = #{j | g j = a} := by
  let s := univ.image f ∪ univ.image g
  have hs (b : α) : b ∈ s ↔ b ∈ Set.range f ∪ Set.range g := by simp [s, Set.mem_range]
  have hf (i : ι) := (hs (f i)).mpr (Or.inl (Set.mem_range_self i))
  have hg (j : κ) := (hs (g j)).mpr (Or.inr (Set.mem_range_self j))
  let F (b : α) := #{i | f i = b}
  let L (b : α) := #{j | g j = b}
  by_contra hne
  have ha : a ∈ s := by
    by_contra hn
    exact hne (by
      have hf' (i) : f i ≠ a := fun e => hn (e ▸ hf i)
      have hg' (j) : g j ≠ a := fun e => hn (e ▸ hg j)
      simp [hf', hg'])
  obtain ⟨b, hb, hmax⟩ := (s.filter fun b => F b ≠ L b).exists_maximal
    ⟨a, mem_filter.mpr ⟨ha, hne⟩⟩
  obtain ⟨hbs, hne'⟩ := mem_filter.mp hb
  have he := h b ((hs b).mp hbs)
  rw [card_above_eq_sum f s hf, card_above_eq_sum g s hg] at he
  let u := s.filter (b ≤ ·)
  have hb' : b ∈ u := mem_filter.mpr ⟨hbs, le_rfl⟩
  have htail : ∑ c ∈ u.erase b, F c = ∑ c ∈ u.erase b, L c := by
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hne, hc⟩ := mem_erase.mp hc
    obtain ⟨hcs, hbc⟩ := mem_filter.mp hc
    by_contra hne'
    exact hne (le_antisymm (hmax (mem_filter.mpr ⟨hcs, hne'⟩) hbc) hbc)
  change ∑ c ∈ u, F c = ∑ c ∈ u, L c at he
  rw [← add_sum_erase _ _ hb', ← add_sum_erase _ L hb', htail] at he
  exact hne' (Nat.add_right_cancel he)

/-- Matching counts on principal upper sets give a value-preserving bijection. -/
theorem exists_equiv_of_card_above_eq (f : ι → α) (g : κ → α)
    (h : ∀ a ∈ Set.range f ∪ Set.range g, #{i | a ≤ f i} = #{j | a ≤ g j}) :
    ∃ e : ι ≃ κ, ∀ i, f i = g (e i) := by
  let e (a : α) : {i // f i = a} ≃ {j // g j = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact card_fiber_eq_of_card_above_eq f g h a)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end TopComb
