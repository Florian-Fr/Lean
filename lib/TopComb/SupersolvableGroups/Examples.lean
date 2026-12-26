module

public import TopComb.SupersolvableGroups.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Supersolvable groups: two examples

* `TopComb.isSupersolvable_perm_fin_three`: the symmetric group `S₃` is supersolvable.
* `TopComb.not_isSupersolvable_alternatingGroup_fin_four`: the alternating group `A₄` is not
  supersolvable. It is solvable, so the class of the finite supersolvable groups is smaller than
  that of the finite solvable groups.
-/

public section

open Equiv Subgroup

namespace TopComb

/-- The symmetric group `S₃` is supersolvable. -/
theorem isSupersolvable_perm_fin_three : IsSupersolvable (Perm (Fin 3)) := by
  have h₃ : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have h₂ : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 :=
    alternatingGroup.index_eq_two
  have : IsCyclic (alternatingGroup (Fin 3)) :=
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    isCyclic_of_prime_card h₃
  have : IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    isCyclic_of_prime_card h₂
  exact isSupersolvable_of_normal (alternatingGroup (Fin 3)) isSupersolvable_of_isCyclic

/-- The alternating group `A₄` is not supersolvable: it has no normal subgroup of prime order. -/
theorem not_isSupersolvable_alternatingGroup_fin_four :
    ¬ IsSupersolvable (alternatingGroup (Fin 4)) := fun h => by
  have : Nontrivial (alternatingGroup (Fin 4)) :=
    alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨C, -, hC, hp⟩ := h.exists_normal_card_prime (M := ⊤) top_ne_bot
  obtain ⟨g, hgC, hg⟩ := C.bot_or_exists_ne_one.resolve_left fun h => by
    rw [h, card_bot] at hp
    exact hp.ne_one rfl
  -- all elements of `C` are powers of `g`, and the order of `g` is at most three
  have hmem : ∀ x ∈ C, x ∈ zpowers g := fun x hx => by
    have := Fact.mk hp
    have := mem_zpowers_of_prime_card (p := Nat.card C) rfl (g := (⟨g, hgC⟩ : C)) (g' := ⟨x, hx⟩)
      fun e => hg (congrArg Subtype.val e)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    exact mem_zpowers_iff.2 ⟨k, congrArg Subtype.val hk⟩
  have hord : ∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
  have hpow : ∀ x ∈ C, x = 1 ∨ x = g ∨ x = g ^ 2 := fun x hx => by
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hmem x hx)
    rcases hord g with h | h
    · have hn := Nat.mod_lt n two_pos
      simp only [pow_eq_pow_mod n h]
      interval_cases n % 2 <;> simp
    · have hn := Nat.mod_lt n three_pos
      simp only [pow_eq_pow_mod n h]
      interval_cases n % 3 <;> simp
  have key : ∀ g : alternatingGroup (Fin 4), g ≠ 1 →
      ∃ h, h * g * h⁻¹ ≠ 1 ∧ h * g * h⁻¹ ≠ g ∧ h * g * h⁻¹ ≠ g ^ 2 := by decide
  obtain ⟨x, h₁, h₂, h₃⟩ := key g hg
  rcases hpow _ (hC.conj_mem g hgC x) with e | e | e
  exacts [h₁ e, h₂ e, h₃ e]

end TopComb
