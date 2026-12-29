module

public import TopComb.RainbowRado.Basic

/-! # Counting color collisions on two-coordinate projections -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset

variable {ρ ι P : Type*} [Fintype ι] {A : Matrix ρ ι ℚ} {k N m : ℕ}

/-- Collision bound from (2.1) of arXiv:1404.1537 for a family with injective
two-coordinate projections. Count both orders of each colliding pair. -/
theorem collision_bound (s : Finset P) (v : P → ι → ℕ)
    (hv : ∀ p ∈ s, Positive A (v p) ∧ ∀ i, v p i ≤ N)
    (hi : ∀ i j, i ≠ j → Function.Injective (fun p => (v p i, v p j)))
    (c : ℕ → Fin k) (hc : ∀ a, #(part N c a) ≤ m) (h : ¬ Rainbow A N c) :
    2 * #s ≤ (Fintype.card ι * Fintype.card ι - Fintype.card ι) * (k * m ^ 2) := by
  classical
  let D := (univ : Finset ι).offDiag
  let E := fun p (t : ι × ι) => c (v p t.1) = c (v p t.2)
  have hl (p) (hp : p ∈ s) : 2 ≤ #{t ∈ D | E p t} := by
    have h' : ¬ Function.Injective (c ∘ v p) :=
      fun hh => h ⟨_, (hv p hp).1, (hv p hp).2, hh⟩
    unfold Function.Injective at h'
    push Not at h'
    obtain ⟨i, j, he, hij⟩ := h'
    have h₁ : (i, j) ∈ D := mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩
    have h₂ : (j, i) ∈ D := mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij.symm⟩
    by_contra! hn
    have hle : #{t ∈ D | E p t} ≤ 1 := by omega
    exact hij (congrArg Prod.fst (card_le_one.mp hle _ (mem_filter.mpr ⟨h₁, he⟩)
      _ (mem_filter.mpr ⟨h₂, he.symm⟩)))
  have hu (t) (ht : t ∈ D) : #{p ∈ s | E p t} ≤ k * m ^ 2 := by
    let B := fun a => part N c a ×ˢ part N c a
    have hb (a) : #(B a) ≤ m ^ 2 := by
      rw [show B a = _ from rfl, card_product, sq]
      exact Nat.mul_le_mul (hc a) (hc a)
    calc
      _ ≤ #(univ.biUnion B) := by
        refine card_le_card_of_injOn _ ?_ (hi _ _ (mem_offDiag.mp ht).2.2).injOn
        intro p hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        have hm (i) : v p i ∈ Icc 1 N :=
          mem_Icc.mpr ⟨(hv _ hp).1.1 i, (hv _ hp).2 i⟩
        exact mem_biUnion.mpr ⟨_, mem_univ _, mem_product.mpr
          ⟨mem_filter.mpr ⟨hm _, rfl⟩, mem_filter.mpr ⟨hm _, he.symm⟩⟩⟩
      _ ≤ ∑ a, #(B a) := card_biUnion_le
      _ ≤ ∑ _a : Fin k, m ^ 2 := sum_le_sum fun a _ => hb a
      _ = _ := by simp
  calc
    _ = ∑ _p ∈ s, 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ s, #{t ∈ D | E p t} := sum_le_sum hl
    _ = ∑ t ∈ D, #{p ∈ s | E p t} := by simp_rw [card_filter]; rw [sum_comm]
    _ ≤ ∑ _t ∈ D, k * m ^ 2 := sum_le_sum hu
    _ = _ := by simp [D, offDiag_card]

end TopComb.RainbowRado
