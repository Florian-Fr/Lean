module

public import TopComb.PosetSorting.CorrelationSubsets
public import TopComb.PosetSorting.CorrelationDeletion

/-!
# The ratio and permutation forms of the three-subset inequalities

For disjoint nonempty subsets of minimal elements, any choice of one
element of each can start an extension. Thus the ratios in Chan and Pak,
*Correlation inequalities for linear extensions*, Theorem 1.10, have
positive denominators.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] (r : X → X → Prop) [IsPartialOrder X r]

/-- Positivity of the probability of two specified disjoint sets in the first
two positions, provided each set consists of minimal elements. -/
theorem pairProb_pos (A B : Finset X) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hA : ∀ a ∈ A, IsMin r a) (hB : ∀ b ∈ B, IsMin r b) :
    0 < pairProb r A B := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hxy : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  have h : 0 < pairProb r {x} {y} := by
    rw [pairProb_singleton_eq_deleted r (hA x hx) (hB y hy) hxy]
    exact div_pos (Nat.cast_pos.mpr (deletedCount_pos _ _))
      (Nat.cast_pos.mpr (card_linearExtensions_pos r))
  refine h.trans_le ?_
  unfold pairProb extensionProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.2
  apply card_le_card
  intro s hs
  simp only [mem_filter, Hits, mem_singleton, exists_eq_left] at hs
  simp only [mem_filter]
  exact ⟨hs.1, ⟨x,hx,hs.2.1⟩, ⟨y,hy,hs.2.2⟩⟩

/-- Ratio in (1.18) and (1.19), with the third subset distinguished. -/
def pairRatio (A B C : Finset X) : ℝ :=
  pairProb r C (upperClosure r C) * pairProb r A B / (pairProb r A C * pairProb r B C)

/-- **Chan–Pak, Theorem 1.10**, equations (1.18) and (1.19). -/
theorem correlation_three_ratios (A B C : Finset X)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hA : ∀ a ∈ A, IsMin r a) (hB : ∀ b ∈ B, IsMin r b) (hC : ∀ c ∈ C, IsMin r c) :
    pairRatio r A B C ≤ 2 ∧
    ∃ A' B' C', [A', B', C'].Perm [A, B, C] ∧ pairRatio r A' B' C' ≤ 1 := by
  have hn : 2 ≤ Fintype.card X := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    have hxy : x ≠ y := fun h => disjoint_left.mp hab hx (h.symm ▸ hy)
    simpa [hxy] using (card_le_univ ({x,y} : Finset X))
  let : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hp := pairProb_pos r A B ha hb hab hA hB
  have hq := pairProb_pos r A C ha hc hac hA hC
  have hs := pairProb_pos r B C hb hc hbc hB hC
  obtain ⟨h₂,h₁⟩ := correlation_three_subsets r hn A B C hab hac hbc hB hC
  constructor
  · rw [pairRatio, div_le_iff₀ (mul_pos hq hs), ← mul_assoc]
    exact h₂
  rcases h₁ with h|h|h
  · refine ⟨A, B, C, .refl _, ?_⟩
    rwa [pairRatio, div_le_iff₀ (mul_pos hq hs), one_mul]
  · refine ⟨A, C, B, .cons A (.swap B C []), ?_⟩
    rwa [pairRatio, pairProb_comm r hn C B hbc.symm hC hB,
      div_le_iff₀ (mul_pos hp hs), one_mul]
  · refine ⟨B, C, A, .trans (.cons B (.swap A C [])) (.swap A B [C]), ?_⟩
    rwa [pairRatio, pairProb_comm r hn B A hab.symm hB hA, pairProb_comm r hn C A hac.symm hC hA,
      div_le_iff₀ (mul_pos hp hq), one_mul]

end TopComb.PosetSorting
