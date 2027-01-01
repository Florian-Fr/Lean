module

public import TopComb.LayerBounds.Layers

/-!
# Greedy blocks for the first bound of Theorem 2.1

A first block continues as long as some new vertex from the first layer is
still present. Its overlap with the tail lies in the first layer of that tail.
The estimate for the tail discounts those vertices.
-/

@[expose] public section

open Finset

namespace TopComb.LayerBounds.Segment

variable {ι : Type*} [DecidableEq ι] {F : ℕ → Set (Finset ι)} {T W : Finset ι}
  {a b d c : ℕ}

theorem first_block (h : Segment F d T a b W) (hr : T.card < d) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ (∃ x ∉ T, Segment F d (insert x T) a c (used F W T a c)) ∧
      used F W T a a ∩ used F W T (c + 1) b ⊆ T := by
  classical
  let Y := used F W T a a
  let S := (Icc a b).filter fun i => ∃ x ∈ Y, x ∉ T ∧ Hit F (insert x T) i
  have hn : S.Nonempty := by
    obtain ⟨A, hA, hT⟩ := h.hit a le_rfl h.le
    obtain ⟨hW, hc⟩ := h.ground _ le_rfl h.le _ hA hT
    obtain ⟨x, hx, hxT⟩ := not_subset.mp (show ¬ A ⊆ T from
      fun hs => (Nat.not_le_of_lt hr) (hc ▸ card_le_card hs))
    exact ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, h.le⟩, x,
      used_spec.mpr ⟨hW hx, a, le_rfl, le_rfl, A, hA, hT, hx⟩, hxT, A, hA,
      insert_subset hx hT⟩⟩
  obtain ⟨hc, x, hx, hxT, hxc⟩ := mem_filter.mp (S.max'_mem hn)
  obtain ⟨hac, hcb⟩ := mem_Icc.mp hc
  obtain ⟨_, i, hi, hi', A, hA, hT, hxA⟩ := used_spec.mp hx
  have hxa : Hit F (insert x T) a := ⟨A, (le_antisymm hi' hi) ▸ hA, insert_subset hxA hT⟩
  refine ⟨_, hac, hcb, ⟨x, hxT, (h.sub le_rfl hac hcb).pin (ssubset_insert hxT)
    le_rfl hac le_rfl hxa hxc⟩, ?_⟩
  intro y hy
  obtain ⟨hyY, hyR⟩ := mem_inter.mp hy
  obtain ⟨_, j, hj, hj', B, hB, hTB, hyB⟩ := used_spec.mp hyR
  by_contra hyT
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hj'⟩, y, hyY, hyT, B, hB,
    insert_subset hyB hTB⟩
  exact (Nat.not_le_of_lt hj) (S.le_max' j hjS)

theorem overlap (h : Segment F d T a b W) (hac : a ≤ c) (hcb : c < b) :
    used F W T a c ∩ used F W T (c + 1) b ⊆
      used F (used F W T (c + 1) b) T (c + 1) (c + 1) := by
  intro x hx
  obtain ⟨hxL, hxR⟩ := mem_inter.mp hx
  obtain ⟨_, i, hi, hic, A, hA, hT, hxA⟩ := used_spec.mp hxL
  obtain ⟨_, j, hcj, hj, B, hB, hT', hxB⟩ := used_spec.mp hxR
  have hit : Hit F (insert x T) (c + 1) := by
    by_cases hxT : x ∈ T
    · rw [insert_eq_of_mem hxT]
      exact h.hit _ (by omega) hcb
    exact h.mid _ (ssubset_insert hxT) _ _ _ hi (by omega) hcj hj
      ⟨A, hA, insert_subset hxA hT⟩ ⟨B, hB, insert_subset hxB hT'⟩
  obtain ⟨D, hD, hs⟩ := hit
  exact used_spec.mpr ⟨hxR, _, le_rfl, le_rfl, D, hD, (subset_insert _ _).trans hs,
    hs (mem_insert_self _ _)⟩

theorem double_count (h : Segment F d T a b W) (hac : a ≤ c) (hcb : c < b)
    (hr : T.card < d) (hsep : used F W T a a ∩ used F W T (c + 1) b ⊆ T) :
    let U := used F W T a c
    let V := used F W T (c + 1) b
    (U.card - d) + (2 * V.card - (used F V T (c + 1) (c + 1)).card - d) + 1 ≤
      2 * W.card - (used F W T a a).card - d := by
  intro U V
  let Y := used F W T a a
  let Z := used F V T (c + 1) (c + 1)
  have hY : Y ⊆ U := by
    intro x hx
    obtain ⟨hxW, i, hai, hia, hi⟩ := used_spec.mp hx
    exact used_spec.mpr ⟨hxW, i, hai, hia.trans hac, hi⟩
  have h₁ : Y ∪ (U ∩ V) ⊆ U := union_subset hY inter_subset_left
  have h₂ : Y ∩ (U ∩ V) ⊆ T := fun x hx => hsep (mem_inter.mpr
    ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).2⟩)
  have h₃ : U ∪ V ⊆ W := union_subset used_subset used_subset
  have h₄ : U ∩ V ⊆ Z := h.overlap hac hcb
  have h₅ : Z ⊆ V := used_subset
  have h₆ : d ≤ U.card := (h.sub le_rfl hac hcb.le).sizes.2.2
  have h₇ : d ≤ V.card := (h.sub (by omega) hcb le_rfl).sizes.2.2
  have hy := card_union_add_card_inter Y (U ∩ V)
  have hu := card_union_add_card_inter U V
  have hk := card_le_card h₁
  have hl := card_le_card h₂
  have hm := card_le_card h₃
  have hn := card_le_card h₄
  have ho := card_le_card h₅
  change (U.card - d) + (2 * V.card - Z.card - d) + 1 ≤ 2 * W.card - Y.card - d
  omega

theorem larman_step {A : ℕ} (hA : 0 < A)
    (lower : ∀ {U i j V}, Segment F d U i j V → U.card = T.card + 1 →
      j - i ≤ A * (V.card - d))
    (hr : T.card < d) (h : Segment F d T a b W) :
    b - a ≤ A * (2 * W.card - (used F W T a a).card - d) := by
  generalize hn : b - a = n
  induction n using Nat.strong_induction_on generalizing W a with
  | ind n ih =>
    obtain ⟨c, hac, hcb, ⟨x, hx, hs⟩, hsep⟩ := h.first_block hr
    have hc := lower hs (card_insert_of_notMem hx)
    rcases hcb.eq_or_lt with hcb | hlt
    · rw [← hn, ← hcb]
      refine hc.trans (Nat.mul_le_mul_left A ?_)
      have hu := card_le_card (show used F W T a c ⊆ W from used_subset)
      have hy := card_le_card (show used F W T a a ⊆ W from used_subset)
      omega
    have ht := ih (b - (c + 1)) (by omega) (h.sub (i := c + 1) (by omega) hlt le_rfl) rfl
    have hd := Nat.mul_le_mul_left A (h.double_count hac hlt hr hsep)
    simp only [Nat.mul_add, Nat.mul_one] at hd
    omega

/-- Theorem 2.1, linear estimate with the exact coefficient and additive term. -/
theorem larman (h : Segment F d T a b W) (hr : T.card < d) :
    b - a + 1 ≤ 2 ^ (d - T.card - 1) * (W.card - d) + 1 := by
  generalize hn : d - T.card - 1 = n
  induction n generalizing T W a b with
  | zero =>
    simpa using h.rank_one (by omega)
  | succ n ih =>
    have lower : ∀ {U i j V}, Segment F d U i j V → U.card = T.card + 1 →
        j - i ≤ 2 ^ n * (V.card - d) := by
      intro U i j V hs hu
      exact Nat.le_of_succ_le_succ (ih hs (by omega) (by omega))
    have hY := (h.sub le_rfl le_rfl h.le).sizes.2.2
    have ht := h.larman_step (A := 2 ^ n) (Nat.pow_pos (by decide)) lower hr
    rw [pow_succ, Nat.mul_assoc]
    exact Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_left _ (by omega))) _

end TopComb.LayerBounds.Segment
