module

public import TopComb.HiltonMilner.Pair

/-!
# The cross-intersection induction

Theorem 2 and its strict variant in the proof of Theorem 5 of arXiv:2411.02513.
Only shifts away from the distinguished point are needed at each induction step.
-/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

private theorem link_estimate {C D : Family} (h : Pair V (m+1) C D)
    (hj : j ∈ V) (hn : 2*m+4 ≤ V.card)
    (hs : ∀ i ∈ V, Stable i j D)
    (hq : q = 0 ∨ q = 1 ∧ 2 ≤ m ∧ 2 ≤ D.card)
    (ih : ∀ A B, Pair (V.erase j) m A B →
      A.card + B.card + ((V.erase j).card-(m+1)).choose m ≤ (V.erase j).card.choose m + 1) :
    (link j C).card + (link j D).card + ((V.erase j).card-(m+2)).choose m + q ≤
      (V.erase j).card.choose m := by
  have e := card_erase_of_mem hj
  have hdel := h.deletion (by omega) hs
  rcases (link j D).eq_empty_or_nonempty with he|he
  · have hd := card_link_add_del j D
    rw [he, card_empty] at hd ⊢
    rcases hq with rfl|⟨rfl,hm,hD⟩
    · simpa using bound_one (h.left.link j) hdel.right (h.cross.link_del j) hdel.nonempty
    cases m with
    | zero => omega
    | succ m =>
      have hh := bound_two (h.left.link j) hdel.right (h.cross.link_del j) (by omega)
      have hpos := Nat.choose_pos (show m ≤ (V.erase j).card - (m+1+2) - 1 by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
  have hl := h.links (by omega) hs he
  have hh := ih _ _ hl
  have hm := hl.pos
  cases m with
  | zero => omega
  | succ m =>
    rw [show (V.erase j).card - (m+1+1) = (V.erase j).card - (m+1+2) + 1 by omega,
      Nat.choose_succ_succ] at hh
    have hk : q+1 ≤ ((V.erase j).card - (m+1+2)).choose m := by
      rcases hq with rfl|⟨rfl,hu,_⟩
      · exact Nat.choose_pos (by omega)
      exact two_le_choose (by omega) (by omega)
    simp only [Nat.succ_eq_add_one] at hh
    omega

theorem Pair.bound (h : Pair V m A B) (hn : 2*m+1 ≤ V.card)
    (hq : q = 0 ∨ q = 1 ∧ 3 ≤ m ∧ 2*m+1 < V.card ∧ 2 ≤ B.card) :
    A.card + B.card + (V.card-(m+1)).choose m + q ≤ V.card.choose m + 1 := by
  induction V using Finset.strongInductionOn generalizing m A B q
  rename_i V ih
  rcases hn.eq_or_lt with hb|hb
  · have hh := h.base hb.symm
    rw [show V.card - (m+1) = m by omega, Nat.choose_self]
    omega
  have hm := h.pos
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < V.card by omega)
    obtain ⟨C,D,h',hc,hd,hs⟩ := h.away j
    have e := card_erase_of_mem hj
    have hdel := h'.deletion (by omega) hs
    have h1 := ih _ (erase_ssubset hj) hdel (by omega) (Or.inl rfl)
    have h2 := link_estimate h' hj (by omega) hs (q := q) (by omega)
      (fun E F hh => ih _ (erase_ssubset hj) hh (by omega) (q := 0) (.inl rfl))
    have he := card_link_add_del j C
    have he' := card_link_add_del j D
    rw [show V.card - (m+1+1) = (V.erase j).card - (m+2) + 1 by omega,
      Nat.choose_succ_succ, show V.card = (V.erase j).card + 1 by omega, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
    omega

/-- Theorem 2 of arXiv:2411.02513. The two consecutive layers have sizes `m` and `m+1`. -/
theorem cross_shadow (h : Pair V m A B) (hn : 2*m+1 ≤ V.card) :
    A.card + B.card ≤ V.card.choose m - (V.card-(m+1)).choose m + 1 := by
  have := h.bound hn (q := 0) (.inl rfl)
  omega

/-- Strict variant of Theorem 2 from the proof of Theorem 5 of arXiv:2411.02513. -/
theorem cross_shadow_strict (h : Pair V m A B) (hn : 2*m+1 < V.card)
    (hm : 3 ≤ m) (hb : 2 ≤ B.card) :
    A.card + B.card < V.card.choose m - (V.card-(m+1)).choose m + 1 := by
  have := h.bound hn.le (q := 1) (.inr ⟨rfl,hm,hn,hb⟩)
  omega

end TopComb.HiltonMilner
