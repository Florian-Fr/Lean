module

public import TopComb.PosetSorting.CrossProductRelabeling
import Mathlib.Data.Finset.Max

/-!
# Prescribing the positions of a chain

A chain can be placed at specified ranks precisely when each point leaves room for its
predecessors and successors and each pair leaves room for its interval. To construct
the extension, choose the next minimal element below every marked point whose remaining
predecessors need all the remaining slots up to its prescribed rank.

## References

* S. H. Chan, I. Pak, G. Panova, *On the cross-product conjecture for the number of linear
  extensions*, arXiv:2306.09240, Theorem 4.1.
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r s : X → X → Prop} {x y : X}

open Classical in
/-- The size of the closed order interval from `x` to `y`. -/
noncomputable def intervalSize (r : X → X → Prop) (x y : X) : ℕ :=
  #{a | r x a ∧ r a y}

theorem intervalSize_self (r : X → X → Prop) [IsPartialOrder X r] (x : X) :
    intervalSize r x x = 1 := by
  classical
  have h : (univ.filter fun a => r x a ∧ r a x) = {x} := by
    ext a
    rw [mem_filter_univ, mem_singleton]
    exact ⟨fun h => antisymm_of r h.2 h.1, by rintro rfl; exact ⟨refl_of r _, refl_of r _⟩⟩
  rw [intervalSize, h, card_singleton]

/-- Inclusion-exclusion for a principal upper set and a principal lower set. -/
theorem position_add_swap_le_interval (r : X → X → Prop) (x y : X) :
    position r y + position (swap r) x ≤ Fintype.card X + intervalSize r x y := by
  classical
  unfold position intervalSize
  rw [add_comm (card _), ← card_union_add_card_inter, ← filter_and]
  exact Nat.add_le_add_right (card_le_univ _) _

theorem position_add_swap_le (r : X → X → Prop) [IsPartialOrder X r] (x : X) :
    position r x + position (swap r) x ≤ Fintype.card X + 1 := by
  simpa only [intervalSize_self] using position_add_swap_le_interval r x x

theorem intervalSize_linear [IsLinearOrder X s] (h : s x y) :
    intervalSize s x y + position s x = position s y + 1 := by
  classical
  have hu : (univ.filter fun a => swap s a x) ∪ (univ.filter fun a => s a y) = univ := by
    apply eq_univ_of_forall
    intro b
    rw [mem_union, mem_filter_univ, mem_filter_univ]
    exact (total_of s x b).imp_right fun h' => trans_of s h' h
  have hsum := card_union_add_card_inter (univ.filter fun a => swap s a x)
    (univ.filter fun a => s a y)
  rw [hu, card_univ, ← filter_and] at hsum
  change Fintype.card X + intervalSize s x y = position (swap s) x + position s y at hsum
  have := position_add_swap s x
  omega

theorem intervalSize_mono (h : ∀ a b, r a b → s a b) (x y : X) :
    intervalSize r x y ≤ intervalSize s x y := by
  classical
  unfold intervalSize
  apply card_le_card
  intro a ha
  rw [mem_filter_univ] at ha ⊢
  exact ⟨h _ _ ha.1, h _ _ ha.2⟩

theorem position_mono_rel (h : ∀ a b, r a b → s a b) (x : X) :
    position r x ≤ position s x := by
  classical
  unfold position
  apply card_le_card
  intro a ha
  rw [mem_filter_univ] at ha ⊢
  exact h _ _ ha

namespace PrescribedRanks

variable [IsPartialOrder X r]

private theorem exists_minimal (r : X → X → Prop) [IsPartialOrder X r]
    (S : Finset X) (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, r b a → b = a := by
  obtain ⟨t, ht⟩ := linearExtensions_nonempty r
  obtain ⟨hlin, ht⟩ := mem_linearExtensions.1 ht
  obtain ⟨a, ha, hm⟩ := S.exists_min_image (position t) hne
  refine ⟨a, ha, fun b hb h => ?_⟩
  by_contra hne
  exact (Nat.not_succ_le_self _) ((position_add_one_le (ht _ _ h) hne).trans (hm b hb))

open Classical in
private noncomputable def predSet (r : X → X → Prop) (S : Finset X) (a : X) :=
  S.filter fun b => r b a

omit [Fintype X] [IsPartialOrder X r] in
private theorem mem_predSet {S : Finset X} : x ∈ predSet r S y ↔ x ∈ S ∧ r x y := by
  classical
  simp only [predSet, mem_filter]

/-- Bounds still needed when `k` elements have been placed and `S` remains. -/
private def feasible (r : X → X → Prop) (M : Finset X) (f : X → ℕ) (S : Finset X)
    (k : ℕ) : Prop :=
  ∀ a ∈ S, a ∈ M → k + #(predSet r S a) ≤ f a ∧
    f a + #(predSet (swap r) S a) ≤ k + #S + 1

private theorem min_mark (S M : Finset X) (hn : ∃ a ∈ S, a ∈ M)
    (hc : ∀ a ∈ M, ∀ b ∈ M, r a b ∨ r b a) :
    ∃ a ∈ S, a ∈ M ∧ ∀ b ∈ S, b ∈ M → r a b := by
  classical
  obtain ⟨a, ha, hm⟩ := hn
  obtain ⟨m, hm', hmin⟩ := exists_minimal r (S ∩ M) ⟨a, mem_inter.2 ⟨ha, hm⟩⟩
  obtain ⟨hs, hM⟩ := mem_inter.1 hm'
  refine ⟨m, hs, hM, fun b hb hb' => ?_⟩
  rcases hc m hM b hb' with h | h
  · exact h
  · rw [hmin b (mem_inter.2 ⟨hb, hb'⟩) h]
    exact refl_of r _

variable {S M : Finset X} {k : ℕ} {f : X → ℕ}

/-- When the earliest mark `m` must wait, some point outside its upper set lies below
all marks with tight lower bounds. -/
private theorem exists_before {m : X} (hm : m ∈ S) (hm' : m ∈ M)
    (hfirst : ∀ b ∈ S, b ∈ M → r m b) (hwait : k + 1 < f m)
    (hc : ∀ a ∈ M, ∀ b ∈ M, r a b ∨ r b a)
    (hi : ∀ a ∈ M, ∀ b ∈ M, r a b → intervalSize r a b + f a ≤ f b + 1)
    (hf : feasible r M f S k) :
    ∃ d ∈ S, ¬ r m d ∧ ∀ b ∈ S, b ∈ M → k + #(predSet r S b) = f b → r d b := by
  classical
  let T := M.filter fun b => k + #(predSet r S b) = f b
  by_cases ht : ∃ b ∈ S, b ∈ T
  · obtain ⟨b, hb, hb', hmin⟩ := min_mark S T ht
      (fun a ha c h' => hc a (mem_filter.1 ha).1 c (mem_filter.1 h').1)
    obtain ⟨hM, htight⟩ := mem_filter.1 hb'
    have h := hi m hm' b hM (hfirst b hb hM)
    have hex : ∃ d ∈ predSet r S b, ¬ r m d := by
      by_contra! hno
      have hle : #(predSet r S b) ≤ intervalSize r m b := by
        unfold intervalSize
        apply card_le_card
        intro d hd
        rw [mem_filter_univ]
        exact ⟨hno d hd, (mem_predSet.1 hd).2⟩
      omega
    obtain ⟨d, hd, hn⟩ := hex
    obtain ⟨hd, hdb⟩ := mem_predSet.1 hd
    exact ⟨d, hd, hn, fun c hc hM h => trans_of r hdb (hmin c hc (mem_filter.2 ⟨hM, h⟩))⟩
  · have hex : ∃ d ∈ S, ¬ r m d := by
      by_contra! hno
      have hle : #S ≤ #(predSet (swap r) S m) :=
        card_le_card fun d hd => mem_predSet.2 ⟨hd, hno d hd⟩
      have := (hf m hm hm').2
      omega
    obtain ⟨d, hd, hn⟩ := hex
    exact ⟨d, hd, hn, fun b hb hM h => (ht ⟨b, hb, mem_filter.2 ⟨hM, h⟩⟩).elim⟩

private theorem next_point (hs : S.Nonempty)
    (hc : ∀ a ∈ M, ∀ b ∈ M, r a b ∨ r b a)
    (hi : ∀ a ∈ M, ∀ b ∈ M, r a b → intervalSize r a b + f a ≤ f b + 1)
    (hf : feasible r M f S k) :
    ∃ a ∈ S, (∀ b ∈ S, r b a → b = a) ∧ (a ∈ M → f a = k + 1) ∧
      ∀ b ∈ S, b ∈ M → k + #(predSet r S b) = f b → r a b := by
  classical
  by_cases hn : ∃ a ∈ S, a ∈ M
  · obtain ⟨m, hm, hm', hfirst⟩ := min_mark S M hn hc
    by_cases hwait : k + 1 < f m
    · obtain ⟨d, hd, hn, hd'⟩ := exists_before hm hm' hfirst hwait hc hi hf
      obtain ⟨a, ha, hmin⟩ := exists_minimal r (predSet r S d)
        ⟨d, mem_predSet.2 ⟨hd, refl_of r _⟩⟩
      obtain ⟨ha, had⟩ := mem_predSet.1 ha
      exact ⟨a, ha, fun b hb h => hmin b (mem_predSet.2 ⟨hb, trans_of r h had⟩) h,
        fun h => (hn (trans_of r (hfirst a ha h) had)).elim,
        fun b hb hM he => trans_of r had (hd' b hb hM he)⟩
    · have hlo := (hf m hm hm').1
      have hmS : m ∈ predSet r S m := mem_predSet.2 ⟨hm, refl_of r _⟩
      have hpos := card_pos.2 ⟨m, hmS⟩
      have hone : #(predSet r S m) = 1 := by omega
      refine ⟨m, hm, ?_, fun _ => by omega, fun b hb hM _ => hfirst b hb hM⟩
      intro b hb h
      obtain ⟨c, he⟩ := card_eq_one.1 hone
      have hbS : b ∈ predSet r S m := mem_predSet.2 ⟨hb, h⟩
      rw [he, mem_singleton] at hmS hbS
      exact hbS.trans hmS.symm
  · obtain ⟨a, ha, hmin⟩ := exists_minimal r S hs
    exact ⟨a, ha, hmin, fun h => (hn ⟨a, ha, h⟩).elim, fun b hb h => (hn ⟨b, hb, h⟩).elim⟩

private def prepend (a : X) (s : X → X → Prop) (b c : X) : Prop :=
  b = a ∨ c ≠ a ∧ s b c

omit [Fintype X] in
private theorem prepend_linear (a : X) [IsLinearOrder X s] :
    IsLinearOrder X (prepend a s) where
  refl b := by
    by_cases h : b = a
    · exact .inl h
    · exact .inr ⟨h, refl_of s _⟩
  trans b c d := by
    rintro (h | ⟨hn, h⟩) (h' | ⟨hn', h'⟩)
    · exact .inl h
    · exact .inl h
    · exact (hn h').elim
    · exact .inr ⟨hn', trans_of s h h'⟩
  antisymm b c := by
    rintro (h | ⟨hn, h⟩) (h' | ⟨hn', h'⟩)
    · exact h.trans h'.symm
    · exact (hn' h).elim
    · exact (hn h').elim
    · exact antisymm_of s h h'
  total b c := by
    by_cases hb : b = a
    · exact .inl (.inl hb)
    by_cases hc : c = a
    · exact .inr (.inl hc)
    exact (total_of s b c).imp (fun h => .inr ⟨hc, h⟩) (fun h => .inr ⟨hb, h⟩)

omit [Fintype X] [IsPartialOrder X r] in
private theorem feasible_erase [DecidableEq X] {a : X} (ha : a ∈ S)
    (ht : ∀ b ∈ S, b ∈ M → k + #(predSet r S b) = f b → r a b)
    (hf : feasible r M f S k) : feasible r M f (S.erase a) (k + 1) := by
  classical
  intro b hb hM
  have hbs := (mem_erase.1 hb).2
  have hcard := card_erase_add_one ha
  obtain ⟨hl, hu⟩ := hf b hbs hM
  have he (q : X → X → Prop) : predSet q (S.erase a) b = (predSet q S b).erase a := by
    exact filter_erase _ _ _
  rw [he, he]
  constructor
  · by_cases h : k + #(predSet r S b) = f b
    · have h' : a ∈ predSet r S b := mem_predSet.2 ⟨ha, ht b hbs hM h⟩
      have := card_erase_add_one h'
      omega
    · have := card_erase_le (s := predSet r S b) (a := a)
      omega
  · have := card_erase_le (s := predSet (swap r) S b) (a := a)
    omega

omit [Fintype X] in
private theorem predSet_prepend [DecidableEq X] {a : X} (ha : a ∈ S) (b : X) (hb : b ≠ a) :
    #(predSet (prepend a s) S b) = #(predSet s (S.erase a) b) + 1 := by
  have h : (predSet (prepend a s) S b).erase a = predSet s (S.erase a) b := by
    ext c
    simp only [mem_erase, mem_predSet, prepend]
    tauto
  rw [← h, card_erase_add_one (mem_predSet.2 ⟨ha, .inl rfl⟩)]

private theorem exists_order (hc : ∀ a ∈ M, ∀ b ∈ M, r a b ∨ r b a)
    (hi : ∀ a ∈ M, ∀ b ∈ M, r a b → intervalSize r a b + f a ≤ f b + 1)
    (S : Finset X) (k : ℕ) (hf : feasible r M f S k) :
    ∃ s : X → X → Prop, IsLinearOrder X s ∧ (∀ a ∈ S, ∀ b ∈ S, r a b → s a b) ∧
      ∀ a ∈ S, a ∈ M → k + #(predSet s S a) = f a := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha, hmin, ha', ht⟩ := next_point hs hc hi hf
    obtain ⟨s, hlin, hsub, hf'⟩ :=
      exists_order hc hi (S.erase a) (k + 1) (feasible_erase ha ht hf)
    refine ⟨prepend a s, prepend_linear _, ?_, ?_⟩
    · intro b hb c hd h
      by_cases he : b = a
      · exact .inl he
      have hn : c ≠ a := by rintro rfl; exact he (hmin _ hb h)
      exact .inr ⟨hn, hsub b (mem_erase.2 ⟨he, hb⟩) c (mem_erase.2 ⟨hn, hd⟩) h⟩
    · intro b hb hM
      by_cases he : b = a
      · subst b
        have h : predSet (prepend a s) S a = {a} := by
          ext b
          simp [mem_predSet, prepend]
          rintro rfl
          exact ha
        rw [h, card_singleton, ha' hM]
      · rw [predSet_prepend ha b he, ← hf' b (mem_erase.2 ⟨he, hb⟩) hM]
        omega
  · obtain ⟨s, hs'⟩ := linearExtensions_nonempty r
    obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs'
    exact ⟨s, hlin, fun _ _ _ _ => hsub _ _, fun a ha => (hs ⟨a, ha⟩).elim⟩
termination_by #S
decreasing_by
  classical
  exact card_erase_lt_of_mem ha

end PrescribedRanks

open PrescribedRanks in
/-- Theorem 4.1. For a chain of marked points `M`, the size conditions on the principal
ideals, principal filters and intervals characterize the feasible prescribed positions. -/
theorem exists_linearExtension_positions_iff (r : X → X → Prop) [IsPartialOrder X r]
    (M : Finset X) (hc : ∀ a ∈ M, ∀ b ∈ M, r a b ∨ r b a) (f : X → ℕ) :
    (∃ s ∈ linearExtensions r, ∀ a ∈ M, position s a = f a) ↔
      (∀ a ∈ M, position r a ≤ f a ∧ f a + position (swap r) a ≤ Fintype.card X + 1) ∧
      (∀ a ∈ M, ∀ b ∈ M, r a b → intervalSize r a b + f a ≤ f b + 1) := by
  classical
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
    constructor
    · intro a ha
      rw [← h a ha, ← position_add_swap s a]
      exact ⟨position_mono_rel hsub a, Nat.add_le_add_left
        (position_mono_rel (r := swap r) (s := swap s) (fun _ _ h => hsub _ _ h) a) _⟩
    · intro a ha b hb hab
      rw [← h a ha, ← h b hb, ← intervalSize_linear (hsub _ _ hab)]
      exact Nat.add_le_add_right (intervalSize_mono hsub _ _) _
  · rintro ⟨h, hi⟩
    have hf : feasible r M f univ 0 := by
      intro a _ ha
      rw [zero_add, zero_add, card_univ]
      exact h a ha
    obtain ⟨s, hlin, hsub, he⟩ := exists_order hc hi univ 0 hf
    refine ⟨s, mem_linearExtensions.2 ⟨hlin, fun a b => hsub a (mem_univ a) b (mem_univ b)⟩,
      fun a ha => ?_⟩
    exact (zero_add _).symm.trans (he a (mem_univ _) ha)

end TopComb.PosetSorting
