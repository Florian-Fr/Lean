module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.RelClasses

/-!
# The lexicographic order on finite sets

* `TopComb.AlgebraicShifting.LexBefore S T`: the finite set `S` precedes `T` in the lexicographic
  order: the smallest element that belongs to exactly one of the two sets belongs to `S`. For sets
  with the same number of elements this is the order of the increasing sequences of their elements.
* `TopComb.AlgebraicShifting.LexBefore.isStrictTotalOrder`: this is a strict linear order.
* `TopComb.AlgebraicShifting.LexBefore.insert`: the order is preserved if an element outside both
  sets is added to them.
* `TopComb.AlgebraicShifting.LexBefore.image_swap`: the behaviour under the transposition of two
  adjacent elements.
-/

@[expose] public section

namespace TopComb.AlgebraicShifting

variable {V : Type*} [LinearOrder V] {S T U : Finset V}

/-- The finite set `S` precedes `T` in the lexicographic order: the smallest element that belongs to
exactly one of the two sets belongs to `S`. -/
def LexBefore (S T : Finset V) : Prop := ∃ a ∈ S, a ∉ T ∧ ∀ b < a, (b ∈ S ↔ b ∈ T)

theorem not_lexBefore_self : ¬ LexBefore S S := fun ⟨_, h, h', _⟩ => h' h

theorem LexBefore.trans (h : LexBefore S T) (h' : LexBefore T U) : LexBefore S U := by
  obtain ⟨a, haS, haT, ha⟩ := h
  obtain ⟨b, hbT, hbU, hb⟩ := h'
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, haS, fun h => haT ((hb a hab).mpr h), fun c hc =>
      (ha c hc).trans (hb c (hc.trans hab))⟩
  · exact absurd hbT haT
  · exact ⟨b, (ha b hab).mpr hbT, hbU, fun c hc => (ha c (hc.trans hab)).trans (hb c hc)⟩

theorem lexBefore_or_eq_or (S T : Finset V) : LexBefore S T ∨ S = T ∨ LexBefore T S := by
  by_cases h : S = T
  · exact .inr (.inl h)
  have hne : (symmDiff S T).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h' =>
    h (symmDiff_eq_bot.mp h')
  let a := (symmDiff S T).min' hne
  have ha : a ∈ symmDiff S T := Finset.min'_mem _ hne
  have hb : ∀ b < a, (b ∈ S ↔ b ∈ T) := by
    intro b hb
    have h1 : b ∉ symmDiff S T := fun h' => absurd (Finset.min'_le _ b h') (not_le.mpr hb)
    rw [Finset.mem_symmDiff] at h1
    tauto
  rcases Finset.mem_symmDiff.mp ha with h1 | h1
  · exact .inl ⟨a, h1.1, h1.2, hb⟩
  · exact .inr (.inr ⟨a, h1.1, h1.2, fun b hb' => (hb b hb').symm⟩)

/-- The lexicographic order is a strict linear order. -/
theorem LexBefore.isStrictTotalOrder : IsStrictTotalOrder (Finset V) LexBefore where
  irrefl _ := not_lexBefore_self
  trans _ _ _ := LexBefore.trans
  trichotomous S T h h' := by
    rcases lexBefore_or_eq_or S T with h1 | h1 | h1
    · exact absurd h1 h
    · exact h1
    · exact absurd h1 h'

theorem LexBefore.insert (h : LexBefore S T) {u : V} (hS : u ∉ S) :
    LexBefore (insert u S) (insert u T) := by
  obtain ⟨a, haS, haT, ha⟩ := h
  refine ⟨a, Finset.mem_insert_of_mem haS, fun h => ?_, fun b hb => ?_⟩
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact hS haS
    · exact haT h
  · rw [Finset.mem_insert, Finset.mem_insert, ha b hb]

/-- Let `i < j` be adjacent elements, and let `T` contain `i` but not `j`. If `S` precedes `T`, then
the image of `S` under the transposition of `i` and `j` precedes the image of `T`. -/
theorem LexBefore.image_swap {i j : V} (hij : i < j) (hadj : ∀ a, i < a → a < j → False)
    (h : LexBefore S T) (hi : i ∈ T) (hj : j ∉ T) :
    LexBefore (S.image (Equiv.swap i j)) (T.image (Equiv.swap i j)) := by
  have hmem : ∀ (R : Finset V) a, a ∈ R.image (Equiv.swap i j) ↔ Equiv.swap i j a ∈ R := by
    intro R a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rwa [Equiv.swap_apply_self]
    · exact fun h => ⟨_, h, Equiv.swap_apply_self i j a⟩
  have hfix : ∀ a, a ≠ i → a ≠ j → Equiv.swap i j a = a := fun a => Equiv.swap_apply_of_ne_of_ne
  obtain ⟨a, haS, haT, ha⟩ := h
  rcases lt_trichotomy a i with hai | rfl | hai
  · refine ⟨a, (hmem S a).mpr ?_, fun h => haT ?_, fun b hb => ?_⟩
    · rwa [hfix a hai.ne (hai.trans hij).ne]
    · rwa [hmem, hfix a hai.ne (hai.trans hij).ne] at h
    · rw [hmem, hmem, hfix b (hb.trans hai).ne ((hb.trans hai).trans hij).ne]
      exact ha b hb
  · exact absurd hi haT
  · have hiS : i ∈ S := (ha i hai).mpr hi
    rcases lt_trichotomy a j with haj | rfl | haj
    · exact (hadj a hai haj).elim
    · refine ⟨i, (hmem S i).mpr (by rwa [Equiv.swap_apply_left]), fun h => haT ?_, fun b hb => ?_⟩
      · rwa [hmem, Equiv.swap_apply_left] at h
      · rw [hmem, hmem, hfix b hb.ne (hb.trans hij).ne]
        exact ha b (hb.trans hij)
    · refine ⟨a, (hmem S a).mpr ?_, fun h => haT ?_, fun b hb => ?_⟩
      · rwa [hfix a hai.ne' haj.ne']
      · rwa [hmem, hfix a hai.ne' haj.ne'] at h
      · rw [hmem, hmem]
        refine ha _ ?_
        by_cases hbi : b = i
        · rwa [hbi, Equiv.swap_apply_left]
        · by_cases hbj : b = j
          · rwa [hbj, Equiv.swap_apply_right]
          · rwa [hfix b hbi hbj]

/-- The sets that contain the smallest element precede the other sets. -/
theorem lexBefore_of_mem_of_notMem {i : V} (hi : ∀ a, i ≤ a) (hS : i ∈ S) (hT : i ∉ T) :
    LexBefore S T := ⟨i, hS, hT, fun b hb => absurd (hi b) (not_le.mpr hb)⟩

end TopComb.AlgebraicShifting
