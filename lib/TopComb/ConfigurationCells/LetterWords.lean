module

public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

@[expose] public section

/-!
# Pairs of words whose letters can be divided

Let `S` be a set of letters such that some letters `s` can be divided into two letters `a`, `b`
(`div s a b`), and let every letter `s` have a least part `low s` in a linearly ordered set `Z`. The
letters `el z` with only one part cannot be divided (`LetterSystem`).

* `Decreasing b w`: the letters of `w` are `el z₁, el z₂, …` with `b ≥ z₁ ≥ z₂ ≥ …`;
* `MergePair b w u`: the pairs of words. If a word `w` begins with a decreasing word with the last
  letter `el z` and the next letter `s'` has a least part larger than `z`, then `u` has the letter
  `s` with the parts `el z` and `s'` instead of these two;
* `decreasing_or_mergePair`: every word is decreasing or belongs to a pair;
* `MergePair.left_unique`, `MergePair.right_unique`, `MergePair.not_mergePair`: it belongs to at
  most one pair;
* `Refines w u`: `w` arises from `u` if one letter is divided;
* `MergePair.lt_of_refines`: if `(w', u)` and `(w, u')` are pairs, `w ≠ w'` and `Refines w u`, then
  the word of the least parts of `w'` is smaller than that of `w` in the lexicographic order.
-/

namespace TopComb.ConfigurationCells

/-- Letters with divisions into two letters and a least part. -/
structure LetterSystem (S Z : Type) [LinearOrder Z] where
  /-- The letter `s` can be divided into the letters `a` and `b`. -/
  div : S → S → S → Prop
  /-- The letter with one part. -/
  el : Z → S
  /-- The least part of a letter. -/
  low : S → Z
  low_el : ∀ z, low (el z) = z
  not_div_el : ∀ z a b, ¬ div (el z) a b
  eq_el_or_exists_div : ∀ s, s = el (low s) ∨ ∃ s', div s (el (low s)) s' ∧ low s < low s'
  exists_div : ∀ z s', z < low s' → ∃ s, div s (el z) s' ∧ low s = z
  low_le : ∀ s a b, div s a b → low s ≤ low a
  right_unique : ∀ s a b b', div s a b → div s a b' → b = b'
  whole_unique : ∀ s s' a b, div s a b → div s' a b → s = s'

namespace LetterSystem

variable {S Z : Type} [LinearOrder Z] (L : LetterSystem S Z)

/-- The words of letters with one part in weakly decreasing order, beginning with at most `b`. -/
inductive Decreasing : WithTop Z → List S → Prop
  | nil (b : WithTop Z) : Decreasing b []
  | cons {b : WithTop Z} {z : Z} {w : List S} : z ≤ b → Decreasing z w → Decreasing b (L.el z :: w)

/-- The pairs of words. -/
inductive MergePair : WithTop Z → List S → List S → Prop
  | merge {b : WithTop Z} {s s' : S} (t : List S) : L.low s ≤ b → L.low s < L.low s' →
      L.div s (L.el (L.low s)) s' → MergePair b (L.el (L.low s) :: s' :: t) (s :: t)
  | cons {b : WithTop Z} {z : Z} {w u : List S} : z ≤ b → MergePair z w u →
      MergePair b (L.el z :: w) (L.el z :: u)

/-- The first word arises from the second one if one letter is divided. -/
inductive Refines : List S → List S → Prop
  | here {s a b : S} (t : List S) : L.div s a b → Refines (a :: b :: t) (s :: t)
  | cons (s : S) {w u : List S} : Refines w u → Refines (s :: w) (s :: u)

variable {L} {b b' : WithTop Z} {w w' u u' t : List S} {s s' : S}

theorem el_injective : Function.Injective L.el := fun z z' h ↦ by
  rw [← L.low_el z, h, L.low_el]

namespace MergePair

theorem exists_eq_cons (h : L.MergePair b w u) :
    (∃ z : Z, z ≤ b ∧ ∃ t, w = L.el z :: t) ∧ ∃ s t, L.low s ≤ b ∧ u = s :: t := by
  cases h with
  | merge t h₁ _ _ => exact ⟨⟨_, h₁, _, rfl⟩, _, _, h₁, rfl⟩
  | cons h₁ _ => exact ⟨⟨_, h₁, _, rfl⟩, _, _, by rwa [L.low_el], rfl⟩

theorem low_le_left (h : L.MergePair b (s :: w) u) : L.low s ≤ b := by
  obtain ⟨⟨z, hz, t, h⟩, -⟩ := h.exists_eq_cons
  rw [(List.cons_eq_cons.mp h).1, L.low_el]
  exact hz

theorem low_le_right (h : L.MergePair b w (s :: u)) : L.low s ≤ b := by
  obtain ⟨-, s', t, hs, h⟩ := h.exists_eq_cons
  rwa [(List.cons_eq_cons.mp h).1]

/-- The second word of a pair determines the first one. -/
theorem left_unique (h : L.MergePair b w u) (h' : L.MergePair b' w' u) : w = w' := by
  induction h generalizing b' w' with
  | @merge b s s' t _ _ hd =>
    generalize hu : s :: t = u at h'
    cases h' with
    | merge _ _ _ hd' =>
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hu
      rw [L.right_unique _ _ _ _ hd hd']
    | cons _ _ =>
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hu
      exact absurd hd (L.not_div_el _ _ _)
  | @cons b z w u _ _ ih =>
    generalize hu : L.el z :: u = u' at h'
    cases h' with
    | merge _ _ _ hd =>
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hu
      exact absurd hd (L.not_div_el _ _ _)
    | cons _ h' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      rw [h₁, ih h']

/-- The first word of a pair determines the second one. -/
theorem right_unique (h : L.MergePair b w u) (h' : L.MergePair b' w u') : u = u' := by
  induction h generalizing b' u' with
  | @merge b s s' t _ hl hd =>
    generalize hw : L.el (L.low s) :: s' :: t = w at h'
    cases h' with
    | merge _ _ _ hd' =>
      obtain ⟨h₁, h₂⟩ := List.cons_eq_cons.mp hw
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp h₂
      rw [← h₁] at hd'
      rw [L.whole_unique _ _ _ _ hd hd']
    | cons _ h' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
      rw [← el_injective h₁] at h'
      exact absurd (WithTop.coe_le_coe.mp h'.low_le_left) (not_le.mpr hl)
  | @cons b z w u _ h ih =>
    generalize hw : L.el z :: w = w' at h'
    cases h' with
    | merge _ _ hl _ =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
      rw [el_injective h₁] at h
      exact absurd (WithTop.coe_le_coe.mp h.low_le_left) (not_le.mpr hl)
    | cons _ h' =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
      rw [h₁, ih h']

/-- The second word of a pair is not the first word of a pair. -/
theorem not_mergePair (h : L.MergePair b w u) : ¬ L.MergePair b' u u' := by
  intro h'
  induction h generalizing b' u' with
  | @merge b s s' t _ _ hd =>
    obtain ⟨⟨z, -, t', h⟩, -⟩ := h'.exists_eq_cons
    rw [(List.cons_eq_cons.mp h).1] at hd
    exact L.not_div_el _ _ _ hd
  | @cons b z w u _ h ih =>
    generalize hu : L.el z :: u = u'' at h'
    cases h' with
    | merge _ _ hl _ =>
      obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hu
      rw [el_injective h₁] at h
      exact absurd (WithTop.coe_le_coe.mp h.low_le_right) (not_le.mpr hl)
    | cons _ h' =>
      obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp hu
      exact ih h'

theorem refines (h : L.MergePair b w u) : L.Refines w u := by
  induction h with
  | merge t _ _ hd => exact .here t hd
  | cons _ _ ih => exact .cons _ ih

/-- Let `(w', u)` and `(w, u')` be different pairs such that `w` arises from `u` if one letter is
divided. Then the word of the least parts of `w'` is smaller than that of `w`. -/
theorem lt_of_refines (h : L.MergePair b w' u) (hr : L.Refines w u) (h' : L.MergePair b w u')
    (hne : w ≠ w') : w'.map L.low < w.map L.low := by
  induction h generalizing w u' with
  | @merge b s s' t _ _ hd =>
    cases hr with
    | @here _ a c _ hd' =>
      rcases (L.low_le _ _ _ hd').lt_or_eq with hlt | he
      · exact List.cons_lt_cons_iff.mpr (.inl (by rwa [L.low_el]))
      · obtain ⟨⟨z, -, t', ha⟩, -⟩ := h'.exists_eq_cons
        obtain rfl := (List.cons_eq_cons.mp ha).1
        rw [L.low_el] at he
        subst he
        exact absurd (by rw [L.right_unique _ _ _ _ hd hd']) hne
    | cons _ _ =>
      obtain ⟨⟨z, -, t', hs⟩, -⟩ := h'.exists_eq_cons
      rw [(List.cons_eq_cons.mp hs).1] at hd
      exact absurd hd (L.not_div_el _ _ _)
  | @cons b z w₀ u _ h ih =>
    cases hr with
    | here _ hd => exact absurd hd (L.not_div_el _ _ _)
    | @cons _ v _ hr =>
      refine List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ?_⟩)
      generalize hw : L.el z :: v = w at h'
      cases h' with
      | merge t _ hl _ =>
        obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
        obtain ⟨⟨z', hz', t', rfl⟩, -⟩ := h.exists_eq_cons
        refine List.cons_lt_cons_iff.mpr (.inl ?_)
        rw [L.low_el]
        rw [← el_injective h₁] at hl
        exact (WithTop.coe_le_coe.mp hz').trans_lt hl
      | cons _ h' =>
        obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp hw
        rw [← el_injective h₁] at h'
        exact ih hr h' fun he ↦ hne (by rw [he])

end MergePair

theorem decreasing_or_mergePair_or_lt (t : List S) (b : WithTop Z) :
    L.Decreasing b t ∨ (∃ u, L.MergePair b t u) ∨ (∃ w, L.MergePair b w t) ∨
      ∃ s v, t = s :: v ∧ b < L.low s := by
  induction t generalizing b with
  | nil => exact .inl (.nil b)
  | cons s t ih =>
    by_cases hb : L.low s ≤ b
    · rcases L.eq_el_or_exists_div s with hs | ⟨s', hd, hl⟩
      · rw [hs]
        rcases ih (L.low s) with h | ⟨u, h⟩ | ⟨w, h⟩ | ⟨s', v, rfl, h⟩
        · exact .inl (.cons hb h)
        · exact .inr (.inl ⟨_, .cons hb h⟩)
        · exact .inr (.inr (.inl ⟨_, .cons hb h⟩))
        · obtain ⟨s'', hd, hl⟩ := L.exists_div _ _ (WithTop.coe_lt_coe.mp h)
          rw [← hl] at h hb hd ⊢
          exact .inr (.inl ⟨_, .merge v hb (WithTop.coe_lt_coe.mp h) hd⟩)
      · exact .inr (.inr (.inl ⟨_, .merge t hb hl hd⟩))
    · exact .inr (.inr (.inr ⟨s, t, rfl, not_le.mp hb⟩))

/-- Every word is decreasing or belongs to a pair. -/
theorem decreasing_or_mergePair (t : List S) :
    L.Decreasing ⊤ t ∨ (∃ u, L.MergePair ⊤ t u) ∨ ∃ w, L.MergePair ⊤ w t := by
  rcases decreasing_or_mergePair_or_lt (L := L) t ⊤ with h | h | h | ⟨s, v, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact absurd h not_top_lt

namespace Decreasing

theorem not_mergePair (h : L.Decreasing b t) (w : List S) :
    ¬ L.MergePair b' t w ∧ ¬ L.MergePair b' w t := by
  induction h generalizing b' w with
  | nil =>
    constructor <;> intro h
    · obtain ⟨⟨_, _, _, h⟩, -⟩ := h.exists_eq_cons
      cases h
    · obtain ⟨-, _, _, _, h⟩ := h.exists_eq_cons
      cases h
  | @cons b z t _ h ih =>
    constructor <;> intro h' <;> generalize ht : L.el z :: t = t' at h'
    · cases h' with
      | merge _ _ hl _ =>
        obtain ⟨h₁, rfl⟩ := List.cons_eq_cons.mp ht
        cases h with
        | cons hz _ =>
          rw [L.low_el, ← el_injective h₁] at hl
          exact absurd (WithTop.coe_le_coe.mp hz) (not_le.mpr hl)
      | cons _ h' =>
        obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp ht
        exact (ih _).1 h'
    · cases h' with
      | merge _ _ _ hd =>
        obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp ht
        exact absurd hd (L.not_div_el _ _ _)
      | cons _ h' =>
        obtain ⟨-, rfl⟩ := List.cons_eq_cons.mp ht
        exact (ih _).2 h'

/-- The letters of a decreasing word cannot be divided. -/
theorem not_refines (h : L.Decreasing b t) (w : List S) : ¬ L.Refines w t := by
  intro hr
  induction h generalizing w with
  | nil => cases hr
  | cons _ _ ih =>
    cases hr with
    | here _ hd => exact L.not_div_el _ _ _ hd
    | cons _ hr => exact ih _ hr

end Decreasing

end LetterSystem

end TopComb.ConfigurationCells
