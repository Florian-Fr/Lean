module

public import TopComb.PosetSorting.CorrelationEvents
import Mathlib.Data.Finset.Max

/-!
# Deleting the first two elements of a linear extension

If `x` is minimal and `y` is minimal after removing `x`, prepending `x, y` is a bijection
from extensions of the remaining order to extensions with these two initial labels.
A unique cover of a minimal point satisfies the second condition. Distinct unique covers
of the same minimal point contribute disjoint events to the upper-closure probability.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*, Section 3.3,
  Corollaries 3.10 and 3.11.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TopComb.PosetSorting

variable {X : Type*} {r : X → X → Prop} {x y : X}

/-- The point `y` covers the point `x`. -/
def IsCover (r : X → X → Prop) (x y : X) : Prop :=
  r x y ∧ x ≠ y ∧ ∀ z, r x z → r z y → z = x ∨ z = y

/-- Condition (◇) in Section 3.3. The point `y` covers `x` and covers no other point.
There may be several choices of such a point `y` above `x`. -/
def IsUniqueCover (r : X → X → Prop) (x y : X) : Prop :=
  IsCover r x y ∧ ∀ z, IsCover r z y → z = x

variable [Fintype X]

/-- In a finite poset a minimal point is the only strict predecessor of each of its
unique covers. -/
theorem IsUniqueCover.predecessors [IsPartialOrder X r] (h : IsUniqueCover r x y)
    (hx : IsMin r x) (a : X) (ha : r a y) : a = x ∨ a = y := by
  by_cases hay : a = y
  · exact .inr hay
  obtain ⟨s, hs⟩ := linearExtensions_nonempty r
  obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 hs
  let T := univ.filter fun b => r a b ∧ r b y ∧ b ≠ y
  have hn : T.Nonempty := ⟨a, by simp [T, refl_of r, ha, hay]⟩
  obtain ⟨b, hb, hmax⟩ := T.exists_max_image (position s) hn
  obtain ⟨hab, hby, hb'⟩ := (mem_filter_univ b).1 hb
  have hc : IsCover r b y := by
    refine ⟨hby, hb', fun c hbc hcy => ?_⟩
    by_cases h' : c = y
    · exact .inr h'
    have hm := hmax c ((mem_filter_univ c).2 ⟨trans_of r hab hbc, hcy, h'⟩)
    exact .inl (by
      by_contra hne
      exact (Nat.not_succ_le_self _)
        ((position_add_one_le (hsub _ _ hbc) (fun h => hne h.symm)).trans hm))
  exact .inl (hx a (h.2 b hc ▸ hab))

namespace InitialPair

variable [DecidableEq X]

private abbrev Rest (x y : X) := {a : X // a ∉ ({x, y} : Finset X)}

private def restrict (x y : X) (s : X → X → Prop) : Rest x y → Rest x y → Prop :=
  fun a b => s a b

omit [DecidableEq X] in
private theorem order_iff_position {s : X → X → Prop} [IsLinearOrder X s] (a b : X) :
    s a b ↔ position s a ≤ position s b := by
  obtain ⟨e, rfl⟩ := exists_eq_ofEquiv rfl s
  rw [ofEquiv_apply, position_ofEquiv, position_ofEquiv]
  omega

omit [DecidableEq X] in
private theorem first_le {s : X → X → Prop} [IsLinearOrder X s] (hx : position s x = 1)
    (a : X) : s x a := by
  rw [order_iff_position (s := s), hx]
  exact (mem_Icc.1 (position_mem_Icc a)).1

omit [DecidableEq X] in
private theorem second_le {s : X → X → Prop} [IsLinearOrder X s] (hx : position s x = 1)
    (hy : position s y = 2) {a : X} (ha : a ≠ x) : s y a := by
  rw [order_iff_position (s := s), hy]
  have hp := (mem_Icc.1 (position_mem_Icc (s := s) a)).1
  have hne := (position_injective s).ne ha
  omega

private theorem restrict_inj {s t : X → X → Prop} [IsLinearOrder X s] [IsLinearOrder X t]
    (hsx : position s x = 1) (hsy : position s y = 2)
    (htx : position t x = 1) (hty : position t y = 2)
    (he : restrict x y s = restrict x y t) : s = t := by
  symm
  apply eq_of_forall_imp
  intro a b hab
  by_cases hax : a = x
  · subst a
    exact first_le htx _
  by_cases hbx : b = x
  · subst b
    exact (hax (antisymm_of s hab (first_le hsx _))).elim
  by_cases hay : a = y
  · subst a
    exact second_le htx hty hbx
  by_cases hby : b = y
  · subst b
    exact (hay (antisymm_of s hab (second_le hsx hsy hax))).elim
  let a' : Rest x y := ⟨a, by simp [hax, hay]⟩
  let b' : Rest x y := ⟨b, by simp [hbx, hby]⟩
  change restrict x y t a' b'
  rw [← he]
  exact hab

private theorem restrict_surj (hx : IsMin r x) (hxy : x ≠ y)
    (hy : ∀ a, r a y → a = x ∨ a = y)
    {t : Rest x y → Rest x y → Prop} (ht : t ∈ linearExtensions (deleteSet r {x, y})) :
    ∃ s ∈ linearExtensions r, position s x = 1 ∧ position s y = 2 ∧ restrict x y s = t := by
  obtain ⟨hlin, ht⟩ := mem_linearExtensions.1 ht
  let P : Finset X := {x, y}
  let k (a : X) : ℕ :=
    if h : a ∉ P then position t ⟨a, h⟩ + 2 else if a = x then 1 else 2
  have kx : k x = 1 := by simp [k, P]
  have ky : k y = 2 := by simp [k, P, hxy.symm]
  have kr (a : Rest x y) : k a = position t a + 2 := by
    have h : a.val ∉ P := a.property
    simp only [k, h, not_false_eq_true, ↓reduceDIte]
  have k₂ (a : X) : k a ≤ 2 ↔ a ∈ P := by
    by_cases ha : a ∈ P
    · rcases mem_insert.1 ha with h | h
      · rw [h, kx]
        simp [P]
      · rw [mem_singleton] at h
        rw [h, ky]
        simp [P]
    · refine iff_of_false ?_ ha
      have hp : 1 ≤ position t ⟨a, ha⟩ :=
        (mem_Icc.1 (position_mem_Icc (s := t) (⟨a, ha⟩ : Rest x y))).1
      have h : k a = position t ⟨a, ha⟩ + 2 := kr ⟨a, ha⟩
      omega
  have k₁ (a : X) : k a ≤ 1 ↔ a = x := by
    constructor
    · intro h
      have ha := (k₂ a).1 (h.trans (by decide))
      rcases mem_insert.1 ha with ha | ha
      · exact ha
      · rw [mem_singleton] at ha
        rw [ha, ky] at h
        omega
    · rintro rfl
      exact kx.le
  have inj : Function.Injective k := by
    intro a b hab
    by_cases ha : a ∈ P
    · have hb := (k₂ b).1 (hab ▸ (k₂ a).2 ha)
      simp only [P, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
    have hb : b ∉ P := fun h => ha ((k₂ a).1 (hab.symm ▸ (k₂ b).2 h))
    have h : position t ⟨a, ha⟩ + 2 = position t ⟨b, hb⟩ + 2 :=
      (kr ⟨a, ha⟩).symm.trans (hab.trans (kr ⟨b, hb⟩))
    exact congrArg Subtype.val (position_injective t (Nat.add_right_cancel h))
  let s (a b : X) := k a ≤ k b
  have hs : IsLinearOrder X s := inj.isLinearOrder_onFun (· ≤ ·)
  have he : restrict x y s = t := by
    ext a b
    change k a ≤ k b ↔ t a b
    rw [kr, kr, Nat.add_le_add_iff_right, ← order_iff_position (s := t)]
  refine ⟨s, mem_linearExtensions.2 ⟨hs, ?_⟩, ?_, ?_, he⟩
  · intro a b hab
    by_cases hb : b ∈ P
    · rcases mem_insert.1 hb with h | h
      · subst b
        rw [hx _ hab]
      · rw [mem_singleton] at h
        subst b
        rcases hy _ hab with h | h
        · subst a
          change k x ≤ k y
          omega
        · subst a
          exact refl_of s _
    by_cases ha : a ∈ P
    · have hle := (k₂ a).2 ha
      have hgt : ¬ k b ≤ 2 := fun h => hb ((k₂ b).1 h)
      change k a ≤ k b
      omega
    change restrict x y s ⟨a, ha⟩ ⟨b, hb⟩
    rw [he]
    exact ht _ _ hab
  · unfold position
    rw [← card_singleton x]
    congr 1
    ext a
    simp only [mem_filter_univ, mem_singleton]
    change k a ≤ k x ↔ _
    rw [kx, k₁]
  · unfold position
    rw [← card_pair hxy]
    congr 1
    ext a
    simp only [mem_filter_univ]
    change k a ≤ k y ↔ a ∈ P
    rw [ky, k₂]

end InitialPair

variable [DecidableEq X]

open InitialPair in
/-- If `x` is minimal and `y` becomes minimal upon deletion of `x`, the number of
extensions beginning with `x, y` equals the number after deleting both points. -/
theorem card_linearExtensions_initial_pair (r : X → X → Prop)
    (hx : IsMin r x) (hy : ∀ a, r a y → a = x ∨ a = y) (hxy : x ≠ y) :
    #{s ∈ linearExtensions r | position s x = 1 ∧ position s y = 2} = deletedCount r {x, y} := by
  unfold deletedCount
  refine card_bij (fun s _ => restrict x y s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hlin, hsub⟩ := mem_linearExtensions.1 (mem_filter.1 hs).1
    exact mem_linearExtensions.2 ⟨Subtype.val_injective.isLinearOrder_onFun s,
      fun _ _ h => hsub _ _ h⟩
  · intro s hs t ht he
    obtain ⟨hs, hsx, hsy⟩ := mem_filter.1 hs
    obtain ⟨ht, htx, hty⟩ := mem_filter.1 ht
    have := (mem_linearExtensions.1 hs).1
    have := (mem_linearExtensions.1 ht).1
    exact restrict_inj hsx hsy htx hty he
  · intro t ht
    obtain ⟨s, hs, hsx, hsy, he⟩ := restrict_surj hx hxy hy ht
    exact ⟨s, mem_filter.2 ⟨hs, hsx, hsy⟩, he⟩

/-- The probability of a specified admissible initial pair. -/
theorem pairProb_initial_pair (r : X → X → Prop)
    (hx : IsMin r x) (hy : ∀ a, r a y → a = x ∨ a = y) (hxy : x ≠ y) :
    pairProb r {x} {y} = (deletedCount r {x, y} : ℝ) / #(linearExtensions r) := by
  unfold pairProb extensionProb
  rw [← card_linearExtensions_initial_pair r hx hy hxy]
  congr 3
  ext s
  simp [Hits]

/-- Two distinct minimal points can always appear as the first two labels. -/
theorem pairProb_singleton_eq_deleted (r : X → X → Prop)
    (hx : IsMin r x) (hy : IsMin r y) (hxy : x ≠ y) :
    pairProb r {x} {y} = (deletedCount r {x, y} : ℝ) / #(linearExtensions r) :=
  pairProb_initial_pair r hx (fun a h => .inr (hy a h)) hxy

/-- Each unique cover contributes its own deletion count to the upper-closure event. -/
theorem deleted_le_pairProb_upperClosure (r : X → X → Prop) [IsPartialOrder X r]
    (hx : IsMin r x) (hy : IsUniqueCover r x y) :
    (deletedCount r {x, y} : ℝ) / #(linearExtensions r) ≤ pairProb r {x} (upperClosure r {x}) := by
  rw [← pairProb_initial_pair r hx (hy.predecessors hx) hy.1.2.1]
  unfold pairProb extensionProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.2
  apply card_le_card
  intro s hs
  simp only [mem_filter] at hs ⊢
  obtain ⟨hmem, h₁, a, ha, h₂⟩ := hs
  obtain rfl := mem_singleton.1 ha
  refine ⟨hmem, h₁, _, ?_, h₂⟩
  rw [upperClosure, mem_filter_univ]
  exact ⟨x, mem_singleton_self _, hy.1.1⟩

end TopComb.PosetSorting
