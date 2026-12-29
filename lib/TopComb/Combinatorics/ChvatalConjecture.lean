module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Two cases of Chvátal's conjecture

A downset is a finite family `C` of finite sets that contains with a set all of its subsets. The
star of an element `a` is the subfamily of the sets that contain `a`. V. Chvátal conjectured that no
intersecting subfamily of `C` has more members than the largest star. This file proves the
conjecture for an intersecting family `F ⊆ C` in two cases:

* `card_le_max_card_star`: `F` is contained in the union of the stars of two elements `a` and `b`;
  then the star of `a` or the star of `b` is at least as large as `F` (D. Kleitman, T. Magnanti),
* `exists_card_le_card_star_of_card_le_three`: all members of `F` have at most three elements
  (F. Sterboul).

The proofs follow J. Olarte, F. Santos and J. Spreer. The main tool is an exchange (`flip`): sets
`B` in `F` that contain `a` and `v` but not `b` are replaced by `B \ {v}`, and sets that contain `b`
and `v` but not `a` are deleted, in both cases only if `B \ {v}` is not in `F`. One of the two
exchanges, for `(a, b)` or for `(b, a)`, gives a larger family, or a family of the same size with
smaller members (`exists_improvement`).

For families of triangles, the exchange and three further constructions give an intersecting family
that is at least as large and contains a set with at most two elements, unless there are only six
vertices. In this last case the family has at most 10 members, and some star has at least 10.

## References

* J. Olarte, F. Santos, J. Spreer, *Short proof of two cases of Chvátal's conjecture*,
  Discrete Mathematics 342 (2019), 2192–2194, arXiv:1804.03646.
-/

@[expose] public section

namespace TopComb.ChvatalConjecture

open Finset

variable {V : Type*} [DecidableEq V] {C F : Finset (Finset V)} {a b v : V}

/-- The star of `a` in the family `C`: all members of `C` that contain `a`. -/
def star (C : Finset (Finset V)) (a : V) : Finset (Finset V) :=
  {B ∈ C | a ∈ B}

theorem mem_star {B : Finset V} : B ∈ star C a ↔ B ∈ C ∧ a ∈ B := by simp [star]

theorem star_subset (C : Finset (Finset V)) (a : V) : star C a ⊆ C := filter_subset _ _

/-- A star is an intersecting family. -/
theorem intersecting_star (C : Finset (Finset V)) (a : V) :
    (star C a : Set (Finset V)).Intersecting := fun _ hB _ hB' ↦
  Finset.not_disjoint_iff.2 ⟨a, (mem_star.1 hB).2, (mem_star.1 hB').2⟩

/-! ### The exchange -/

/-- The sets `B` in `F` that contain `a` and `v` but not `b`, and for which `B \ {v}` is not
in `F`. -/
def flipSet (F : Finset (Finset V)) (a b v : V) : Finset (Finset V) :=
  {B ∈ F | a ∈ B ∧ v ∈ B ∧ b ∉ B ∧ B.erase v ∉ F}

/-- The exchange: the sets of `flipSet F b a v` are deleted, and every `B` in `flipSet F a b v` is
replaced by the two sets `B` and `B \ {v}`. -/
def flip (F : Finset (Finset V)) (a b v : V) : Finset (Finset V) :=
  (F \ flipSet F b a v) ∪ (flipSet F a b v).image (·.erase v)

theorem mem_flipSet {B : Finset V} :
    B ∈ flipSet F a b v ↔ B ∈ F ∧ a ∈ B ∧ v ∈ B ∧ b ∉ B ∧ B.erase v ∉ F := by simp [flipSet]

theorem flipSet_subset : flipSet F a b v ⊆ F := filter_subset _ _

theorem disjoint_flip :
    Disjoint (F \ flipSet F b a v) ((flipSet F a b v).image (·.erase v)) := by
  rw [Finset.disjoint_left]
  intro B hB hB'
  obtain ⟨B, hB'', rfl⟩ := mem_image.1 hB'
  exact (mem_flipSet.1 hB'').2.2.2.2 (mem_sdiff.1 hB).1

theorem injOn_erase_flipSet :
    Set.InjOn (fun B : Finset V ↦ B.erase v) (flipSet F a b v : Set (Finset V)) := by
  intro B hB B' hB' h
  have h' : insert v (B.erase v) = insert v (B'.erase v) := congrArg _ h
  rwa [insert_erase (mem_flipSet.1 hB).2.2.1, insert_erase (mem_flipSet.1 hB').2.2.1] at h'

theorem card_flip : #(flip F a b v) + #(flipSet F b a v) = #F + #(flipSet F a b v) := by
  rw [flip, card_union_of_disjoint disjoint_flip, card_image_of_injOn injOn_erase_flipSet]
  have := card_sdiff_add_card_eq_card (flipSet_subset (F := F) (a := b) (b := a) (v := v))
  omega

theorem sum_card_flip :
    ∑ B ∈ flip F a b v, #B + ∑ B ∈ flipSet F b a v, #B + #(flipSet F a b v) =
      ∑ B ∈ F, #B + ∑ B ∈ flipSet F a b v, #B := by
  rw [flip, sum_union disjoint_flip, sum_image injOn_erase_flipSet]
  have h₁ := sum_sdiff (f := fun B : Finset V ↦ #B)
    (flipSet_subset (F := F) (a := b) (b := a) (v := v))
  have h₂ : ∑ B ∈ flipSet F a b v, #(B.erase v) + #(flipSet F a b v) =
      ∑ B ∈ flipSet F a b v, #B := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun B hB ↦ card_erase_add_one (mem_flipSet.1 hB).2.2.1
  omega

theorem flip_subset (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C) : flip F a b v ⊆ C := by
  intro B hB
  rcases mem_union.1 hB with hB | hB
  · exact hF (mem_sdiff.1 hB).1
  · obtain ⟨B, hB', rfl⟩ := mem_image.1 hB
    exact hC (erase_subset v B) (hF (flipSet_subset hB'))

/-- **The exchange preserves intersecting families**, Lemma 2.1 of J. Olarte, F. Santos, J. Spreer,
*Short proof of two cases of Chvátal's conjecture*, arXiv:1804.03646. Every member of `F` that
contains `v` is assumed to contain `a` or `b`. -/
theorem intersecting_flip (hI : (F : Set (Finset V)).Intersecting) (hva : v ≠ a)
    (hv : ∀ B ∈ F, v ∈ B → a ∈ B ∨ b ∈ B) : (flip F a b v : Set (Finset V)).Intersecting := by
  have key : ∀ B₁ ∈ F \ flipSet F b a v, ∀ B₂ ∈ flipSet F a b v, ¬Disjoint B₁ (B₂.erase v) := by
    intro B₁ h₁ B₂ h₂
    obtain ⟨h₁, h₁'⟩ := mem_sdiff.1 h₁
    obtain ⟨h₂, ha₂, -, -, -⟩ := mem_flipSet.1 h₂
    rw [Finset.not_disjoint_iff]
    by_cases ha : a ∈ B₁
    · exact ⟨a, ha, mem_erase.2 ⟨hva.symm, ha₂⟩⟩
    by_cases hv₁ : v ∈ B₁
    · have hb : b ∈ B₁ := (hv B₁ h₁ hv₁).resolve_left ha
      have h₃ : B₁.erase v ∈ F := by
        by_contra h
        exact h₁' (mem_flipSet.2 ⟨h₁, hb, hv₁, ha, h⟩)
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI h₃ h₂)
      exact ⟨x, mem_of_mem_erase hx, mem_erase.2 ⟨ne_of_mem_erase hx, hx'⟩⟩
    · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI h₁ h₂)
      exact ⟨x, hx, mem_erase.2 ⟨fun h ↦ hv₁ (h ▸ hx), hx'⟩⟩
  intro B₁ h₁ B₂ h₂
  rcases mem_union.1 (mem_coe.1 h₁) with h₁ | h₁ <;> rcases mem_union.1 (mem_coe.1 h₂) with h₂ | h₂
  · exact hI (mem_sdiff.1 h₁).1 (mem_sdiff.1 h₂).1
  · obtain ⟨B₂, h₃, rfl⟩ := mem_image.1 h₂
    exact key B₁ h₁ B₂ h₃
  · obtain ⟨B₁, h₃, rfl⟩ := mem_image.1 h₁
    exact fun h ↦ key B₂ h₂ B₁ h₃ h.symm
  · obtain ⟨B₁, h₃, rfl⟩ := mem_image.1 h₁
    obtain ⟨B₂, h₄, rfl⟩ := mem_image.1 h₂
    exact Finset.not_disjoint_iff.2 ⟨a, mem_erase.2 ⟨hva.symm, (mem_flipSet.1 h₃).2.1⟩,
      mem_erase.2 ⟨hva.symm, (mem_flipSet.1 h₄).2.1⟩⟩

theorem flip_subset_star_union (hva : v ≠ a) (hF : ∀ B ∈ F, a ∈ B ∨ b ∈ B) :
    ∀ B ∈ flip F a b v, a ∈ B ∨ b ∈ B := by
  intro B hB
  rcases mem_union.1 hB with hB | hB
  · exact hF B (mem_sdiff.1 hB).1
  · obtain ⟨B, hB', rfl⟩ := mem_image.1 hB
    exact .inl (mem_erase.2 ⟨hva.symm, (mem_flipSet.1 hB').2.1⟩)

/-! ### Families in the union of two stars -/

/-- **An improvement**, Corollary 2.2 of J. Olarte, F. Santos, J. Spreer, *Short proof of two cases
of Chvátal's conjecture*, arXiv:1804.03646: an intersecting family in the union of two stars that is
not contained in one of them can be replaced by a larger one, or by one of the same size whose
members have a smaller total number of elements. -/
theorem exists_improvement (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C)
    (hI : (F : Set (Finset V)).Intersecting) (hab : F ⊆ star C a ∪ star C b)
    (ha : ¬F ⊆ star C a) (hb : ¬F ⊆ star C b) :
    ∃ F' ⊆ C, (F' : Set (Finset V)).Intersecting ∧ F' ⊆ star C a ∪ star C b ∧
      (#F < #F' ∨ #F = #F' ∧ ∑ B ∈ F', #B < ∑ B ∈ F, #B) := by
  have hab' : ∀ B ∈ F, a ∈ B ∨ b ∈ B := fun B hB ↦
    (mem_union.1 (hab hB)).imp (fun h ↦ (mem_star.1 h).2) (fun h ↦ (mem_star.1 h).2)
  -- a minimal member of `F` that contains `a` but not `b`
  obtain ⟨B₀, hB₀, hbB₀⟩ : ∃ B ∈ F, b ∉ B := by
    by_contra! h
    exact hb fun B hB ↦ mem_star.2 ⟨hF hB, h B hB⟩
  obtain ⟨B, hB, hmin⟩ := exists_min_image {B ∈ F | b ∉ B} card ⟨B₀, by simp [hB₀, hbB₀]⟩
  obtain ⟨hB, hbB⟩ := mem_filter.1 hB
  have haB : a ∈ B := (hab' B hB).resolve_right hbB
  obtain ⟨v, hvB, hva⟩ : ∃ v ∈ B, v ≠ a := by
    by_contra! h
    refine ha fun B' hB' ↦ mem_star.2 ⟨hF hB', ?_⟩
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI hB hB')
    exact h x hx ▸ hx'
  have hvb : v ≠ b := fun h ↦ hbB (h ▸ hvB)
  have hR : B ∈ flipSet F a b v := by
    refine mem_flipSet.2 ⟨hB, haB, hvB, hbB, fun h ↦ ?_⟩
    have h₁ := hmin (B.erase v) (mem_filter.2 ⟨h, fun h' ↦ hbB (mem_of_mem_erase h')⟩)
    have h₂ := card_erase_lt_of_mem hvB
    omega
  have hpos : 0 < #(flipSet F a b v) := card_pos.2 ⟨B, hR⟩
  have h₁ := card_flip (F := F) (a := a) (b := b) (v := v)
  have h₂ := card_flip (F := F) (a := b) (b := a) (v := v)
  have h₃ := sum_card_flip (F := F) (a := a) (b := b) (v := v)
  have h₄ := sum_card_flip (F := F) (a := b) (b := a) (v := v)
  have h₅ : (#F < #(flip F a b v) ∨ #F = #(flip F a b v) ∧
      ∑ B ∈ flip F a b v, #B < ∑ B ∈ F, #B) ∨ (#F < #(flip F b a v) ∨ #F = #(flip F b a v) ∧
      ∑ B ∈ flip F b a v, #B < ∑ B ∈ F, #B) := by omega
  have hst : ∀ G ⊆ C, (∀ B ∈ G, a ∈ B ∨ b ∈ B) → G ⊆ star C a ∪ star C b := fun G hG h B hB ↦
    mem_union.2 ((h B hB).imp (fun h ↦ mem_star.2 ⟨hG hB, h⟩) (fun h ↦ mem_star.2 ⟨hG hB, h⟩))
  rcases h₅ with h₅ | h₅
  · exact ⟨_, flip_subset hC hF, intersecting_flip hI hva fun B hB _ ↦ hab' B hB,
      hst _ (flip_subset hC hF) (flip_subset_star_union hva hab'), h₅⟩
  · exact ⟨_, flip_subset hC hF, intersecting_flip hI hvb fun B hB _ ↦ (hab' B hB).symm,
      hst _ (flip_subset hC hF) fun B hB ↦
        (flip_subset_star_union hvb (fun B hB ↦ (hab' B hB).symm) B hB).symm, h₅⟩

/-- **The theorem of Kleitman and Magnanti**: an intersecting family in a downset that is contained
in the union of the stars of `a` and `b` is at most as large as the larger of these two stars.
Theorem 1.2 of J. Olarte, F. Santos, J. Spreer, *Short proof of two cases of Chvátal's conjecture*,
arXiv:1804.03646. -/
theorem card_le_max_card_star (hC : IsLowerSet (C : Set (Finset V)))
    (hI : (F : Set (Finset V)).Intersecting) (hab : F ⊆ star C a ∪ star C b) :
    #F ≤ max #(star C a) #(star C b) := by
  have hsub : ∀ {G : Finset (Finset V)}, G ⊆ star C a ∪ star C b → G ⊆ C := fun h ↦
    h.trans (union_subset (star_subset C a) (star_subset C b))
  suffices h : ∀ n, ∀ F : Finset (Finset V), (F : Set (Finset V)).Intersecting →
      F ⊆ star C a ∪ star C b → (#C - #F) * (∑ B ∈ C, #B + 1) + ∑ B ∈ F, #B ≤ n →
      #F ≤ max #(star C a) #(star C b) from h _ F hI hab le_rfl
  intro n
  induction n with
  | zero =>
    intro F _ hab hn
    have h : (#C - #F) * (∑ B ∈ C, #B + 1) = 0 := by omega
    have h₁ : #C - #F = 0 := (Nat.mul_eq_zero.1 h).resolve_right (Nat.succ_ne_zero _)
    have h₂ : ∀ B ∈ F, #B = 0 := by
      have : ∑ B ∈ F, #B = 0 := by omega
      exact fun B hB ↦ sum_eq_zero_iff.1 this B hB
    rcases F.eq_empty_or_nonempty with rfl | ⟨B, hB⟩
    · simp
    · have := card_eq_zero.1 (h₂ B hB)
      subst this
      have := hab hB
      simp [mem_star] at this
  | succ n ih =>
    intro F hI hab hn
    by_cases ha : F ⊆ star C a
    · exact (card_le_card ha).trans (le_max_left _ _)
    by_cases hb : F ⊆ star C b
    · exact (card_le_card hb).trans (le_max_right _ _)
    obtain ⟨F', hF', hI', hab', h⟩ := exists_improvement hC (hsub hab) hI hab ha hb
    have h₁ : ∑ B ∈ F', #B ≤ ∑ B ∈ C, #B := sum_le_sum_of_subset hF'
    have h₂ : #F' ≤ #C := card_le_card hF'
    refine le_trans ?_ (ih F' hI' hab' ?_)
    · omega
    · rcases h with h | ⟨h, h'⟩
      · obtain ⟨m, hm⟩ : ∃ m, #C - #F = #C - #F' + 1 + m := ⟨#F' - #F - 1, by omega⟩
        rw [hm] at hn
        have : (#C - #F' + 1 + m) * (∑ B ∈ C, #B + 1) =
          (#C - #F') * (∑ B ∈ C, #B + 1) + (∑ B ∈ C, #B + 1) + m * (∑ B ∈ C, #B + 1) := by ring
        omega
      · rw [← h]
        omega

/-- An intersecting family that contains a set with at most two elements is at most as large as some
star. -/
theorem exists_card_le_card_star_of_card_le_two (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C)
    (hI : (F : Set (Finset V)).Intersecting) {A : Finset V} (hA : A ∈ F) (hA2 : #A ≤ 2) :
    ∃ a, {a} ∈ C ∧ #F ≤ #(star C a) := by
  have hne : A.Nonempty := by
    obtain ⟨x, hx, -⟩ := Finset.not_disjoint_iff.1 (hI hA hA)
    exact ⟨x, hx⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, A = {a, b} := by
    obtain h | h : #A = 1 ∨ #A = 2 := by
      have := card_pos.2 hne
      omega
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h
      exact ⟨a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 h
      exact ⟨a, b, rfl⟩
  have hab : F ⊆ star C a ∪ star C b := by
    intro B hB
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI hA hB)
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_union_left _ (mem_star.2 ⟨hF hB, hx'⟩)
    · exact mem_union_right _ (mem_star.2 ⟨hF hB, mem_singleton.1 hx ▸ hx'⟩)
  have h := card_le_max_card_star hC hI hab
  rcases le_max_iff.1 h with h | h
  · exact ⟨a, hC (by simp : ({a} : Finset V) ≤ {a, b}) (hF hA), h⟩
  · exact ⟨b, hC (by simp : ({b} : Finset V) ≤ {a, b}) (hF hA), h⟩

/-! ### Families of triangles -/

/-- There is an intersecting family in `C` that is at least as large as `F` and contains a set with
at most two elements. -/
def HasReduction (C F : Finset (Finset V)) : Prop :=
  ∃ G ⊆ C, (G : Set (Finset V)).Intersecting ∧ #F ≤ #G ∧ ∃ A ∈ G, #A ≤ 2

theorem HasReduction.exists_card_le_card_star (hC : IsLowerSet (C : Set (Finset V)))
    (h : HasReduction C F) : ∃ a, {a} ∈ C ∧ #F ≤ #(star C a) := by
  obtain ⟨G, hG, hI, hle, A, hA, hA2⟩ := h
  obtain ⟨a, ha, h⟩ := exists_card_le_card_star_of_card_le_two hC hG hI hA hA2
  exact ⟨a, ha, hle.trans h⟩

/-- A set with at most two elements that meets all members of the family can be added. -/
theorem hasReduction_of_forall_not_disjoint (hF : F ⊆ C) (hI : (F : Set (Finset V)).Intersecting)
    {A : Finset V} (hA : A ∈ C) (hA2 : #A ≤ 2) (hne : A.Nonempty)
    (h : ∀ B ∈ F, ¬Disjoint A B) : HasReduction C F := by
  refine ⟨insert A F, insert_subset hA hF, ?_, card_le_card (subset_insert _ _), A,
    mem_insert_self _ _, hA2⟩
  rw [coe_insert]
  exact hI.insert (by simpa [bot_eq_empty] using hne.ne_empty) fun B hB ↦ h B hB

/-- Lemma 3.1(1) of J. Olarte, F. Santos, J. Spreer, *Short proof of two cases of Chvátal's
conjecture*, arXiv:1804.03646: a triangle `T` in the family and a vertex `x` of `T` such that at
most one member of the family meets `T` only in `x`. -/
theorem hasReduction_of_card_dangling_le_one (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C)
    (hI : (F : Set (Finset V)).Intersecting) (h3 : ∀ B ∈ F, #B = 3) {T : Finset V} (hT : T ∈ F)
    {x : V} (hx : x ∈ T) (h : #{B ∈ F | B ∩ T = {x}} ≤ 1) : HasReduction C F := by
  have hT2 : #(T.erase x) = 2 := by rw [card_erase_of_mem hx, h3 T hT]
  have hTF : T.erase x ∉ F := fun h ↦ by have := h3 _ h; omega
  refine ⟨insert (T.erase x) {B ∈ F | B ∩ T ≠ {x}}, insert_subset
    (hC (erase_subset x T) (hF hT)) ((filter_subset _ _).trans hF), ?_, ?_, _,
    mem_insert_self _ _, hT2.le⟩
  · rw [coe_insert]
    refine Set.Intersecting.insert (hI.mono (coe_subset.2 (filter_subset _ _))) ?_ ?_
    · rw [bot_eq_empty]
      rintro h
      simp [h] at hT2
    · intro B hB
      obtain ⟨hB, hBT⟩ := mem_filter.1 (mem_coe.1 hB)
      rw [Finset.not_disjoint_iff]
      by_contra! hcon
      refine hBT (eq_singleton_iff_nonempty_unique_mem.2 ⟨?_, fun y hy ↦ ?_⟩)
      · obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 (hI hB hT)
        exact ⟨y, mem_inter.2 ⟨hy, hy'⟩⟩
      · by_contra hyx
        exact hcon y (mem_erase.2 ⟨hyx, (mem_inter.1 hy).2⟩) (mem_inter.1 hy).1
  · rw [card_insert_of_notMem fun h ↦ hTF (mem_filter.1 h).1]
    have := card_filter_add_card_filter_not (s := F) (fun B ↦ B ∩ T = {x})
    simp only [ne_eq]
    omega

/-- Lemma 3.1(2) of J. Olarte, F. Santos, J. Spreer, *Short proof of two cases of Chvátal's
conjecture*, arXiv:1804.03646: no two triangles of the family share an edge. -/
theorem hasReduction_of_card_inter_le_one (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C)
    (hI : (F : Set (Finset V)).Intersecting) (h3 : ∀ B ∈ F, #B = 3) (hne : F.Nonempty)
    (h : ∀ B ∈ F, ∀ B' ∈ F, B ≠ B' → #(B ∩ B') ≤ 1) : HasReduction C F := by
  obtain ⟨T, hT⟩ := hne
  have hTne : T.Nonempty := card_pos.1 (by rw [h3 T hT]; norm_num)
  obtain ⟨a, haT, hmax⟩ := exists_max_image T (fun x ↦ #(star F x)) hTne
  -- the triangles of `F` at `a`, together with their edges at `a`
  let P : Finset (Σ _ : Finset V, V) := (star F a).sigma fun B ↦ B.erase a
  have hP : #P = #(star F a) * 2 := by
    rw [card_sigma, sum_const_nat]
    intro B hB
    rw [card_erase_of_mem (mem_star.1 hB).2, h3 B (mem_star.1 hB).1]
  let E : Finset (Finset V) := P.image fun p ↦ p.1.erase p.2
  have hE2 : ∀ A ∈ E, #A = 2 := by
    intro A hA
    obtain ⟨⟨B, y⟩, hp, rfl⟩ := mem_image.1 hA
    obtain ⟨hB, hy⟩ := mem_sigma.1 hp
    rw [card_erase_of_mem (mem_of_mem_erase hy), h3 B (mem_star.1 hB).1]
  have hE : #E = #P := by
    refine card_image_of_injOn ?_
    rintro ⟨B, y⟩ hp ⟨B', y'⟩ hp' heq
    have hA := hE2 _ (mem_image_of_mem _ hp)
    obtain ⟨hB, hy⟩ := mem_sigma.1 (mem_coe.1 hp)
    obtain ⟨hB', hy'⟩ := mem_sigma.1 (mem_coe.1 hp')
    simp only at heq hB hB' hy hy' hA
    obtain rfl : B = B' := by
      by_contra hBB'
      have h₁ := h B (mem_star.1 hB).1 B' (mem_star.1 hB').1 hBB'
      have h₂ : B.erase y ⊆ B ∩ B' := subset_inter (erase_subset _ _) (heq ▸ erase_subset _ _)
      have h₃ := card_le_card h₂
      omega
    obtain rfl : y = y' := by
      by_contra hyy'
      have : y ∈ B.erase y' := mem_erase.2 ⟨hyy', mem_of_mem_erase hy⟩
      rw [← heq] at this
      exact (mem_erase.1 this).1 rfl
    rfl
  have hEF : Disjoint E (star F a) := by
    rw [Finset.disjoint_left]
    intro A hA hA'
    have h₁ := hE2 A hA
    have h₂ := h3 A (mem_star.1 hA').1
    omega
  have hEa : ∀ A ∈ E, A ∈ C ∧ a ∈ A := by
    intro A hA
    obtain ⟨⟨B, y⟩, hp, rfl⟩ := mem_image.1 hA
    obtain ⟨hB, hy⟩ := mem_sigma.1 hp
    exact ⟨hC (erase_subset _ _) (hF (mem_star.1 hB).1),
      mem_erase.2 ⟨(ne_of_mem_erase hy).symm, (mem_star.1 hB).2⟩⟩
  have hsub : E ∪ star F a ⊆ star C a := by
    refine union_subset (fun A hA ↦ mem_star.2 (hEa A hA)) fun B hB ↦ ?_
    exact mem_star.2 ⟨hF (mem_star.1 hB).1, (mem_star.1 hB).2⟩
  have hFle : #F ≤ #T * #(star F a) := by
    have : F ⊆ T.biUnion fun x ↦ star F x := by
      intro B hB
      obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI hT hB)
      exact mem_biUnion.2 ⟨x, hx, mem_star.2 ⟨hB, hx'⟩⟩
    exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ hmax)
  rw [h3 T hT] at hFle
  refine ⟨E ∪ star F a, hsub.trans (star_subset C a), (intersecting_star C a).mono
    (by exact_mod_cast hsub), ?_, ?_⟩
  · rw [card_union_of_disjoint hEF, hE, hP]
    omega
  · have hTa : T ∈ star F a := mem_star.2 ⟨hT, haT⟩
    obtain ⟨p, hp⟩ : P.Nonempty := by
      rw [← card_pos, hP]
      have := card_pos.2 ⟨T, hTa⟩
      omega
    have hA := mem_image_of_mem (fun p : Σ _ : Finset V, V ↦ p.1.erase p.2) hp
    exact ⟨_, mem_union_left _ hA, (hE2 _ hA).le⟩

/-- Lemma 3.1(3) of J. Olarte, F. Santos, J. Spreer, *Short proof of two cases of Chvátal's
conjecture*, arXiv:1804.03646: two vertices of the family that are not in a common triangle. -/
theorem hasReduction_of_not_edge (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C)
    (hI : (F : Set (Finset V)).Intersecting) (h3 : ∀ B ∈ F, #B = 3) {c v : V}
    {T S : Finset V} (hT : T ∈ F) (hcT : c ∈ T) (hS : S ∈ F) (hvS : v ∈ S)
    (h : ∀ B ∈ F, c ∈ B → v ∉ B) : HasReduction C F := by
  have hT2 : #(T.erase c) = 2 := by rw [card_erase_of_mem hcT, h3 T hT]
  obtain ⟨a, b, hab, hTab⟩ := card_eq_two.1 hT2
  have haT : a ∈ T := mem_of_mem_erase (hTab ▸ mem_insert_self a {b})
  have hbT : b ∈ T := mem_of_mem_erase (hTab ▸ mem_insert_of_mem (mem_singleton_self b))
  have hvT : v ∉ T := h T hT hcT
  have hva : v ≠ a := fun h ↦ hvT (h ▸ haT)
  have hvb : v ≠ b := fun h ↦ hvT (h ▸ hbT)
  have hv : ∀ B ∈ F, v ∈ B → a ∈ B ∨ b ∈ B := by
    intro B hB hvB
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI hB hT)
    have hxc : x ≠ c := fun hxc ↦ h B hB (hxc ▸ hx) hvB
    have hx'' : x ∈ T.erase c := mem_erase.2 ⟨hxc, hx'⟩
    rw [hTab, mem_insert, mem_singleton] at hx''
    rcases hx'' with rfl | rfl
    exacts [.inl hx, .inr hx]
  -- if one of the exchanges changes a set, then the larger one is a reduction
  have main : ∀ {a b : V}, v ≠ a → (∀ B ∈ F, v ∈ B → a ∈ B ∨ b ∈ B) →
      #(flipSet F b a v) ≤ #(flipSet F a b v) → (flipSet F a b v).Nonempty →
      HasReduction C F := by
    rintro a b hva hv hle ⟨B, hB⟩
    have h₁ := card_flip (F := F) (a := a) (b := b) (v := v)
    refine ⟨_, flip_subset hC hF, intersecting_flip hI hva hv, by omega, B.erase v,
      mem_union_right _ (mem_image_of_mem _ hB), ?_⟩
    rw [card_erase_of_mem (mem_flipSet.1 hB).2.2.1, h3 B (mem_flipSet.1 hB).1]
  by_cases hR : (flipSet F a b v).Nonempty ∨ (flipSet F b a v).Nonempty
  · rcases le_total #(flipSet F b a v) #(flipSet F a b v) with hle | hle
    · refine main hva hv hle (hR.elim id fun hR ↦ card_pos.1 ?_)
      exact (card_pos.2 hR).trans_le hle
    · refine main hvb (fun B hB h ↦ (hv B hB h).symm) hle (hR.elim (fun hR ↦ card_pos.1 ?_) id)
      exact (card_pos.2 hR).trans_le hle
  · simp only [not_or, not_nonempty_iff_eq_empty] at hR
    have her : ∀ B ∈ F, v ∈ B → B.erase v ∉ F := fun B hB hvB h ↦ by
      have h₁ := h3 _ h
      rw [card_erase_of_mem hvB, h3 B hB] at h₁
      omega
    have hall : ∀ B ∈ F, v ∈ B → a ∈ B ∧ b ∈ B := by
      intro B hB hvB
      by_contra hcon
      rcases hv B hB hvB with ha | hb
      · have : B ∈ flipSet F a b v :=
          mem_flipSet.2 ⟨hB, ha, hvB, fun hb ↦ hcon ⟨ha, hb⟩, her B hB hvB⟩
        simp [hR.1] at this
      · have : B ∈ flipSet F b a v :=
          mem_flipSet.2 ⟨hB, hb, hvB, fun ha ↦ hcon ⟨ha, hb⟩, her B hB hvB⟩
        simp [hR.2] at this
    -- the only triangle at `v` is `{a, b, v}`, and `{a, b}` meets all members of the family
    have hSe : S.erase v = {a, b} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_erase.2 ⟨hva.symm, (hall S hS hvS).1⟩
        · rw [mem_singleton.1 hx]
          exact mem_erase.2 ⟨hvb.symm, (hall S hS hvS).2⟩
      · rw [card_erase_of_mem hvS, h3 S hS, card_pair hab]
    refine hasReduction_of_forall_not_disjoint hF hI (A := {a, b})
      (hSe ▸ hC (erase_subset v S) (hF hS)) (card_pair hab).le (by simp) fun B hB ↦ ?_
    rw [Finset.not_disjoint_iff]
    by_cases hvB : v ∈ B
    · exact ⟨a, by simp, (hall B hB hvB).1⟩
    · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hI hS hB)
      exact ⟨x, hSe ▸ mem_erase.2 ⟨fun h ↦ hvB (h ▸ hx'), hx⟩, hx'⟩

/-- A family of triangles on six vertices without a triangle together with its complement has at
most 10 members. -/
theorem card_le_ten {U : Finset V} (hU : #U = 6) (hI : (F : Set (Finset V)).Intersecting)
    (h : F ⊆ powersetCard 3 U) : #F ≤ 10 := by
  have hinj : Set.InjOn (fun B ↦ U \ B) (F : Set (Finset V)) := by
    intro B hB B' hB' heq
    have h₁ := (mem_powersetCard.1 (h hB)).1
    have h₂ := (mem_powersetCard.1 (h hB')).1
    have : U \ (U \ B) = U \ (U \ B') := congrArg _ heq
    rwa [Finset.sdiff_sdiff_eq_self h₁, Finset.sdiff_sdiff_eq_self h₂] at this
  have hdis : Disjoint F (F.image fun B ↦ U \ B) := by
    rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨B', hB'', rfl⟩ := mem_image.1 hB'
    exact hI hB hB'' sdiff_disjoint
  have hsub : F ∪ F.image (fun B ↦ U \ B) ⊆ powersetCard 3 U := by
    refine union_subset h fun B hB ↦ ?_
    obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
    obtain ⟨h₁, h₂⟩ := mem_powersetCard.1 (h hB')
    refine mem_powersetCard.2 ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset h₁, hU, h₂]
  have := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injOn hinj, card_powersetCard, hU] at this
  have h20 : Nat.choose 6 3 = 20 := rfl
  omega

/-- An intersecting family of triangles has a reduction, or it has at most 10 members and some star
has at least 10. -/
theorem hasReduction_or_card_le_ten (hC : IsLowerSet (C : Set (Finset V))) (hF : F ⊆ C)
    (hI : (F : Set (Finset V)).Intersecting) (h3 : ∀ B ∈ F, #B = 3) (hne : F.Nonempty) :
    HasReduction C F ∨ ∃ c, {c} ∈ C ∧ #F ≤ 10 ∧ 10 ≤ #(star C c) := by
  by_contra! hcon
  obtain ⟨red, hcon⟩ := hcon
  have dang : ∀ T ∈ F, ∀ x ∈ T, 1 < #{B ∈ F | B ∩ T = {x}} := fun T hT x hx ↦ by
    by_contra! h
    exact red (hasReduction_of_card_dangling_le_one hC hF hI h3 hT hx h)
  have meet : ∀ {B B'}, B ∈ F → B' ∈ F → ∃ x ∈ B, x ∈ B' := fun hB hB' ↦
    Finset.not_disjoint_iff.1 (hI hB hB')
  -- two triangles `T` and `S` with a common edge
  obtain ⟨T, hT, S, hS, hTS, hcard⟩ : ∃ T ∈ F, ∃ S ∈ F, T ≠ S ∧ 1 < #(T ∩ S) := by
    by_contra! h
    exact red (hasReduction_of_card_inter_le_one hC hF hI h3 hne h)
  have hTS2 : #(T ∩ S) = 2 := by
    have h₁ : #(T ∩ S) < #T := by
      refine card_lt_card ⟨inter_subset_left, fun h ↦ hTS ?_⟩
      exact eq_of_subset_of_card_le (fun x hx ↦ mem_of_mem_inter_right (h hx))
        (by rw [h3 T hT, h3 S hS])
    rw [h3 T hT] at h₁
    omega
  obtain ⟨a, b, hab, hTSab⟩ := card_eq_two.1 hTS2
  have ha := mem_inter.1 (hTSab ▸ mem_insert_self a {b})
  have hb := mem_inter.1 (hTSab ▸ mem_insert_of_mem (mem_singleton_self b))
  obtain ⟨c, hc⟩ : ∃ c, T \ S = {c} := card_eq_one.1 (by
    have := card_sdiff_add_card_inter T S
    rw [h3 T hT] at this; omega)
  obtain ⟨x, hx⟩ : ∃ x, S \ T = {x} := card_eq_one.1 (by
    have := card_sdiff_add_card_inter S T
    rw [h3 S hS, inter_comm] at this; omega)
  have hcT : c ∈ T ∧ c ∉ S := mem_sdiff.1 (hc ▸ mem_singleton_self c)
  have hxS : x ∈ S ∧ x ∉ T := mem_sdiff.1 (hx ▸ mem_singleton_self x)
  have memT : ∀ y, y ∈ T → y = a ∨ y = b ∨ y = c := by
    intro y hy
    by_cases hyS : y ∈ S
    · have : y ∈ T ∩ S := mem_inter.2 ⟨hy, hyS⟩
      rw [hTSab, mem_insert, mem_singleton] at this
      tauto
    · have : y ∈ T \ S := mem_sdiff.2 ⟨hy, hyS⟩
      rw [hc, mem_singleton] at this
      tauto
  have hac : a ≠ c := fun h ↦ hcT.2 (h ▸ ha.2)
  have hbc : b ≠ c := fun h ↦ hcT.2 (h ▸ hb.2)
  have hcx : c ≠ x := fun h ↦ hxS.2 (h ▸ hcT.1)
  -- the triangles that meet `T` only in `c`
  have form : ∀ D ∈ F, D ∩ T = {c} → ∃ w, D = {c, x, w} ∧ w ∉ T ∧ w ≠ x := by
    intro D hD hDT
    have hcD : c ∈ D := (mem_inter.1 (hDT ▸ mem_singleton_self c)).1
    have hxD : x ∈ D := by
      obtain ⟨y, hyD, hyS⟩ := meet hD hS
      have hyT : y ∉ T := fun hyT ↦ by
        have : y ∈ D ∩ T := mem_inter.2 ⟨hyD, hyT⟩
        rw [hDT, mem_singleton] at this
        exact hcT.2 (this ▸ hyS)
      have : y ∈ S \ T := mem_sdiff.2 ⟨hyS, hyT⟩
      rw [hx, mem_singleton] at this
      exact this ▸ hyD
    obtain ⟨w, hw⟩ : ∃ w, (D.erase c).erase x = {w} := card_eq_one.1 (by
      rw [card_erase_of_mem (mem_erase.2 ⟨hcx.symm, hxD⟩), card_erase_of_mem hcD, h3 D hD])
    have hwD : w ∈ (D.erase c).erase x := hw ▸ mem_singleton_self w
    simp only [mem_erase] at hwD
    refine ⟨w, ?_, fun hwT ↦ hwD.2.1 ?_, hwD.1⟩
    · rw [← hw, insert_erase (mem_erase.2 ⟨hcx.symm, hxD⟩), insert_erase hcD]
    · rw [← mem_singleton, ← hDT]
      exact mem_inter.2 ⟨hwD.2.2, hwT⟩
  obtain ⟨D₁, hD₁, D₂, hD₂, hD₁₂⟩ := one_lt_card.1 (dang T hT c hcT.1)
  obtain ⟨hD₁, hD₁T⟩ := mem_filter.1 hD₁
  obtain ⟨hD₂, hD₂T⟩ := mem_filter.1 hD₂
  obtain ⟨y, hy, hyT, hyx⟩ := form D₁ hD₁ hD₁T
  obtain ⟨z, hz, hzT, hzx⟩ := form D₂ hD₂ hD₂T
  have hyz : y ≠ z := fun h ↦ hD₁₂ (by rw [hy, hz, h])
  have only : ∀ D ∈ F, D ∩ T = {c} → D = D₁ ∨ D = D₂ := by
    intro D hD hDT
    by_contra! hne
    obtain ⟨v, hv, hvT, hvx⟩ := form D hD hDT
    have hvy : v ≠ y := fun h ↦ hne.1 (by rw [hv, hy, h])
    have hvz : v ≠ z := fun h ↦ hne.2 (by rw [hv, hz, h])
    refine red (hasReduction_of_forall_not_disjoint hF hI (A := {c, x})
      (hC (by rw [hv]; intro u; simp only [mem_insert, mem_singleton]; tauto) (hF hD))
      card_le_two (by simp) fun B hB hdis ↦ ?_)
    have hcB : c ∉ B := Finset.disjoint_left.1 hdis (by simp)
    have hxB : x ∉ B := Finset.disjoint_left.1 hdis (by simp)
    have key : ∀ {E : Finset V} {w : V}, E ∈ F → E = {c, x, w} → w ∈ B := by
      intro E w hE hEw
      obtain ⟨u, hu, huB⟩ := meet hE hB
      rw [hEw] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [absurd huB hcB, absurd huB hxB, huB]
    have hsub : ({y, z, v} : Finset V) ⊆ B := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [key hD₁ hy, key hD₂ hz, key hD hv]
    have h3' : #({y, z, v} : Finset V) = 3 := card_eq_three.2
      ⟨y, z, v, hyz, hvy.symm, hvz.symm, rfl⟩
    have hB' := eq_of_subset_of_card_le hsub (by rw [h3 B hB, h3'])
    obtain ⟨u, hu, huT⟩ := meet hB hT
    rw [← hB'] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [hyT huT, hzT huT, hvT huT]
  -- `c` forms an edge with every vertex
  have edge : ∀ v, ∀ B ∈ F, v ∈ B → ∃ E ∈ F, c ∈ E ∧ v ∈ E := by
    intro v B hB hvB
    by_contra! h
    exact red (hasReduction_of_not_edge hC hF hI h3 hT hcT.1 hB hvB h)
  have hcD₁ : c ∈ D₁ := by simp [hy]
  have hxD₁ : x ∈ D₁ := by simp [hy]
  have hyD₁ : y ∈ D₁ := by simp [hy]
  have hxD₂ : x ∈ D₂ := by simp [hz]
  have hzD₂ : z ∈ D₂ := by simp [hz]
  have hcy : c ≠ y := fun h ↦ hyT (h ▸ hcT.1)
  have hcz : c ≠ z := fun h ↦ hzT (h ▸ hcT.1)
  -- there are no further vertices
  let U : Finset V := {c, a, b, x, y, z}
  have aux : ∀ p q v : V, p ∈ T → q ∈ T → p ≠ q → q ≠ c → v ∉ U → ∀ E ∈ F, c ∈ E → v ∈ E →
      p ∈ E → p ≠ c → False := by
    intro p q v hp hq hpq hqc hv E hE hcE hvE hpE hpc
    simp only [U, mem_insert, mem_singleton, not_or] at hv
    obtain ⟨hvc, hva, hvb, hvx, hvy, hvz⟩ := hv
    have hvT : v ∉ T := fun h ↦ by
      rcases memT v h with h | h | h
      exacts [hva h, hvb h, hvc h]
    have hvp : v ≠ p := fun h ↦ hvT (h ▸ hp)
    have hvq : v ≠ q := fun h ↦ hvT (h ▸ hq)
    have hE' : {c, v, p} = E := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [h3 E hE, card_eq_three.2 ⟨c, v, p, Ne.symm hvc, hpc.symm, hvp, rfl⟩]
    refine absurd (dang T hT q hq) (not_lt.2 ?_)
    refine (card_le_card (t := {({q, v, x} : Finset V)}) fun B hB ↦ ?_).trans (by simp)
    obtain ⟨hB, hBT⟩ := mem_filter.1 hB
    have hqB : q ∈ B := (mem_inter.1 (hBT ▸ mem_singleton_self q)).1
    have hBT' : ∀ u ∈ B, u ∈ T → u = q := fun u hu huT ↦ by
      rw [← mem_singleton, ← hBT]
      exact mem_inter.2 ⟨hu, huT⟩
    have hcB : c ∉ B := fun h ↦ hqc (hBT' c h hcT.1).symm
    have hpB : p ∉ B := fun h ↦ hpq (hBT' p h hp)
    have hvB : v ∈ B := by
      obtain ⟨u, hu, huB⟩ := meet hE hB
      rw [← hE'] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [absurd huB hcB, huB, absurd huB hpB]
    have hqx : q ≠ x := fun h ↦ hxS.2 (h ▸ hq)
    have hxB : x ∈ B := by
      by_contra hxB
      have hyB : y ∈ B := by
        obtain ⟨u, hu, huB⟩ := meet hD₁ hB
        rw [hy] at hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [absurd huB hcB, absurd huB hxB, huB]
      have hzB : z ∈ B := by
        obtain ⟨u, hu, huB⟩ := meet hD₂ hB
        rw [hz] at hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [absurd huB hcB, absurd huB hxB, huB]
      have hsub : ({q, v, y, z} : Finset V) ⊆ B := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have hqy : q ≠ y := fun h ↦ hyT (h ▸ hq)
      have hqz : q ≠ z := fun h ↦ hzT (h ▸ hq)
      have h₁ := card_le_card hsub
      rw [h3 B hB, card_insert_of_notMem (by simp [hvq.symm, hqy, hqz]),
        card_insert_of_notMem (by simp [hvy, hvz]), card_pair hyz] at h₁
      omega
    rw [mem_singleton]
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [h3 B hB, card_eq_three.2 ⟨q, v, x, hvq.symm, hqx, hvx, rfl⟩]
  have hFU : F ⊆ powersetCard 3 U := by
    intro B hB
    refine mem_powersetCard.2 ⟨fun v hvB ↦ ?_, h3 B hB⟩
    by_contra hv
    obtain ⟨E, hE, hcE, hvE⟩ := edge v B hB hvB
    have hET : E ∩ T ≠ {c} := by
      intro h
      simp only [U, mem_insert, mem_singleton, not_or] at hv
      rcases only E hE h with rfl | rfl
      · rw [hy] at hvE
        simp only [mem_insert, mem_singleton] at hvE
        tauto
      · rw [hz] at hvE
        simp only [mem_insert, mem_singleton] at hvE
        tauto
    obtain ⟨p, hpE, hpT, hpc⟩ : ∃ p ∈ E, p ∈ T ∧ p ≠ c := by
      by_contra! h
      refine hET (eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨hcE, hcT.1⟩, fun p hp ↦ ?_⟩)
      exact h p (mem_inter.1 hp).1 (mem_inter.1 hp).2
    rcases memT p hpT with rfl | rfl | rfl
    · exact aux p b v hpT hb.1 hab hbc hv E hE hcE hvE hpE hpc
    · exact aux p a v hpT ha.1 hab.symm hac hv E hE hcE hvE hpE hpc
    · exact hpc rfl
  have hUc : #(U.erase c) = 5 := by
    have hU' : U.erase c = {a, b, x, y, z} := by
      refine erase_insert ?_
      simp [hac.symm, hbc.symm, hcx, hcy, hcz]
    have hax : a ≠ x := fun h ↦ hxS.2 (h ▸ ha.1)
    have hay : a ≠ y := fun h ↦ hyT (h ▸ ha.1)
    have haz : a ≠ z := fun h ↦ hzT (h ▸ ha.1)
    have hbx : b ≠ x := fun h ↦ hxS.2 (h ▸ hb.1)
    have hby : b ≠ y := fun h ↦ hyT (h ▸ hb.1)
    have hbz : b ≠ z := fun h ↦ hzT (h ▸ hb.1)
    rw [hU', card_insert_of_notMem (by simp [hab, hax, hay, haz]),
      card_insert_of_notMem (by simp [hbx, hby, hbz]),
      card_insert_of_notMem (by simp [hyx.symm, hzx.symm]), card_pair hyz]
  have hU : #U = 6 := by
    rw [card_erase_of_mem (by simp [U])] at hUc
    omega
  -- the star of `c` has at least 10 members
  refine absurd (hcon c (hC (by simpa using hcT.1 : ({c} : Finset V) ≤ T) (hF hT))
    (card_le_ten hU hI hFU)) (not_lt.2 ?_)
  obtain ⟨D₃, hD₃, hD₃T⟩ := exists_mem_ne (dang D₁ hD₁ c hcD₁) T
  obtain ⟨hD₃, hD₃D⟩ := mem_filter.1 hD₃
  have hcD₃ : c ∈ D₃ := (mem_inter.1 (hD₃D ▸ mem_singleton_self c)).1
  let A₃ : Finset (Finset V) := {T, D₁, D₂, D₃}
  let A₂ : Finset (Finset V) := (U.erase c).image fun w ↦ {c, w}
  have hA₃ : #A₃ = 4 := by
    have h₁ : T ≠ D₁ := fun h ↦ hxS.2 (h ▸ hxD₁)
    have h₂ : T ≠ D₂ := fun h ↦ hxS.2 (h ▸ hxD₂)
    have hxD₃ : x ∉ D₃ := fun h ↦ hcx (by
      rw [eq_comm, ← mem_singleton, ← hD₃D]
      exact mem_inter.2 ⟨h, hxD₁⟩)
    have h₃ : D₁ ≠ D₃ := fun h ↦ hxD₃ (h ▸ hxD₁)
    have h₄ : D₂ ≠ D₃ := fun h ↦ hxD₃ (h ▸ hxD₂)
    rw [card_insert_of_notMem (by simp [h₁, h₂, hD₃T.symm]),
      card_insert_of_notMem (by simp [hD₁₂, h₃]), card_pair h₄]
  have hA₂ : #A₂ = 5 := by
    rw [card_image_of_injOn, hUc]
    intro w hw w' hw' h
    have h₁ : w ∈ ({c, w'} : Finset V) := by
      rw [← show ({c, w} : Finset V) = {c, w'} from h]; simp
    exact (mem_insert.1 h₁).elim (fun h ↦ absurd h (ne_of_mem_erase hw)) mem_singleton.1
  have hA₃' : ∀ A ∈ A₃, #A = 3 ∧ A ∈ star C c := by
    intro A hA
    simp only [A₃, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨h3 _ hT, mem_star.2 ⟨hF hT, hcT.1⟩⟩
    · exact ⟨h3 _ hD₁, mem_star.2 ⟨hF hD₁, hcD₁⟩⟩
    · exact ⟨h3 _ hD₂, mem_star.2 ⟨hF hD₂, by simp [hz]⟩⟩
    · exact ⟨h3 _ hD₃, mem_star.2 ⟨hF hD₃, hcD₃⟩⟩
  have hA₂' : ∀ A ∈ A₂, #A = 2 ∧ A ∈ star C c := by
    intro A hA
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hA
    obtain ⟨hwc, hw⟩ := mem_erase.1 hw
    refine ⟨card_pair hwc.symm, mem_star.2 ⟨?_, mem_insert_self _ _⟩⟩
    obtain ⟨B, hB, hwB⟩ : ∃ B ∈ F, w ∈ B := by
      simp only [U, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨T, hT, hcT.1⟩, ⟨T, hT, ha.1⟩, ⟨T, hT, hb.1⟩, ⟨S, hS, hxS.1⟩, ⟨D₁, hD₁, hyD₁⟩,
        ⟨D₂, hD₂, hzD₂⟩]
    obtain ⟨E, hE, hcE, hwE⟩ := edge w B hB hwB
    exact hC (insert_subset hcE (singleton_subset_iff.2 hwE) : ({c, w} : Finset V) ≤ E) (hF hE)
  have hdis : Disjoint A₃ A₂ := Finset.disjoint_left.2 fun A h₁ h₂ ↦ by
    have := (hA₃' A h₁).1
    have := (hA₂' A h₂).1
    omega
  have hnot : {c} ∉ A₃ ∪ A₂ := fun h ↦ by
    rcases mem_union.1 h with h | h
    · have := (hA₃' _ h).1
      simp at this
    · have := (hA₂' _ h).1
      simp at this
  have hsub : insert {c} (A₃ ∪ A₂) ⊆ star C c := by
    refine insert_subset (mem_star.2 ⟨?_, by simp⟩) (union_subset (fun A hA ↦ (hA₃' A hA).2)
      fun A hA ↦ (hA₂' A hA).2)
    exact hC (by simpa using hcT.1 : ({c} : Finset V) ≤ T) (hF hT)
  have := card_le_card hsub
  rwa [card_insert_of_notMem hnot, card_union_of_disjoint hdis, hA₃, hA₂] at this

/-- **The theorem of Sterboul**: Chvátal's conjecture holds for an intersecting family whose members
have at most three elements. Theorem 1.3 of J. Olarte, F. Santos, J. Spreer, *Short proof of two
cases of Chvátal's conjecture*, arXiv:1804.03646. The hypothesis that the family is not empty is
only used for the existence of a vertex `a` of the downset. -/
theorem exists_card_le_card_star_of_card_le_three (hC : IsLowerSet (C : Set (Finset V)))
    (hF : F ⊆ C) (hI : (F : Set (Finset V)).Intersecting) (h3 : ∀ B ∈ F, #B ≤ 3)
    (hne : F.Nonempty) : ∃ a, {a} ∈ C ∧ #F ≤ #(star C a) := by
  by_cases h : ∃ A ∈ F, #A ≤ 2
  · obtain ⟨A, hA, hA2⟩ := h
    exact exists_card_le_card_star_of_card_le_two hC hF hI hA hA2
  · push Not at h
    rcases hasReduction_or_card_le_ten hC hF hI
      (fun B hB ↦ le_antisymm (h3 B hB) (h B hB)) hne with h | ⟨c, hc, h₁, h₂⟩
    · exact h.exists_card_le_card_star hC
    · exact ⟨c, hc, h₁.trans h₂⟩

end TopComb.ChvatalConjecture
