module

public import TopComb.SubwordComplexes.BallsAndSpheres

/-!
# The first reduced subword for an element

Let `S` be a set of positions such that the word `subword q S` is reduced, and let `u` be below its
product in the Bruhat order. Among the sets `T ⊆ S` that give reduced words for `u`, one is
distinguished: the letters at the positions of `S \ T` can be removed in increasing order such that
all words that occur are reduced. This is the basis of the lexicographic shelling of Bruhat
intervals by A. Björner and M. Wachs.

* `TopComb.SubwordComplex.IsIncreasing cs q S T`: for every `p ∈ S \ T` the word of
  `T ∪ {x ∈ S | p ≤ x}` is reduced. These are the words that occur before the removal of `p`.
* `TopComb.SubwordComplex.exists_isIncreasing`: existence.
* `TopComb.SubwordComplex.IsIncreasing.not_bruhatLE`: if `T` arises from `S` by increasing
  removals, all after the position `p`, then the product of `T` is not below that of a subword of
  `S` without `p`.
* `TopComb.SubwordComplex.exists_lt_of_gt`: if two letters of a reduced word can be removed in
  decreasing order, then the same element is obtained by the removal of two letters in increasing
  order, the first of which is earlier.

## References

* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
-/

@[expose] public section

open Finset CoxeterSystem

namespace TopComb.SubwordComplex

variable {ι B W : Type*} [LinearOrder ι] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {q : ι → B} {S T : Finset ι} {a m p : ι} {u w : W}

/-- A word is reduced if a word that arises from it by a last letter is reduced. -/
theorem isReduced_of_insert_max (h : ∀ x ∈ S, x < a) (hr : cs.IsReduced (subword q (insert a S))) :
    cs.IsReduced (subword q S) := by
  rw [subword_insert_max h] at hr
  simpa using hr.take (subword q S).length

/-- A word is reduced if a word that arises from it by a first letter is reduced. -/
theorem isReduced_of_insert_min (h : ∀ x ∈ S, a < x) (hr : cs.IsReduced (subword q (insert a S))) :
    cs.IsReduced (subword q S) := by
  rw [subword_insert_min h] at hr
  simpa using hr.drop 1

/-- The last letter of a reduced word is a right descent. -/
theorem isRightDescent_of_insert_max (h : ∀ x ∈ S, x < a)
    (hr : cs.IsReduced (subword q (insert a S))) :
    cs.IsRightDescent (cs.wordProd (subword q (insert a S))) (q a) := by
  have h₁ := card_eq_length hr
  have h₂ := card_eq_length (isReduced_of_insert_max h hr)
  rw [card_insert_of_notMem fun ha => (h a ha).false] at h₁
  rw [cs.isRightDescent_iff, ← h₁]
  rw [subword_insert_max h, cs.wordProd_append, cs.wordProd_singleton,
    cs.simple_mul_simple_cancel_right, h₂]

variable (cs q) in
/-- The set `T` arises from `S` by the removal of the elements of `S \ T` **in increasing order**,
such that the words that occur before each of the removals are reduced. -/
def IsIncreasing (S T : Finset ι) : Prop :=
  ∀ p ∈ S, p ∉ T → cs.IsReduced (subword q (T ∪ S.filter (p ≤ ·)))

/-- **Increasing removals.** Let the reduced word of `T` arise from the word of `S` by increasing
removals of letters that come after `p ∈ S`. Then the product of `T` is not below the Demazure
product of the word without the letter at `p`. -/
theorem IsIncreasing.not_bruhatLE (h : IsIncreasing cs q S T) (hTS : T ⊆ S)
    (hT : cs.IsReduced (subword q T)) (hp : p ∈ S) (hlt : ∀ x ∈ S, x ∉ T → p < x) :
    ¬cs.BruhatLE (cs.wordProd (subword q T)) (cs.demazureProd (subword q (S.erase p))) := by
  induction S using Finset.induction_on_max generalizing T with
  | empty => simp at hp
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => (hm m h).false
    by_cases hpm : p = m
    · obtain rfl : T = insert m S := Subset.antisymm hTS fun x hx => by_contra fun hxT =>
        (hlt x hx hxT).not_ge (hpm ▸ (mem_insert.1 hx).elim le_of_eq fun h => (hm x h).le)
      intro h'
      have h₁ := h'.length_le.trans (cs.length_demazureProd_le _)
      rw [← card_eq_length hT, length_subword, card_erase_of_mem hp] at h₁
      have := card_pos.2 ⟨p, hp⟩
      omega
    have hpS : p ∈ S := (mem_insert.1 hp).resolve_left hpm
    rw [erase_insert_of_ne (Ne.symm hpm),
      subword_insert_max fun x hx => hm x (mem_of_mem_erase hx)]
    have hfilter (y : ι) (hy : y ∈ S) :
        (insert m S).filter (y ≤ ·) = insert m (S.filter (y ≤ ·)) := by
      rw [filter_insert, ite_eq_left (hm y hy).le]
    by_cases hmT : m ∈ T
    · obtain ⟨T, hmT', rfl⟩ : ∃ T', m ∉ T' ∧ insert m T' = T :=
        ⟨T.erase m, notMem_erase _ _, insert_erase hmT⟩
      have hTS' : T ⊆ S := (insert_subset_insert_iff hmT').1 hTS
      have hmT : ∀ x ∈ T, x < m := fun x hx => hm x (hTS' hx)
      rw [bruhatLE_demazureProd_concat_iff_of_isRightDescent (isRightDescent_of_insert_max hmT hT),
        subword_insert_max hmT, cs.wordProd_append, cs.wordProd_singleton,
        cs.simple_mul_simple_cancel_right]
      refine ih (fun y hy hyT => ?_) hTS' (isReduced_of_insert_max hmT hT) hpS fun x hx hxT =>
        hlt x (mem_insert_of_mem hx) fun h =>
          (mem_insert.1 h).elim (fun h => hmS (h ▸ hx)) hxT
      have h₁ := h y (mem_insert_of_mem hy) fun h =>
        (mem_insert.1 h).elim (fun h => hmS (h ▸ hy)) hyT
      rw [hfilter y hy, ← insert_union_distrib] at h₁
      exact isReduced_of_insert_max (fun x hx => (mem_union.1 hx).elim (hmT x)
        fun h => hm x (mem_filter.1 h).1) h₁
    · have hTS' : T ⊆ S := (subset_insert_iff_of_notMem hmT).1 hTS
      have hd : ¬cs.IsRightDescent (cs.wordProd (subword q T)) (q m) := by
        have h₁ := h m (mem_insert_self _ _) hmT
        have h₂ : T ∪ (insert m S).filter (m ≤ ·) = insert m T := by
          rw [filter_insert, ite_eq_left le_rfl, filter_eq_empty_iff.2 fun x hx =>
            (hm x hx).not_ge, union_comm, insert_union, empty_union]
        rw [h₂] at h₁
        have h₃ := isRightDescent_of_insert_max (fun x hx => hm x (hTS' hx)) h₁
        rw [subword_insert_max fun x hx => hm x (hTS' hx), cs.wordProd_append,
          cs.wordProd_singleton] at h₃
        rwa [cs.isRightDescent_iff_not_isRightDescent_mul, cs.simple_mul_simple_cancel_right] at h₃
      rw [bruhatLE_demazureProd_concat_iff_of_not_isRightDescent hd]
      refine ih (fun y hy hyT => ?_) hTS' hT hpS fun x hx => hlt x (mem_insert_of_mem hx)
      have h₁ := h y (mem_insert_of_mem hy) hyT
      rw [hfilter y hy, union_insert] at h₁
      exact isReduced_of_insert_max (fun x hx => (mem_union.1 hx).elim (fun h => hm x (hTS' h))
        fun h => hm x (mem_filter.1 h).1) h₁

/-- **Existence of increasing removals.** Every element below the product of a reduced word in the
Bruhat order is obtained by increasing removals of letters. -/
theorem exists_isIncreasing (hS : cs.IsReduced (subword q S))
    (hu : cs.BruhatLE u (cs.wordProd (subword q S))) :
    ∃ T ⊆ S, cs.IsReduced (subword q T) ∧ cs.wordProd (subword q T) = u ∧
      IsIncreasing cs q S T := by
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hS] at hu
  induction S using Finset.induction_on_min generalizing u with
  | empty =>
    obtain ⟨T, hT, hr, h⟩ := exists_isReduced_subword_eq hu
    exact ⟨T, hT, hr, h, fun p hp => absurd hp (notMem_empty p)⟩
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => (hm m h).false
    have hr := isReduced_of_insert_min hm hS
    have hfilter (y : ι) (hy : y ∈ S) :
        (insert m S).filter (y ≤ ·) = S.filter (y ≤ ·) := by
      rw [filter_insert, ite_eq_right (hm y hy).not_ge]
    by_cases hu' : cs.BruhatLE u (cs.demazureProd (subword q S))
    · obtain ⟨T, hT, hr', h, hi⟩ := ih hr hu'
      refine ⟨T, hT.trans (subset_insert _ _), hr', h, fun p hp hpT => ?_⟩
      rcases mem_insert.1 hp with rfl | hp
      · have : T ∪ (insert p S).filter (p ≤ ·) = insert p S := by
          rw [filter_eq_self.2 fun x hx => (mem_insert.1 hx).elim (fun h => h ▸ le_rfl)
            fun h => (hm x h).le]
          exact union_eq_right.2 (hT.trans (subset_insert _ _))
        rwa [this]
      · rw [hfilter p hp]
        exact hi p hp hpT
    · rw [subword_insert_min hm] at hu
      have hd : cs.IsLeftDescent u (q m) := by_contra fun hd =>
        hu' ((bruhatLE_demazureProd_cons_iff_of_not_isLeftDescent hd).1 hu)
      obtain ⟨T, hT, hr', h, hi⟩ :=
        ih hr ((bruhatLE_demazureProd_cons_iff_of_isLeftDescent hd).1 hu)
      have hmT : ∀ x ∈ T, m < x := fun x hx => hm x (hT hx)
      -- the first letter can be added to the words between `T` and `S`
      have key : ∀ A ⊆ S, T ⊆ A → cs.IsReduced (subword q A) →
          cs.IsReduced (subword q (insert m A)) := fun A hA hTA hA' => by
        rw [subword_insert_min fun x hx => hm x (hA hx)]
        refine cs.isReduced_cons_of_not_isLeftDescent (fun hd' => hu' ?_) hA' rfl
        have h₁ : cs.BruhatLE (cs.simple (q m) * u) (cs.wordProd (subword q A)) := by
          rw [← h, ← cs.demazureProd_eq_wordProd_of_isReduced hA']
          exact bruhatLE_demazureProd_subword_iff.2 ⟨T, hTA, rfl⟩
        have h₂ := h₁.simple_mul_of_isLeftDescent (q m) hd'
        rw [cs.simple_mul_simple_cancel_left,
          ← cs.demazureProd_eq_wordProd_of_isReduced hA'] at h₂
        exact h₂.trans (bruhatLE_demazureProd_subword_of_subset hA)
      refine ⟨insert m T, insert_subset_insert m hT, key T hT Subset.rfl hr', ?_, ?_⟩
      · rw [subword_insert_min hmT, cs.wordProd_cons, h, cs.simple_mul_simple_cancel_left]
      · intro p hp hpT
        rw [mem_insert, not_or] at hpT
        have hpS := (mem_insert.1 hp).resolve_left hpT.1
        rw [hfilter p hpS, insert_union]
        exact key _ (union_subset hT (filter_subset _ _)) subset_union_left (hi p hpS hpT.2)

/-- **Decreasing removals can be replaced.** Let `S` be a reduced word from which first the letter
at `p` and then the letter at `a < p` can be removed, such that the words that arise are reduced.
Then there are positions `b < c` with `b < p` such that the removal of the letter at `b` and then of the
letter at `c` gives reduced words, the last of which has the same product. -/
theorem exists_lt_of_gt (hS : cs.IsReduced (subword q S)) (hp : p ∈ S) (ha : a ∈ S) (hap : a < p)
    (h₁ : cs.IsReduced (subword q (S.erase p)))
    (h₂ : cs.IsReduced (subword q ((S.erase p).erase a))) :
    ∃ b ∈ S, ∃ c ∈ S.erase b, b < p ∧ cs.IsReduced (subword q (S.erase b)) ∧
      cs.IsReduced (subword q ((S.erase b).erase c)) ∧
      cs.wordProd (subword q ((S.erase b).erase c)) =
        cs.wordProd (subword q ((S.erase p).erase a)) := by
  have ha' : a ∈ S.erase p := mem_erase.2 ⟨hap.ne, ha⟩
  have hu : cs.BruhatLE (cs.wordProd (subword q ((S.erase p).erase a)))
      (cs.demazureProd (subword q (S.erase p))) :=
    bruhatLE_demazureProd_subword_iff.2 ⟨_, erase_subset _ _, rfl⟩
  obtain ⟨T, hTS, hT, h, hi⟩ := exists_isIncreasing hS (u := cs.wordProd
    (subword q ((S.erase p).erase a))) (by
      rw [← cs.demazureProd_eq_wordProd_of_isReduced hS]
      exact hu.trans (bruhatLE_demazureProd_subword_of_subset (erase_subset _ _)))
  have hc : (S \ T).card = 2 := by
    have e₁ := card_eq_length hT
    have e₂ := card_eq_length h₂
    have e₃ := card_erase_add_one hp
    have e₄ := card_erase_add_one ha'
    have e₅ := card_sdiff_add_card_eq_card hTS
    rw [h] at e₁
    omega
  obtain ⟨b, c, hbc, hST⟩ : ∃ b c, b < c ∧ S \ T = {b, c} := by
    obtain ⟨x, y, hxy, h⟩ := card_eq_two.1 hc
    rcases hxy.lt_or_gt with h' | h'
    · exact ⟨x, y, h', h⟩
    · exact ⟨y, x, h', h.trans (pair_comm x y)⟩
  have hb : b ∈ S \ T := hST ▸ mem_insert_self _ _
  have hc : c ∈ S \ T := hST ▸ mem_insert_of_mem (mem_singleton_self c)
  obtain ⟨hbS, hbT⟩ := mem_sdiff.1 hb
  obtain ⟨hcS, hcT⟩ := mem_sdiff.1 hc
  have hT' : (S.erase b).erase c = T := by
    rw [← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase, sdiff_sdiff_left]
    change S \ ({b} ∪ {c}) = T
    rw [← insert_eq, ← hST, Finset.sdiff_sdiff_eq_self hTS]
  have hSb : cs.IsReduced (subword q (S.erase b)) := by
    convert hi c hcS hcT using 2
    ext x
    have hx : x ∈ S \ T ↔ x = b ∨ x = c := by rw [hST, mem_insert, mem_singleton]
    rw [mem_sdiff] at hx
    rw [mem_erase, mem_union, mem_filter]
    constructor
    · rintro ⟨h₃, h₄⟩
      by_cases h₅ : x ∈ T
      · exact Or.inl h₅
      · exact Or.inr ⟨h₄, ((hx.1 ⟨h₄, h₅⟩).resolve_left h₃).ge⟩
    · rintro (h₃ | ⟨h₃, h₄⟩)
      · exact ⟨fun h => hbT (h ▸ h₃), hTS h₃⟩
      · exact ⟨fun h => (h ▸ h₄).not_gt hbc, h₃⟩
  refine ⟨b, hbS, c, mem_erase.2 ⟨hbc.ne', hcS⟩, ?_, hSb, hT'.symm ▸ hT, by rw [hT', h]⟩
  by_contra hbp
  rcases (not_lt.1 hbp).lt_or_eq with h₃ | rfl
  · refine hi.not_bruhatLE hTS hT hp (fun x hx hxT => ?_) (h ▸ hu)
    have : x ∈ ({b, c} : Finset ι) := hST ▸ mem_sdiff.2 ⟨hx, hxT⟩
    rcases mem_insert.1 this with rfl | h₄
    · exact h₃
    · exact h₃.trans (mem_singleton.1 h₄ ▸ hbc)
  · refine (hap.trans hbc).ne (eq_of_wordProd_erase_eq h₁ ha' (mem_erase.2 ⟨hbc.ne', hcS⟩) h₂ ?_)
    rw [hT', h]

end TopComb.SubwordComplex
