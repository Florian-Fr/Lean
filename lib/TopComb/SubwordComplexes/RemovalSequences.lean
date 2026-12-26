module

public import TopComb.SubwordComplexes.IncreasingSubwords
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Defs.LinearOrder

/-!
# Removal sequences of a reduced word

Let `S` be a set of positions such that `subword q S` is a reduced word for `v`, and let `u ≤ v` in
the Bruhat order. A maximal chain from `v` down to `u` is described by a sequence of positions: in
every step one letter is removed from the word, such that the remaining words are reduced. This is
the labeling of A. Björner and M. Wachs of the maximal chains of a Bruhat interval.

* `TopComb.SubwordComplex.IsRemoval cs q u S l`: `l` is such a sequence of positions.
* `TopComb.SubwordComplex.removalChain cs q S l`: the elements of the chain, without `v`.
* `TopComb.SubwordComplex.IsRemoval.eq_of_removalChain_subset`: a sequence is determined by its
  chain.
* `TopComb.SubwordComplex.exists_isRemoval`: every finite chain in the interval is contained in the
  chain of a removal sequence.
* `TopComb.SubwordComplex.IsRemoval.exists_exchange`: **the exchange property** for the
  lexicographic order: if `a < b`, then the chain of `b` has an element `x` that is not in the chain
  of `a` and can be exchanged such that the sequence becomes smaller.

## References

* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
-/

@[expose] public section

open Finset CoxeterSystem

namespace TopComb.SubwordComplex

variable {ι B W : Type*} [LinearOrder ι] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (q : ι → B)

/-- `l` is a sequence of positions of letters that can be removed one after the other from the word
of `S`, such that all remaining words are reduced and the last one has the product `u`. -/
def IsRemoval (u : W) : Finset ι → List ι → Prop
  | S, [] => cs.wordProd (subword q S) = u
  | S, p :: l => p ∈ S ∧ cs.IsReduced (subword q (S.erase p)) ∧ IsRemoval u (S.erase p) l

/-- The products of the words that arise from the word of `S` by the removal of the letters at the
positions in the list, one after the other. -/
def removalChain : Finset ι → List ι → List W
  | _, [] => []
  | S, p :: l => cs.wordProd (subword q (S.erase p)) :: removalChain (S.erase p) l

variable {cs q} {S T : Finset ι} {u v x : W} {p s t : ι} {a b l l₁ l₂ : List ι}

@[simp] theorem isRemoval_nil : IsRemoval cs q u S [] ↔ cs.wordProd (subword q S) = u := Iff.rfl

@[simp] theorem isRemoval_cons : IsRemoval cs q u S (p :: l) ↔
    p ∈ S ∧ cs.IsReduced (subword q (S.erase p)) ∧ IsRemoval cs q u (S.erase p) l := Iff.rfl

@[simp] theorem removalChain_nil : removalChain cs q S [] = [] := rfl

@[simp] theorem removalChain_cons : removalChain cs q S (p :: l) =
    cs.wordProd (subword q (S.erase p)) :: removalChain cs q (S.erase p) l := rfl

/-- The product of a part of a word is below the product of the word, if the word is reduced. -/
theorem bruhatLE_of_subset (hS : cs.IsReduced (subword q S)) (h : T ⊆ S) :
    cs.BruhatLE (cs.wordProd (subword q T)) (cs.wordProd (subword q S)) := by
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hS]
  exact bruhatLE_demazureProd_subword_iff.2 ⟨T, h, rfl⟩

namespace IsRemoval

/-- The number of the removed letters. -/
theorem length_add_eq (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l) :
    l.length + cs.length u = S.card := by
  induction l generalizing S with
  | nil => rw [← isRemoval_nil.1 h, ← card_eq_length hS, List.length_nil, zero_add]
  | cons p l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := isRemoval_cons.1 h
    have := ih h₂ h₃
    have := card_erase_add_one h₁
    rw [List.length_cons]
    omega

theorem bruhatLE (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l) :
    cs.BruhatLE u (cs.wordProd (subword q S)) := by
  induction l generalizing S with
  | nil => exact isRemoval_nil.1 h ▸ cs.bruhatLE_refl _
  | cons p l ih =>
    obtain ⟨-, h₂, h₃⟩ := isRemoval_cons.1 h
    exact (ih h₂ h₃).trans (bruhatLE_of_subset hS (erase_subset _ _))

/-- The elements of the chain are between `u` and the product of the word. -/
theorem of_mem_removalChain (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l)
    (hx : x ∈ removalChain cs q S l) : cs.BruhatLE u x ∧
      cs.BruhatLE x (cs.wordProd (subword q S)) ∧ cs.length x < S.card := by
  induction l generalizing S with
  | nil => simp at hx
  | cons p l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := isRemoval_cons.1 h
    have h₄ := card_erase_add_one h₁
    have h₅ := card_eq_length h₂
    have h₆ := bruhatLE_of_subset hS (erase_subset p S)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h₃.bruhatLE h₂, h₆, by omega⟩
    · obtain ⟨h₇, h₈, h₉⟩ := ih h₂ h₃ hx
      exact ⟨h₇, h₈.trans h₆, by omega⟩

/-- The elements of the chain are comparable. -/
theorem bruhatLE_or_bruhatLE (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l)
    (hv : v ∈ removalChain cs q S l) (hx : x ∈ removalChain cs q S l) :
    cs.BruhatLE v x ∨ cs.BruhatLE x v := by
  induction l generalizing S with
  | nil => simp at hx
  | cons p l ih =>
    obtain ⟨-, h₂, h₃⟩ := isRemoval_cons.1 h
    rcases List.mem_cons.1 hv with rfl | hv <;> rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl (cs.bruhatLE_refl _)
    · exact Or.inr (h₃.of_mem_removalChain h₂ hx).2.1
    · exact Or.inl (h₃.of_mem_removalChain h₂ hv).2.1
    · exact ih h₂ h₃ hv hx

/-- The positions in the sequence are different elements of `S`. -/
theorem nodup_and_subset (h : IsRemoval cs q u S l) : l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  induction l generalizing S with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h₁, -, h₃⟩ := isRemoval_cons.1 h
    obtain ⟨h₄, h₅⟩ := ih h₃
    refine ⟨List.nodup_cons.2 ⟨fun hp => ?_, h₄⟩, fun x hx => ?_⟩
    · exact notMem_erase p S (h₅ p hp)
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [h₁, mem_of_mem_erase (h₅ x hx)]

end IsRemoval

theorem erase_sdiff_toFinset : S.erase p \ l.toFinset = S \ (p :: l).toFinset := by
  rw [List.toFinset_cons, ← sdiff_singleton_eq_erase, sdiff_sdiff_left, insert_eq]

/-- A removal sequence of `S` can be cut into two sequences. -/
theorem isRemoval_append : IsRemoval cs q u S (l₁ ++ l₂) ↔
    IsRemoval cs q (cs.wordProd (subword q (S \ l₁.toFinset))) S l₁ ∧
      IsRemoval cs q u (S \ l₁.toFinset) l₂ := by
  induction l₁ generalizing S with
  | nil => simp
  | cons p l ih =>
    rw [List.cons_append, isRemoval_cons, ih, isRemoval_cons, erase_sdiff_toFinset]
    tauto

theorem removalChain_append : removalChain cs q S (l₁ ++ l₂) =
    removalChain cs q S l₁ ++ removalChain cs q (S \ l₁.toFinset) l₂ := by
  induction l₁ generalizing S with
  | nil => simp
  | cons p l ih =>
    rw [List.cons_append, removalChain_cons, ih, removalChain_cons, erase_sdiff_toFinset,
      List.cons_append]

/-- The word that is left at the end is reduced. -/
theorem IsRemoval.isReduced (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l) :
    cs.IsReduced (subword q (S \ l.toFinset)) := by
  induction l generalizing S with
  | nil => simpa using hS
  | cons p l ih =>
    obtain ⟨-, h₂, h₃⟩ := isRemoval_cons.1 h
    rw [← erase_sdiff_toFinset]
    exact ih h₂ h₃

/-- Increasing removal sequences. -/
theorem IsRemoval.isIncreasing (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l)
    (hl : l.Pairwise (· < ·)) : IsIncreasing cs q S (S \ l.toFinset) := by
  induction l generalizing S with
  | nil =>
    intro x hx hx'
    simp [hx] at hx'
  | cons p l ih =>
    obtain ⟨-, h₂, h₃⟩ := isRemoval_cons.1 h
    obtain ⟨hp, hl⟩ := List.pairwise_cons.1 hl
    intro x hx hx'
    have hxl : x ∈ p :: l := by simpa [hx, or_iff_not_imp_left] using hx'
    rw [← erase_sdiff_toFinset] at hx' ⊢
    rcases List.mem_cons.1 hxl with rfl | hxl
    · convert hS using 2
      ext y
      simp only [mem_union, mem_sdiff, mem_erase, List.mem_toFinset, mem_filter]
      constructor
      · rintro (h | h)
        exacts [h.1.2, h.1]
      · intro hy
        by_cases h : x ≤ y
        · exact Or.inr ⟨hy, h⟩
        · exact Or.inl ⟨⟨fun e => h e.ge, hy⟩, fun hyl => h (hp y hyl).le⟩
    · have hpx := hp x hxl
      have h₄ := ih h₂ h₃ hl x (mem_erase.2 ⟨hpx.ne', hx⟩) hx'
      convert h₄ using 2
      ext y
      simp only [mem_union, mem_sdiff, mem_erase, List.mem_toFinset, mem_filter]
      constructor
      · rintro (h | h)
        exacts [Or.inl h, Or.inr ⟨⟨fun e => (e ▸ h.2).not_gt hpx, h.1⟩, h.2⟩]
      · rintro (h | h)
        exacts [Or.inl h, Or.inr ⟨h.1.2, h.2⟩]

/-- **A removal sequence is determined by its chain.** -/
theorem IsRemoval.eq_of_removalChain_subset (hS : cs.IsReduced (subword q S))
    (ha : IsRemoval cs q u S a) (hb : IsRemoval cs q u S b)
    (h : ∀ x ∈ removalChain cs q S a, x ≠ u → x ∈ removalChain cs q S b) : a = b := by
  induction a generalizing S b with
  | nil =>
    have h₁ := ha.length_add_eq hS
    have h₂ := hb.length_add_eq hS
    rw [List.length_nil] at h₁
    exact (List.length_eq_zero_iff.1 (by omega)).symm
  | cons p a ih =>
    have h₁ := ha.length_add_eq hS
    have h₂ := hb.length_add_eq hS
    obtain ⟨ha₁, ha₂, ha₃⟩ := isRemoval_cons.1 ha
    cases b with
    | nil =>
      rw [List.length_nil] at h₂
      rw [List.length_cons] at h₁
      omega
    | cons s b =>
      obtain ⟨hb₁, hb₂, hb₃⟩ := isRemoval_cons.1 hb
      have hcp := card_eq_length ha₂
      have hcp' := card_erase_add_one ha₁
      have hcs' := card_erase_add_one hb₁
      have hps : p = s := by
        refine eq_of_wordProd_erase_eq hS ha₁ hb₁ ha₂ ?_
        by_cases hu : cs.wordProd (subword q (S.erase p)) = u
        · have : b = [] := by
            refine List.length_eq_zero_iff.1 ?_
            have h₃ := hb₃.length_add_eq hb₂
            rw [← hu] at h₃
            omega
          rw [hu]
          rw [this] at hb₃
          exact (isRemoval_nil.1 hb₃).symm
        · refine (List.mem_cons.1 (h _ List.mem_cons_self hu)).resolve_right fun h₃ => ?_
          have := (hb₃.of_mem_removalChain hb₂ h₃).2.2
          omega
      subst hps
      refine congrArg _ (ih ha₂ ha₃ hb₃ fun x hx hxu => ?_)
      refine (List.mem_cons.1 (h x (List.mem_cons_of_mem _ hx) hxu)).resolve_left ?_
      rintro rfl
      have := (ha₃.of_mem_removalChain ha₂ hx).2.2
      omega

/-- An element below the product of a reduced word, but different from it, is below a product that
arises by the removal of one letter. -/
theorem exists_erase_of_bruhatLE (hS : cs.IsReduced (subword q S))
    (hu : cs.BruhatLE u (cs.wordProd (subword q S))) (hne : u ≠ cs.wordProd (subword q S)) :
    ∃ p ∈ S, cs.IsReduced (subword q (S.erase p)) ∧
      cs.BruhatLE u (cs.wordProd (subword q (S.erase p))) := by
  obtain ⟨z, h₁, h₂, h₃⟩ := hu.exists_bruhatStep_of_ne hne
  have h₄ := h₂.bruhatLE
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hS] at h₄
  obtain ⟨T, hT, hr, rfl⟩ := exists_isReduced_subword_eq h₄
  have h₅ := card_eq_length hr
  have h₆ := card_eq_length hS
  have h₇ := card_sdiff_add_card_eq_card hT
  obtain ⟨p, hp⟩ := card_eq_one.1 (show (S \ T).card = 1 by omega)
  have h₈ : S.erase p = T := by
    rw [← sdiff_singleton_eq_erase, ← hp, Finset.sdiff_sdiff_eq_self hT]
  exact ⟨p, (mem_sdiff.1 (hp ▸ mem_singleton_self p : p ∈ S \ T)).1, h₈ ▸ hr, h₈ ▸ h₁⟩

/-- **Every chain is contained in the chain of a removal sequence.** -/
theorem exists_isRemoval (hS : cs.IsReduced (subword q S))
    (hu : cs.BruhatLE u (cs.wordProd (subword q S))) (σ : Finset W)
    (hσ : ∀ x ∈ σ, cs.BruhatLE u x ∧ cs.BruhatLE x (cs.wordProd (subword q S)) ∧
      x ≠ cs.wordProd (subword q S))
    (hc : ∀ x ∈ σ, ∀ y ∈ σ, cs.BruhatLE x y ∨ cs.BruhatLE y x) :
    ∃ l, IsRemoval cs q u S l ∧ ∀ x ∈ σ, x ∈ removalChain cs q S l := by
  classical
  induction hn : S.card generalizing S σ with
  | zero =>
    obtain rfl := card_eq_zero.1 hn
    have hu' : cs.wordProd (subword q (∅ : Finset ι)) = u := by
      simpa [eq_comm] using hu
    refine ⟨[], hu', fun x hx => absurd ?_ (hσ x hx).2.2⟩
    simpa using (hσ x hx).2.1
  | succ n ih =>
    by_cases hu' : u = cs.wordProd (subword q S)
    · refine ⟨[], hu'.symm, fun x hx => absurd ?_ (hσ x hx).2.2⟩
      exact (hσ x hx).2.1.antisymm (hu' ▸ (hσ x hx).1)
    -- the greatest element of the chain together with `u`
    obtain ⟨m, hm₁, hm₂, hm₃, hm₄⟩ : ∃ m, cs.BruhatLE u m ∧
        cs.BruhatLE m (cs.wordProd (subword q S)) ∧ m ≠ cs.wordProd (subword q S) ∧
          ∀ x ∈ σ, cs.BruhatLE x m := by
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · exact ⟨u, cs.bruhatLE_refl u, hu, hu', by simp⟩
      · obtain ⟨m, hm, h⟩ := exists_max_image σ cs.length hne
        obtain ⟨h₁, h₂, h₃⟩ := hσ m hm
        refine ⟨m, h₁, h₂, h₃, fun x hx => (hc x hx m hm).elim id fun h₄ => ?_⟩
        by_cases h₅ : m = x
        · exact h₅ ▸ cs.bruhatLE_refl m
        · exact absurd (h x hx) (h₄.length_lt_of_ne h₅).not_ge
    obtain ⟨p, hp, hr, hmp⟩ := exists_erase_of_bruhatLE hS hm₂ hm₃
    obtain ⟨l, hl, h⟩ := ih hr (hm₁.trans hmp) (σ.erase (cs.wordProd (subword q (S.erase p))))
      (fun x hx => ⟨(hσ x (mem_of_mem_erase hx)).1, (hm₄ x (mem_of_mem_erase hx)).trans hmp,
        (mem_erase.1 hx).1⟩)
      (fun x hx y hy => hc x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
      (by rw [card_erase_of_mem hp, hn]; rfl)
    refine ⟨p :: l, ⟨hp, hr, hl⟩, fun x hx => ?_⟩
    by_cases hxp : x = cs.wordProd (subword q (S.erase p))
    · exact hxp ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h x (mem_erase.2 ⟨hxp, hx⟩))

/-- Two reduced words for the same element have removal sequences with the same chains. -/
theorem IsRemoval.exists_transport (hS : cs.IsReduced (subword q S)) (h : IsRemoval cs q u S l)
    (hT : cs.IsReduced (subword q T))
    (hST : cs.wordProd (subword q T) = cs.wordProd (subword q S)) :
    ∃ l', IsRemoval cs q u T l' ∧ removalChain cs q T l' = removalChain cs q S l := by
  induction l generalizing S T with
  | nil => exact ⟨[], hST.trans h, rfl⟩
  | cons p l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := isRemoval_cons.1 h
    have h₄ := bruhatLE_of_subset hS (erase_subset p S)
    rw [← hST, ← cs.demazureProd_eq_wordProd_of_isReduced hT] at h₄
    obtain ⟨T', hT', hr, h₅⟩ := exists_isReduced_subword_eq h₄
    have h₆ := card_eq_length hr
    have h₇ := card_eq_length h₂
    have h₈ := card_eq_length hS
    have h₉ := card_eq_length hT
    have h₁₀ := card_sdiff_add_card_eq_card hT'
    have h₁₁ := card_erase_add_one h₁
    rw [h₅] at h₆
    rw [hST] at h₉
    obtain ⟨s, hs⟩ := card_eq_one.1 (show (T \ T').card = 1 by omega)
    have h₁₂ : T.erase s = T' := by
      rw [← sdiff_singleton_eq_erase, ← hs, Finset.sdiff_sdiff_eq_self hT']
    subst h₁₂
    obtain ⟨l', hl', h⟩ := ih h₂ h₃ hr h₅
    exact ⟨s :: l', ⟨(mem_sdiff.1 (hs ▸ mem_singleton_self s : s ∈ T \ T.erase s)).1, hr, hl'⟩,
      by rw [removalChain_cons, removalChain_cons, h, h₅]⟩

/-- A list is increasing, or it has a first descent. -/
private theorem pairwise_or_exists_descent (l : List ι) : l.IsChain (· < ·) ∨
    ∃ l₁ s t l₂, l = l₁ ++ s :: t :: l₂ ∧ (l₁ ++ [s]).IsChain (· < ·) ∧ t ≤ s := by
  induction l with
  | nil => exact Or.inl .nil
  | cons p l ih =>
    cases l with
    | nil => exact Or.inl (.singleton p)
    | cons s l =>
      rcases le_or_gt s p with h | h
      · exact Or.inr ⟨[], p, s, l, rfl, .singleton p, h⟩
      · rcases ih with ih | ⟨l₁, s', t, l₂, h₁, h₂, h₃⟩
        · exact Or.inl (List.isChain_cons_cons.2 ⟨h, ih⟩)
        · refine Or.inr ⟨p :: l₁, s', t, l₂, by rw [h₁]; rfl, ?_, h₃⟩
          cases l₁ with
          | nil =>
            obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h₁
            exact List.isChain_cons_cons.2 ⟨h, .singleton _⟩
          | cons s'' l₁ =>
            obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h₁
            exact List.isChain_cons_cons.2 ⟨h, h₂⟩

private theorem append_lt_append (l : List ι) (h : p < s) (l₁ l₂ : List ι) :
    l ++ p :: l₁ < l ++ s :: l₂ := by
  induction l with
  | nil => exact List.cons_lt_cons_iff.2 (Or.inl h)
  | cons x l ih => exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih⟩)

/-- The exchange property for sequences with different first positions. -/
private theorem IsRemoval.exists_exchange_aux (hS : cs.IsReduced (subword q S))
    (ha : IsRemoval cs q u S (p :: a)) (hb : IsRemoval cs q u S (s :: b)) (hps : p < s) :
    ∃ c, IsRemoval cs q u S c ∧ c < s :: b ∧ ∃ x ∈ removalChain cs q S (s :: b), x ≠ u ∧
      x ∉ removalChain cs q S (p :: a) ∧
        ∀ y ∈ removalChain cs q S (s :: b), y ≠ x → y ∈ removalChain cs q S c := by
  obtain ⟨ha₁, ha₂, ha₃⟩ := isRemoval_cons.1 ha
  have hD := cs.demazureProd_eq_wordProd_of_isReduced ha₂
  -- the products of increasing removals do not belong to the chain of `p :: a`
  have key : ∀ l l' : List ι, s :: b = l ++ l' → l.IsChain (· < ·) → l ≠ [] →
      ¬cs.BruhatLE (cs.wordProd (subword q (S \ l.toFinset)))
        (cs.demazureProd (subword q (S.erase p))) := by
    intro l l' e hl hne
    rw [e, isRemoval_append] at hb
    rw [List.isChain_iff_pairwise] at hl
    refine (hb.1.isIncreasing hS hl).not_bruhatLE sdiff_subset (hb.1.isReduced hS) ha₁
      fun x hx hx' => ?_
    have hxl : x ∈ l := by simpa [hx] using hx'
    cases l with
    | nil => exact absurd rfl hne
    | cons s' l =>
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 e
      rcases List.mem_cons.1 hxl with rfl | hxl
      · exact hps
      · exact hps.trans ((List.pairwise_cons.1 hl).1 x hxl)
  rcases pairwise_or_exists_descent (s :: b) with h | ⟨l₁, r, t, l₂, h₁, h₂, h₃⟩
  · refine absurd ?_ (key (s :: b) [] (List.append_nil _).symm h (List.cons_ne_nil _ _))
    have h₁ := isRemoval_append.1 ((List.append_nil (s :: b)).symm ▸ hb)
    rw [isRemoval_nil.1 h₁.2, hD]
    exact ha₃.bruhatLE ha₂
  · rw [h₁] at hb ⊢
    obtain ⟨h₄, h₅, h₆, h₇, h₈, h₉⟩ := isRemoval_append.1 hb
    have hA := h₄.isReduced hS
    set A := S \ l₁.toFinset with hAdef
    have htr : t < r := h₃.lt_of_ne (mem_erase.1 h₇).1
    obtain ⟨c₁, hc₁, c₂, hc₂, hcr, hr₁, hr₂, he⟩ :=
      exists_lt_of_gt hA h₅ (mem_of_mem_erase h₇) htr h₆ h₈
    obtain ⟨l₃, hl₃, hl₃'⟩ := h₉.exists_transport h₈ hr₂ he
    refine ⟨l₁ ++ c₁ :: c₂ :: l₃, isRemoval_append.2 ⟨h₄, hc₁, hr₁, hc₂, hr₂, hl₃⟩,
      append_lt_append l₁ hcr _ _, cs.wordProd (subword q (A.erase r)), ?_, ?_, ?_, ?_⟩
    · rw [removalChain_append]
      exact List.mem_append_right _ List.mem_cons_self
    · rintro hu
      have e₁ := h₉.length_add_eq h₈
      have e₂ := card_erase_add_one h₇
      have e₃ := card_eq_length h₆
      rw [hu] at e₃
      omega
    · intro hx
      refine key (l₁ ++ [r]) (t :: l₂) (by rw [h₁, List.append_assoc]; rfl) h₂ (by simp) ?_
      have e : S \ (l₁ ++ [r]).toFinset = A.erase r := by
        ext y
        simp only [hAdef, mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_singleton,
          mem_erase]
        tauto
      rw [e, hD]
      rcases List.mem_cons.1 hx with hx | hx
      · exact hx ▸ cs.bruhatLE_refl _
      · exact (ha₃.of_mem_removalChain ha₂ hx).2.1
    · intro y hy hyx
      rw [removalChain_append, List.mem_append] at hy ⊢
      rw [← hAdef] at hy ⊢
      refine hy.imp_right fun hy => ?_
      rw [removalChain_cons, removalChain_cons, he, hl₃']
      exact List.mem_cons_of_mem _ ((List.mem_cons.1 hy).resolve_left hyx)

/-- **The exchange property of removal sequences.** Let `a` and `b` be removal sequences from the
reduced word of `S` to `u` such that `a` precedes `b` in the lexicographic order. Then there are a
sequence `c` that precedes `b` and an element `x ≠ u` of the chain of `b` that does not belong to
the chain of `a`, such that all other elements of the chain of `b` belong to the chain of `c`. This
is the property that makes the lexicographic order a shelling (A. Björner and M. Wachs, *Bruhat
order of Coxeter groups and shellability*, 1982). -/
theorem IsRemoval.exists_exchange (hS : cs.IsReduced (subword q S)) (ha : IsRemoval cs q u S a)
    (hb : IsRemoval cs q u S b) (hab : a < b) :
    ∃ c, IsRemoval cs q u S c ∧ c < b ∧ ∃ x ∈ removalChain cs q S b, x ≠ u ∧
      x ∉ removalChain cs q S a ∧
        ∀ y ∈ removalChain cs q S b, y ≠ x → y ∈ removalChain cs q S c := by
  induction a generalizing S b with
  | nil =>
    have h₁ := ha.length_add_eq hS
    have h₂ := hb.length_add_eq hS
    rw [List.length_nil] at h₁
    obtain rfl := List.length_eq_zero_iff.1 (show b.length = 0 by omega)
    exact absurd hab (lt_irrefl _)
  | cons p a ih =>
    cases b with
    | nil => exact absurd hab (List.not_lt_nil _)
    | cons s b =>
      rcases List.cons_lt_cons_iff.1 hab with h | ⟨rfl, h⟩
      · exact ha.exists_exchange_aux hS hb h
      · obtain ⟨h₁, h₂, h₃⟩ := isRemoval_cons.1 ha
        obtain ⟨-, -, h₄⟩ := isRemoval_cons.1 hb
        obtain ⟨c, hc, hcb, x, hx, hxu, hxa, hy⟩ := ih h₂ h₃ h₄ h
        refine ⟨p :: c, ⟨h₁, h₂, hc⟩, List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, hcb⟩), x,
          List.mem_cons_of_mem _ hx, hxu, fun h₅ => ?_, fun y hy' hyx => ?_⟩
        · refine (List.mem_cons.1 h₅).elim (fun h₆ => ?_) hxa
          have h₇ := (h₄.of_mem_removalChain h₂ hx).2.2
          have h₈ := card_eq_length h₂
          rw [← h₆] at h₈
          omega
        · rw [removalChain_cons, List.mem_cons] at hy' ⊢
          exact hy'.imp_right fun h => hy y h hyx

end TopComb.SubwordComplex
