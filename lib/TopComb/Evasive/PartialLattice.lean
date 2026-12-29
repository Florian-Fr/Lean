module

public import TopComb.Evasive.NoncomplementedLattice

/-!
# Posets in which one element has a join or a meet with every element

J. D. Farley, *A Conjecture of Kozlov from the 1998 Proceedings of the American Mathematical
Society*, arXiv:2201.01491.

Let `P` be a finite poset with an element `s` such that every `x` in `P` has a join or a meet with
`s`. Each of the following two conditions implies that the order complex of `P` is nonevasive.

* If `x < y`, and `s ∧ x` does not exist but `s ∧ y` does, then `(s ∧ y) ∨ x` exists. This was
  conjectured by D. N. Kozlov: `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB`, with the
  dual form `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB'`.
* If `x < y`, and `s ∧ x` does not exist but `s ∧ y` does, then `y ∧ (x ∨ s)` exists:
  `TopComb.Nerve.isNonevasive_orderComplex_of_isGLB_isLUB`.

The first theorem is proved by induction. Let `r` be minimal among the elements that are not
comparable to `s`. The conditions hold for `P ∖ {r}`; the elements comparable to and different from
`r` form a cone if `r ∧ s` exists, and satisfy the conditions with `r ∨ s` in place of `s` if it
does not. The second theorem uses that a finite order complex is nonevasive if this holds for the
elements outside a set `W` that are comparable to all elements of `σ`, for every chain `σ` in `W`
(`TopComb.Nerve.isNonevasive_fullSub_of_forall_chain`).

Both conditions hold for the proper part of a finite lattice without the complements of an element,
see `TopComb.Nerve.isLUB_or_isGLB_not_isCompl`.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.Nerve

variable {X : Type*} [PartialOrder X]

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### The induction for the first theorem -/

/-- The conditions of the first theorem in the dual form, for a subset `S` of a poset. Joins and
meets are taken in `S`. -/
structure HasJoinOrMeet (S : Set X) (s : X) : Prop where
  mem : s ∈ S
  /-- Every element has a join or a meet with `s`. -/
  exists_or : ∀ a ∈ S, (∃ u, IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u) ∨
    ∃ l, IsGreatest {w | w ∈ S ∧ w ≤ a ∧ w ≤ s} l
  /-- If `b < a`, and `b ∨ s` exists but `a ∨ s` does not, then `a ∧ (b ∨ s)` exists. -/
  exists_inf : ∀ a ∈ S, ∀ b ∈ S, b < a → (¬ ∃ u, IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u) →
    ∀ u, IsLeast {w | w ∈ S ∧ b ≤ w ∧ s ≤ w} u → ∃ l, IsGreatest {w | w ∈ S ∧ w ≤ a ∧ w ≤ u} l

variable {S : Set X} {s r : X}

/-- The element `r` can be removed if all smaller elements are smaller than `s`. -/
theorem HasJoinOrMeet.diff_singleton (h : HasJoinOrMeet S s) (hrs : ¬ r ≤ s) (hsr : ¬ s ≤ r)
    (hmin : ∀ z ∈ S, z < r → z ≤ s) : HasJoinOrMeet (S \ {r}) s := by
  have hne {w : X} (hw : s ≤ w) : w ≠ r := by rintro rfl; exact hsr hw
  have hne' {w : X} (hw : w ≤ s) : w ≠ r := by rintro rfl; exact hrs hw
  have hjoin {a u : X} : IsLeast {w | w ∈ S \ {r} ∧ a ≤ w ∧ s ≤ w} u ↔
      IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u := by
    have : {w | w ∈ S \ {r} ∧ a ≤ w ∧ s ≤ w} = {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} :=
      Set.ext fun w => ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨⟨hw.1, hne hw.2.2⟩, hw.2⟩⟩
    rw [this]
  have hmeet {a l : X} (hl : IsGreatest {w | w ∈ S ∧ w ≤ a ∧ w ≤ s} l) :
      IsGreatest {w | w ∈ S \ {r} ∧ w ≤ a ∧ w ≤ s} l :=
    ⟨⟨⟨hl.1.1, hne' hl.1.2.2⟩, hl.1.2⟩, fun w hw => hl.2 ⟨hw.1.1, hw.2⟩⟩
  refine ⟨⟨h.mem, hne le_rfl⟩, fun a ha => ?_, fun a ha b hb hba hau u hu => ?_⟩
  · exact (h.exists_or a ha.1).imp (fun ⟨u, hu⟩ => ⟨u, hjoin.2 hu⟩) fun ⟨l, hl⟩ => ⟨l, hmeet hl⟩
  · simp only [hjoin] at hau hu
    obtain ⟨l, hl⟩ := h.exists_inf a ha.1 b hb.1 hba hau u hu
    by_cases hlr : l = r
    · subst hlr
      obtain ⟨m, hm⟩ := (h.exists_or a ha.1).resolve_left hau
      refine ⟨m, ⟨(hmeet hm).1.1, hm.1.2.1, hm.1.2.2.trans hu.1.2.2⟩, fun w hw => ?_⟩
      have hwl : w < l := lt_of_le_of_ne (hl.2 ⟨hw.1.1, hw.2⟩) hw.1.2
      exact hm.2 ⟨hw.1.1, hw.2.1, hmin w hw.1.1 hwl⟩
    · exact ⟨l, ⟨⟨hl.1.1, hlr⟩, hl.1.2⟩, fun w hw => hl.2 ⟨hw.1.1, hw.2⟩⟩

/-- The elements comparable to and different from `r` satisfy the conditions with `r ∨ s` in place
of `s`, if `r ∧ s` does not exist. -/
theorem HasJoinOrMeet.comparable (h : HasJoinOrMeet S s) (hr : r ∈ S) (hsr : ¬ s ≤ r)
    (hm : ¬ ∃ l, IsGreatest {w | w ∈ S ∧ w ≤ r ∧ w ≤ s} l) :
    ∃ q, HasJoinOrMeet {y | y ∈ S ∧ (y < r ∨ r < y)} q := by
  obtain ⟨q, hq⟩ := (h.exists_or r hr).resolve_right hm
  obtain ⟨⟨hqS, hrq, hsq⟩, hq⟩ := hq
  have hrq' : r < q := lt_of_le_of_ne hrq fun e => hsr (e ▸ hsq)
  -- the join with `s` of an element larger than `r` is the join with `q`
  have key {a u : X} (ha : r < a) :
      IsLeast {w | (w ∈ S ∧ (w < r ∨ r < w)) ∧ a ≤ w ∧ q ≤ w} u ↔
        IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u := by
    have : {w | (w ∈ S ∧ (w < r ∨ r < w)) ∧ a ≤ w ∧ q ≤ w} = {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} :=
      Set.ext fun w => ⟨fun hw => ⟨hw.1.1, hw.2.1, hsq.trans hw.2.2⟩, fun hw =>
        ⟨⟨hw.1, Or.inr (ha.trans_le hw.2.1)⟩, hw.2.1, hq ⟨hw.1, ha.le.trans hw.2.1, hw.2.2⟩⟩⟩
    rw [this]
  -- a smaller element has a meet with `q`
  have hlt {a : X} (ha : a ∈ S) (har : a < r) :
      IsGreatest {w | (w ∈ S ∧ (w < r ∨ r < w)) ∧ w ≤ a ∧ w ≤ q} a :=
    ⟨⟨⟨ha, Or.inl har⟩, le_rfl, har.le.trans hrq⟩, fun _ hw => hw.2.1⟩
  -- a larger element without a join with `s` has a meet with `q`
  have hgt {a : X} (ha : a ∈ S) (har : r < a)
      (hau : ¬ ∃ u, IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u) :
      ∃ l, IsGreatest {w | (w ∈ S ∧ (w < r ∨ r < w)) ∧ w ≤ a ∧ w ≤ q} l := by
    obtain ⟨l, hl⟩ := h.exists_inf a ha r hr har hau q ⟨⟨hqS, hrq, hsq⟩, hq⟩
    have hrl : r ≤ l := hl.2 ⟨hr, har.le, hrq⟩
    rcases hrl.eq_or_lt with rfl | hrl
    · obtain ⟨m, hm'⟩ := (h.exists_or a ha).resolve_left hau
      exact (hm ⟨m, ⟨hm'.1.1, hl.2 ⟨hm'.1.1, hm'.1.2.1, hm'.1.2.2.trans hsq⟩, hm'.1.2.2⟩,
        fun w hw => hm'.2 ⟨hw.1, hw.2.1.trans har.le, hw.2.2⟩⟩).elim
    · exact ⟨l, ⟨⟨hl.1.1, Or.inr hrl⟩, hl.1.2⟩, fun w hw => hl.2 ⟨hw.1.1, hw.2⟩⟩
  refine ⟨q, ⟨hqS, Or.inr hrq'⟩, fun a ha => ?_, fun a ha b hb hba hau u hu => ?_⟩
  · rcases ha.2 with har | har
    · exact Or.inr ⟨a, hlt ha.1 har⟩
    · by_cases hau : ∃ u, IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u
      · exact Or.inl (hau.imp fun u hu => (key har).2 hu)
      · exact Or.inr (hgt ha.1 har hau)
  · rcases ha.2 with har | har
    · exact (hau ⟨q, ⟨⟨hqS, Or.inr hrq'⟩, har.le.trans hrq, le_rfl⟩, fun w hw => hw.2.2⟩).elim
    · have hau' : ¬ ∃ u, IsLeast {w | w ∈ S ∧ a ≤ w ∧ s ≤ w} u :=
        fun ⟨u, hu⟩ => hau ⟨u, (key har).2 hu⟩
      rcases hb.2 with hbr | hbr
      · obtain rfl : u = q := le_antisymm
          (hu.2 ⟨⟨hqS, Or.inr hrq'⟩, hbr.le.trans hrq, le_rfl⟩) hu.1.2.2
        exact hgt ha.1 har hau'
      · obtain ⟨l, hl⟩ := h.exists_inf a ha.1 b hb.1 hba hau' u ((key hbr).1 hu)
        have hbl : b ≤ l := hl.2 ⟨hb.1, hba.le, hu.1.2.1⟩
        exact ⟨l, ⟨⟨hl.1.1, Or.inr (hbr.trans_le hbl)⟩, hl.1.2⟩, fun w hw =>
          hl.2 ⟨hw.1.1, hw.2⟩⟩

/-- The order complex of a finite set with the conditions of the first theorem is nonevasive. -/
theorem HasJoinOrMeet.isNonevasive (hS : S.Finite) (h : HasJoinOrMeet S s) :
    IsNonevasive Δ[S] := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S s with
  | _ n ih =>
    subst hn
    by_cases hc : ∀ y ∈ S, y ≤ s ∨ s ≤ y
    · exact isNonevasive_fullSub_of_comparable hS h.mem hc
    push Not at hc
    obtain ⟨r, hr⟩ := (hS.subset (Set.sep_subset S fun y => ¬ y ≤ s ∧ ¬ s ≤ y)).exists_minimal hc
    obtain ⟨⟨hrS, hrs, hsr⟩, hr⟩ := hr
    have hmin : ∀ z ∈ S, z < r → z ≤ s := fun z hz hzr => by
      by_contra hzs
      exact hzr.not_ge (hr ⟨hz, hzs, fun hsz => hsr (hsz.trans hzr.le)⟩ hzr.le)
    refine (neReducesTo_fullSub_diff_singleton hrS ?_).isNonevasive
      (ih _ (Set.ncard_sdiff_singleton_lt_of_mem hrS hS) hS.sdiff
        (h.diff_singleton hrs hsr hmin) rfl)
    have hsub : {y | y ∈ S ∧ (y < r ∨ r < y)} ⊆ S := Set.sep_subset _ _
    by_cases hm : ∃ l, IsGreatest {w | w ∈ S ∧ w ≤ r ∧ w ≤ s} l
    · obtain ⟨m, ⟨hmS, hmr, hms⟩, hm⟩ := hm
      have hmr' : m < r := lt_of_le_of_ne hmr fun e => hrs (e ▸ hms)
      refine isNonevasive_fullSub_of_comparable (hS.subset hsub) ⟨hmS, Or.inl hmr'⟩ ?_
      rintro y ⟨hy, hyr | hyr⟩
      · exact Or.inl (hm ⟨hy, hyr.le, hmin y hy hyr⟩)
      · exact Or.inr (hmr.trans hyr.le)
    · obtain ⟨q, hq⟩ := h.comparable hrS hsr hm
      refine ih _ (Set.ncard_lt_ncard ⟨hsub, fun hle => ?_⟩ hS) (hS.subset hsub) hq rfl
      exact (hle hrS).2.elim (lt_irrefl r) (lt_irrefl r)

/-! ### The theorems for finite posets -/

section Finite

variable {P : Type*} [PartialOrder P] [Finite P] (s : P)

/-- **A conjecture of Kozlov, dual form**: J. D. Farley, *A Conjecture of Kozlov from the 1998
Proceedings of the American Mathematical Society*, Theorem 14 (arXiv:2201.01491). Let `P` be a
finite poset with an element `s` such that every element has a join or a meet with `s`. Assume that
for all `b < a` such that `a ∨ s` does not exist and `b ∨ s` exists, `a ∧ (b ∨ s)` exists. Then the
order complex of `P` is nonevasive. -/
theorem isNonevasive_orderComplex_of_isLUB_or_isGLB'
    (h₁ : ∀ x, (∃ u, IsLUB {x, s} u) ∨ ∃ l, IsGLB {x, s} l)
    (h₂ : ∀ a b, b < a → (¬ ∃ u, IsLUB {a, s} u) → ∀ u, IsLUB {b, s} u → ∃ l, IsGLB {a, u} l) :
    IsNonevasive (orderComplex P).toPreAbstractSimplicialComplex := by
  have hL (a b u : P) : IsLeast {w | w ∈ Set.univ ∧ a ≤ w ∧ b ≤ w} u ↔ IsLUB {a, b} u := by
    have : {w | w ∈ Set.univ ∧ a ≤ w ∧ b ≤ w} = upperBounds {a, b} := by ext w; simp
    rw [this, IsLUB]
  have hG (a b u : P) : IsGreatest {w | w ∈ Set.univ ∧ w ≤ a ∧ w ≤ b} u ↔ IsGLB {a, b} u := by
    have : {w | w ∈ Set.univ ∧ w ≤ a ∧ w ≤ b} = lowerBounds {a, b} := by ext w; simp
    rw [this, IsGLB]
  have h : HasJoinOrMeet (Set.univ : Set P) s := by
    refine ⟨Set.mem_univ s, fun a _ => ?_, fun a _ b _ => ?_⟩
    · simpa only [hL, hG] using h₁ a
    · simpa only [hL, hG] using h₂ a b
  simpa only [fullSub_univ] using h.isNonevasive Set.finite_univ

/-- **A conjecture of Kozlov**: J. D. Farley, *A Conjecture of Kozlov from the 1998 Proceedings of
the American Mathematical Society*, Corollary 15 (arXiv:2201.01491). Let `P` be a finite poset with
an element `s` such that

1. for all `x` in `P`, the join `s ∨ x` or the meet `s ∧ x` exists;
2. for all `x < y` such that `s ∧ x` does not exist and `s ∧ y` exists, `(s ∧ y) ∨ x` exists.

Then the order complex of `P` is nonevasive. -/
theorem isNonevasive_orderComplex_of_isLUB_or_isGLB
    (h₁ : ∀ x, (∃ u, IsLUB {s, x} u) ∨ ∃ l, IsGLB {s, x} l)
    (h₂ : ∀ x y, x < y → (¬ ∃ l, IsGLB {s, x} l) → ∀ l, IsGLB {s, y} l → ∃ u, IsLUB {l, x} u) :
    IsNonevasive (orderComplex P).toPreAbstractSimplicialComplex := by
  have hd (a b u : P) : IsLUB {OrderDual.toDual a, OrderDual.toDual b} (OrderDual.toDual u) ↔
      IsGLB {b, a} u := by rw [Set.pair_comm b a]; exact Iff.rfl
  have hd' (a b u : P) : IsGLB {OrderDual.toDual a, OrderDual.toDual b} (OrderDual.toDual u) ↔
      IsLUB {b, a} u := by rw [Set.pair_comm b a]; exact Iff.rfl
  have h := isNonevasive_orderComplex_of_isLUB_or_isGLB' (OrderDual.toDual s)
    (fun x => (h₁ (OrderDual.ofDual x)).symm.imp
      (fun ⟨l, hl⟩ => ⟨OrderDual.toDual l, (hd _ _ _).2 hl⟩)
      fun ⟨u, hu⟩ => ⟨OrderDual.toDual u, (hd' _ _ _).2 hu⟩)
    fun a b hba ha u hu => by
      obtain ⟨v, hv⟩ := h₂ (OrderDual.ofDual a) (OrderDual.ofDual b) hba
        (fun ⟨l, hl⟩ => ha ⟨OrderDual.toDual l, (hd _ _ _).2 hl⟩) (OrderDual.ofDual u)
        ((hd _ _ _).1 hu)
      exact ⟨OrderDual.toDual v, (hd' _ _ _).2 hv⟩
  rw [← fullSub_univ (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex] at h
  rw [← fullSub_univ (orderComplex P).toPreAbstractSimplicialComplex]
  exact (isNonevasive_fullSub_orderDual_iff (S := (Set.univ : Set P))).1 h

/-- The order complex of a finite poset with the two conditions of
`TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB` is collapsible. -/
theorem collapsible_orderComplex_of_isLUB_or_isGLB
    (h₁ : ∀ x, (∃ u, IsLUB {s, x} u) ∨ ∃ l, IsGLB {s, x} l)
    (h₂ : ∀ x y, x < y → (¬ ∃ l, IsGLB {s, x} l) → ∀ l, IsGLB {s, y} l → ∃ u, IsLUB {l, x} u) :
    Collapsible (orderComplex P).toPreAbstractSimplicialComplex := by
  classical exact (isNonevasive_orderComplex_of_isLUB_or_isGLB s h₁ h₂).collapsible

/-- The order complex of a finite poset with the two conditions of
`TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB` is contractible, a theorem of A. Björner
and J. W. Walker, see J. D. Farley (arXiv:2201.01491). -/
theorem contractibleSpace_orderComplex_of_isLUB_or_isGLB
    (h₁ : ∀ x, (∃ u, IsLUB {s, x} u) ∨ ∃ l, IsGLB {s, x} l)
    (h₂ : ∀ x y, x < y → (¬ ∃ l, IsGLB {s, x} l) → ∀ l, IsGLB {s, y} l → ∃ u, IsLUB {l, x} u) :
    ContractibleSpace (Realization (orderComplex P)) :=
  (collapsible_orderComplex_of_isLUB_or_isGLB s h₁ h₂).contractibleSpace_realization

end Finite

/-! ### The second theorem -/

/-- Let `S` be a finite subset of a poset and `W` a set. If for every chain `σ` in `S ∩ W` the
elements of `S ∖ W` that are comparable to all elements of `σ` have a nonevasive order complex, then
the order complex of `S` is nonevasive. For finite simplicial complexes this is a theorem of
K. Baclawski, see J. D. Farley, Theorem 3 (arXiv:2201.01491). -/
theorem isNonevasive_fullSub_of_forall_chain {W : Set X} (hS : S.Finite)
    (h : ∀ σ ⊆ S ∩ W, IsChain (· ≤ ·) σ →
      IsNonevasive Δ[{y | y ∈ S ∧ y ∉ W ∧ ∀ w ∈ σ, y < w ∨ w < y}]) : IsNonevasive Δ[S] := by
  induction hn : (S ∩ W).ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    have hSW : (S ∩ W).Finite := hS.subset Set.inter_subset_left
    rcases (S ∩ W).eq_empty_or_nonempty with he | ⟨w, hwS, hwW⟩
    · have h0 := h ∅ (Set.empty_subset _) (by simp)
      have : {y | y ∈ S ∧ y ∉ W ∧ ∀ w ∈ (∅ : Set X), y < w ∨ w < y} = S := by
        ext y
        exact ⟨fun hy => hy.1, fun hy => ⟨hy, fun hyW => (he ▸ ⟨hy, hyW⟩ : y ∈ (∅ : Set X)),
          fun _ hw => hw.elim⟩⟩
      rwa [this] at h0
    · refine (neReducesTo_fullSub_diff_singleton hwS ?_).isNonevasive ?_
      · refine ih _ (Set.ncard_lt_ncard (s := {y | y ∈ S ∧ (y < w ∨ w < y)} ∩ W)
          ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun hle =>
            (hle ⟨hwS, hwW⟩).1.2.elim (lt_irrefl w) (lt_irrefl w)⟩ hSW)
          (hS.subset (Set.sep_subset _ _)) (fun σ hσ hchain => ?_) rfl
        have h1 := h (insert w σ)
          (Set.insert_subset ⟨hwS, hwW⟩ fun y hy => ⟨(hσ hy).1.1, (hσ hy).2⟩)
          (hchain.insert fun y hy _ => (hσ hy).1.2.elim (fun hy => Or.inr hy.le) fun hy =>
            Or.inl hy.le)
        have : {y | y ∈ {y | y ∈ S ∧ (y < w ∨ w < y)} ∧ y ∉ W ∧ ∀ w ∈ σ, y < w ∨ w < y} =
            {y | y ∈ S ∧ y ∉ W ∧ ∀ w' ∈ insert w σ, y < w' ∨ w' < y} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.forall_mem_insert]
          tauto
        rwa [this]
      · refine ih _ (Set.ncard_lt_ncard (s := (S \ {w}) ∩ W)
          ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun hle => (hle ⟨hwS, hwW⟩).1.2 rfl⟩ hSW) hS.sdiff
          (fun σ hσ hchain => ?_) rfl
        have h1 := h σ (fun y hy => ⟨(hσ hy).1.1, (hσ hy).2⟩) hchain
        have : {y | y ∈ S \ {w} ∧ y ∉ W ∧ ∀ w ∈ σ, y < w ∨ w < y} =
            {y | y ∈ S ∧ y ∉ W ∧ ∀ w ∈ σ, y < w ∨ w < y} := by
          ext y
          exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, fun e => hy.2.1 (e ▸ hwW)⟩, hy.2⟩⟩
        rwa [this]

/-- A finite nonempty chain has a greatest element. -/
theorem exists_isGreatest_of_isChain {σ : Set X} (hσ : σ.Finite) (hne : σ.Nonempty)
    (hc : IsChain (· ≤ ·) σ) : ∃ w, IsGreatest σ w := by
  obtain ⟨w, hw⟩ := hσ.exists_maximal hne
  exact ⟨w, hw.1, fun y hy => (hc.total hy hw.1).elim id fun h => hw.2 hy h⟩

/-- **The variant with a meet in place of the join**: J. D. Farley, *A Conjecture of Kozlov from the
1998 Proceedings of the American Mathematical Society*, Theorem 8 (arXiv:2201.01491). Let `P` be a
finite poset with an element `s` such that every element has a join or a meet with `s`. Assume that
for all `w < z` such that `s ∧ w` does not exist and `s ∧ z` exists, `z ∧ (w ∨ s)` exists. Then the
order complex of `P` is nonevasive. -/
theorem isNonevasive_orderComplex_of_isGLB_isLUB {P : Type*} [PartialOrder P] [Finite P] (s : P)
    (h₁ : ∀ x, (∃ l, IsGLB {s, x} l) ∨ ∃ u, IsLUB {s, x} u)
    (h₂ : ∀ w z, w < z → (¬ ∃ l, IsGLB {s, w} l) → (∃ l, IsGLB {s, z} l) →
      ∀ u, IsLUB {w, s} u → ∃ l, IsGLB {z, u} l) :
    IsNonevasive (orderComplex P).toPreAbstractSimplicialComplex := by
  rw [← fullSub_univ (orderComplex P).toPreAbstractSimplicialComplex]
  refine isNonevasive_fullSub_of_forall_chain (W := {w | ¬ ∃ l, IsGLB {s, w} l}) Set.finite_univ
    fun σ hσ hchain => ?_
  have hσW (w : P) (hw : w ∈ σ) : ¬ ∃ l, IsGLB {s, w} l := (hσ hw).2
  have hle {a b l : P} (h : IsGLB {a, b} l) : l ≤ a ∧ l ≤ b := ⟨h.1 (by simp), h.1 (by simp)⟩
  have hge {a b u : P} (h : IsLUB {a, b} u) : a ≤ u ∧ b ≤ u := ⟨h.1 (by simp), h.1 (by simp)⟩
  have hglb {a b l c : P} (h : IsGLB {a, b} l) (ha : c ≤ a) (hb : c ≤ b) : c ≤ l :=
    h.2 (by simp [ha, hb])
  have hlub {a b u c : P} (h : IsLUB {a, b} u) (ha : a ≤ c) (hb : b ≤ c) : u ≤ c :=
    h.2 (by simp [ha, hb])
  have hself {c : P} (hc : s ≤ c) : ∃ l, IsGLB {s, c} l :=
    ⟨s, by simp [hc], fun x hx => hx (by simp)⟩
  have hjoin (w : P) (hw : w ∈ σ) : ∃ u, IsLUB {w, s} u := by
    rw [Set.pair_comm]
    exact (h₁ w).resolve_left (hσW w hw)
  set T : Set P := {y | y ∈ Set.univ ∧ y ∉ {w | ¬ ∃ l, IsGLB {s, w} l} ∧ ∀ w ∈ σ, y < w ∨ w < y}
  have hTmeet {t : P} (ht : t ∈ T) : ∃ l, IsGLB {s, t} l := not_not.1 ht.2.1
  have hTne {t w : P} (ht : ∃ l, IsGLB {s, t} l) (hw : w ∈ σ) : w ≠ t := by
    rintro rfl
    exact hσW w hw ht
  -- the greatest element of the complex is the join of `s` with the greatest element of `σ`
  obtain ⟨c, hc, hsc, hσc⟩ : ∃ c, (∀ w ∈ σ, w ≤ c) ∧ s ≤ c ∧
      ∀ w ∈ σ, ∀ u, IsLUB {w, s} u → u ≤ c := by
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨s, by simp, le_rfl, by simp⟩
    · obtain ⟨m, hm, hmax⟩ := exists_isGreatest_of_isChain σ.toFinite hne hchain
      obtain ⟨c, hc⟩ := hjoin m hm
      exact ⟨c, fun w hw => (hmax hw).trans (hge hc).1, (hge hc).2, fun w hw u hu =>
        hlub hu ((hmax hw).trans (hge hc).1) (hge hc).2⟩
  have hcT : c ∈ T := ⟨Set.mem_univ c, not_not.2 (hself hsc), fun w hw =>
    Or.inr (lt_of_le_of_ne (hc w hw) (hTne (hself hsc) hw))⟩
  -- the graph of the decreasing map
  let R (t x : P) : Prop := (∃ w, IsGreatest {w | w ∈ σ ∧ w < t} w ∧ ∃ u, IsLUB {w, s} u ∧
    IsGLB {t, u} x) ∨ (∀ w ∈ σ, ¬ w < t) ∧ IsGLB {s, t} x
  have hR (t : P) : ∃ x, t ∈ T → R t x := by
    by_cases ht : t ∈ T
    · by_cases h : ∀ w ∈ σ, ¬ w < t
      · exact (hTmeet ht).imp fun x hx _ => Or.inr ⟨h, hx⟩
      · push Not at h
        obtain ⟨w, hw⟩ := exists_isGreatest_of_isChain (σ := {w | w ∈ σ ∧ w < t}) (Set.toFinite _) h
          (hchain.mono (Set.sep_subset _ _))
        obtain ⟨u, hu⟩ := hjoin w hw.1.1
        exact (h₂ w t hw.1.2 (hσW w hw.1.1) (hTmeet ht) u hu).imp fun x hx _ =>
          Or.inl ⟨w, hw, u, hu, hx⟩
    · exact ⟨t, fun h => (ht h).elim⟩
  choose ψ hψ using hR
  have hψle (t : P) (ht : t ∈ T) : ψ t ≤ t := by
    rcases hψ t ht with ⟨w, _, u, _, hx⟩ | ⟨_, hx⟩
    · exact (hle hx).1
    · exact (hle hx).2
  refine isNonevasive_fullSub_of_decreasing T.toFinite (ψ := ψ) ?_ ?_ hψle hcT ?_
  · intro t ht t' ht' htt'
    rcases hψ t ht with ⟨w, hw, u, hu, hx⟩ | ⟨hw, hx⟩ <;>
      rcases hψ t' ht' with ⟨w', hw', u', hu', hx'⟩ | ⟨hw', hx'⟩
    · exact hglb hx' ((hle hx).1.trans htt') ((hle hx).2.trans
        (hlub hu ((hw'.2 ⟨hw.1.1, hw.1.2.trans_le htt'⟩).trans (hge hu').1) (hge hu').2))
    · exact (hw' w hw.1.1 (hw.1.2.trans_le htt')).elim
    · exact hglb hx' ((hle hx).2.trans htt') ((hle hx).1.trans (hge hu').2)
    · exact hglb hx' (hle hx).1 ((hle hx).2.trans htt')
  · intro t ht
    have hmeet : ∃ l, IsGLB {s, ψ t} l := by
      rcases hψ t ht with ⟨w, _, u, hu, hx⟩ | ⟨_, hx⟩
      · obtain ⟨l, hl⟩ := hTmeet ht
        refine ⟨l, by simp [(hle hl).1, hglb hx (hle hl).2 ((hle hl).1.trans (hge hu).2)], ?_⟩
        intro y hy
        exact hglb hl (hy (by simp)) ((hy (by simp : ψ t ∈ _)).trans (hle hx).1)
      · exact ⟨ψ t, by simp [(hle hx).1], fun x hx => hx (by simp)⟩
    refine ⟨Set.mem_univ _, not_not.2 hmeet, fun w' hw' => ?_⟩
    rcases ht.2.2 w' hw' with h | h
    · exact Or.inl ((hψle t ht).trans_lt h)
    · rcases hψ t ht with ⟨w, hw, u, hu, hx⟩ | ⟨hw, _⟩
      · exact Or.inr (lt_of_le_of_ne (hglb hx h.le ((hw.2 ⟨hw', h⟩).trans (hge hu).1))
          (hTne hmeet hw'))
      · exact (hw w' hw' h).elim
  · intro t ht
    rcases hψ t ht with ⟨w, hw, u, hu, hx⟩ | ⟨_, hx⟩
    · exact (hle hx).2.trans (hσc w hw.1.1 u hu)
    · exact (hle hx).1.trans hsc

/-! ### Lattices without the complements of an element -/

/-- **The case of lattices.** Let `x` be an element of a bounded lattice, different from `⊥` and
`⊤`. The poset of all elements that are different from `⊥` and `⊤` and are not complements of `x`
satisfies the two conditions of `TopComb.Nerve.isNonevasive_orderComplex_of_isLUB_or_isGLB`, which
therefore contains `TopComb.Nerve.isNonevasive_orderComplex_not_isCompl`. -/
theorem isLUB_or_isGLB_not_isCompl {L : Type*} [Lattice L] [BoundedOrder L] {x : L} (hbot : x ≠ ⊥)
    (htop : x ≠ ⊤) :
    ∃ s : {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y}, s = x ∧
      (∀ a, (∃ u, IsLUB {s, a} u) ∨ ∃ l, IsGLB {s, a} l) ∧
      ∀ a b, a < b → (¬ ∃ l, IsGLB {s, a} l) → ∀ l, IsGLB {s, b} l → ∃ u, IsLUB {l, a} u := by
  let Q := {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ ¬ IsCompl x y}
  have hx : x ∈ Q := ⟨hbot, htop, fun h => hbot (by simpa using h.inf_eq_bot)⟩
  have hglb (a : Q) (h : x ⊓ a ≠ ⊥) : ∃ l : Q, (l : L) = x ⊓ a ∧ IsGLB {⟨x, hx⟩, a} l := by
    refine ⟨⟨x ⊓ a, h, fun e => htop (top_le_iff.1 (e ▸ inf_le_left)), fun hc => h ?_⟩, rfl, ?_, ?_⟩
    · simpa using hc.inf_eq_bot
    · simp [← Subtype.coe_le_coe]
    · intro w hw
      exact le_inf (hw (by simp) : w ≤ ⟨x, hx⟩) (hw (by simp) : w ≤ a)
  have hlub (l a : Q) (h : (l : L) ⊔ a ∈ Q) : ∃ u : Q, IsLUB {l, a} u := by
    refine ⟨⟨l ⊔ a, h⟩, ?_, ?_⟩
    · simp [← Subtype.coe_le_coe]
    · intro w hw
      exact sup_le (hw (by simp) : l ≤ w) (hw (by simp) : a ≤ w)
  refine ⟨⟨x, hx⟩, rfl, fun a => ?_, fun a b hab ha l hl => ?_⟩
  · by_cases h : x ⊓ a = ⊥
    · refine Or.inl (hlub ⟨x, hx⟩ a ⟨fun e => hbot (le_bot_iff.1 (e ▸ le_sup_left)), fun e => ?_,
        fun hc => hbot (by simpa using hc.inf_eq_bot)⟩)
      exact a.2.2.2 ⟨disjoint_iff.2 h, codisjoint_iff.2 e⟩
    · exact Or.inr ((hglb a h).imp fun _ hl => hl.2)
  · have hlx : (l : L) ≤ x := hl.1 (by simp : (⟨x, hx⟩ : Q) ∈ _)
    have hlb : (l : L) ≤ b := hl.1 (by simp : b ∈ _)
    refine hlub l a ⟨fun e => l.2.1 (le_bot_iff.1 (le_sup_left.trans e.le)), fun e => ?_,
      fun hc => ?_⟩
    · exact b.2.2.1 (top_le_iff.1 (e.ge.trans (sup_le hlb (Subtype.coe_le_coe.2 hab.le))))
    · exact l.2.1 (le_bot_iff.1 ((le_inf hlx le_sup_left).trans hc.inf_eq_bot.le))

end TopComb.Nerve
