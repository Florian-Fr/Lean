module

public import TopComb.ConnectedMaps.Gluing
public import TopComb.InjectiveWords.Basic
import TopComb.Nerve.MappingCylinder
import Mathlib.Data.List.Lex

/-!
# The connectivity of the poset of injective words

For a finite set `σ` with `n ≥ 1` elements the order complex of the poset of the injective words
with letters in `σ` is `(n - 2)`-connected.

* `TopComb.InjectiveWords.exists_erase_sublist_of_lt`: the combinatorial part. Let `w' < w` be two
  words with the same letters, in lexicographic order. Every common subword of `w` and `w'` avoids
  a letter `a` of `w` such that `w` without `a` is a subword of a word `w'' < w` with the same
  letters.
* `TopComb.InjectiveWords.isConnBelow_orderComplex_generated`: the subwords of the words in an
  initial segment of the lexicographic order form an `(n - 2)`-connected complex.
* `TopComb.InjectiveWords.isConnBelow_orderComplex_letters_subset`: the theorem.

The words with `n` letters are added in lexicographic order. The complex of the subwords of one word
is a cone, and by the first statement it meets the union of the preceding ones in the complex of the
subwords that avoid a letter from a certain nonempty set, which is `(n - 3)`-connected. In other
words, the lexicographic order is a shelling order of the complex of injective words. The
connectivity is due to F. D. Farmer (*Cellular homology for posets*, Math. Japon. 23 (1978/79),
607–613) and A. Björner, M. L. Wachs (*On lexicographically shellable posets*, Trans. Amer. Math.
Soc. 277 (1983), 323–341); see also Theorem 1.2 of arXiv:1908.03394.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopologicalSpace TopComb.Nerve

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

namespace TopComb.InjectiveWords

/-! ### Words in lexicographic order -/

section Lists

variable {V : Type*}

/-- A subword that avoids a letter is a subword of the word without this letter. -/
theorem sublist_erase_of_notMem [DecidableEq V] {u w : List V} {a : V} (h : u.Sublist w)
    (ha : a ∉ u) : u.Sublist (w.erase a) := by
  have := h.erase a
  rwa [List.erase_of_not_mem ha] at this

/-- **The lexicographic order of the words with given letters is a shelling order.** Let `w' < w`
be two words with the same letters. A common subword `u` of `w` and `w'` avoids a letter `a` of `w`
such that `w` without `a` is a subword of a word `w'' < w` with the same letters. -/
theorem exists_erase_sublist_of_lt [LinearOrder V] : ∀ {w w' u : List V}, w.Nodup → w'.Perm w →
    w' < w → u.Sublist w → u.Sublist w' →
      ∃ a ∈ w, a ∉ u ∧ ∃ w'' : List V, w''.Perm w ∧ w'' < w ∧ (w.erase a).Sublist w'' := by
  intro w
  induction w with
  | nil =>
    intro w' u _ hp hlt _ _
    rw [hp.eq_nil] at hlt
    exact (lt_irrefl _ hlt).elim
  | cons x t ih =>
    intro w' u hnd hp hlt hu hu'
    obtain ⟨hxt, hndt⟩ := List.nodup_cons.1 hnd
    -- the case of a smaller word for the tail
    have step : ∀ {u₁ t' : List V}, t'.Perm t → t' < t → u₁.Sublist t → u₁.Sublist t' →
        (∀ a ∈ t, a ∉ u₁ → a ∉ u) →
        ∃ a ∈ x :: t, a ∉ u ∧ ∃ w'' : List V, w''.Perm (x :: t) ∧ w'' < x :: t ∧
          ((x :: t).erase a).Sublist w'' := by
      intro u₁ t' hp' hlt' h₁ h₂ hsub
      obtain ⟨a, hat, hau, w'', hw, hlt'', hs⟩ := ih hndt hp' hlt' h₁ h₂
      refine ⟨a, List.mem_cons_of_mem _ hat, hsub a hat hau, x :: w'', hw.cons x,
        List.cons_lt_cons_self.2 hlt'', ?_⟩
      have hxa : x ≠ a := fun h => hxt (h ▸ hat)
      rw [List.erase_cons_tail (by simpa using hxa)]
      exact hs.cons_cons x
    cases w' with
    | nil => exact absurd hp.length_eq (by simp)
    | cons y t' =>
      have hndw' : (y :: t').Nodup := hp.nodup_iff.2 hnd
      obtain ⟨hyt', hndt'⟩ := List.nodup_cons.1 hndw'
      rcases List.cons_lt_cons_iff.1 hlt with hyx | ⟨rfl, hlt'⟩
      · have hyt : y ∈ t := (List.mem_cons.1 (hp.subset List.mem_cons_self)).resolve_left hyx.ne
        by_cases hxu : x ∈ u
        · -- the word starts with `x`, so that it avoids `y`
          have hyu : y ∉ u := by
            intro hyu
            have hu2 : ∃ u₂, u = x :: u₂ := by
              cases hu with
              | cons _ h => exact absurd (h.subset hxu) hxt
              | cons_cons _ h => exact ⟨_, rfl⟩
            obtain ⟨u₂, rfl⟩ := hu2
            cases hu' with
            | cons _ h => exact hyt' (h.subset hyu)
            | cons_cons _ h => exact lt_irrefl _ hyx
          exact ⟨y, List.mem_cons_of_mem _ hyt, hyu, y :: (x :: t).erase y,
            (List.perm_cons_erase (List.mem_cons_of_mem _ hyt)).symm,
            List.cons_lt_cons_iff.2 (Or.inl hyx), List.sublist_cons_self _ _⟩
        · have hut : u.Sublist t := by
            cases hu with
            | cons _ h => exact h
            | cons_cons _ h => exact absurd List.mem_cons_self hxu
          cases t with
          | nil => simp at hyt
          | cons b t₁ =>
            have hbx : b ≠ x := fun h => hxt (h ▸ List.mem_cons_self)
            rcases lt_or_gt_of_ne hbx with hbx | hbx
            · -- the first two letters can be exchanged
              refine ⟨x, List.mem_cons_self, hxu, b :: x :: t₁, List.Perm.swap _ _ _,
                List.cons_lt_cons_iff.2 (Or.inl hbx), ?_⟩
              rw [List.erase_cons_head]
              exact (List.sublist_cons_self x t₁).cons_cons b
            · -- both words without `x`
              have hyb : y < b := hyx.trans hbx
              have he : (y :: t').erase x = y :: t'.erase x :=
                List.erase_cons_tail (by simpa using hyx.ne)
              have hp' : ((y :: t').erase x).Perm (b :: t₁) := by
                have := hp.erase x
                rwa [List.erase_cons_head] at this
              exact step hp' (he ▸ List.cons_lt_cons_iff.2 (Or.inl hyb)) hut
                (sublist_erase_of_notMem hu' hxu) fun a _ h => h
      · have hp' : t'.Perm t := (List.perm_cons y).1 hp
        by_cases hyu : y ∈ u
        · have hu2 : ∃ u₂, u = y :: u₂ ∧ u₂.Sublist t := by
            cases hu with
            | cons _ h => exact absurd (h.subset hyu) hxt
            | cons_cons _ h => exact ⟨_, rfl, h⟩
          obtain ⟨u₂, rfl, h₂⟩ := hu2
          have h₂' : u₂.Sublist t' := by
            cases hu' with
            | cons _ h => exact absurd (h.subset List.mem_cons_self) hyt'
            | cons_cons _ h => exact h
          refine step hp' hlt' h₂ h₂' fun a ha hau h => ?_
          rcases List.mem_cons.1 h with rfl | h
          · exact hxt ha
          · exact hau h
        · have key : ∀ {s : List V}, u.Sublist (y :: s) → u.Sublist s := fun h => by
            cases h with
            | cons _ h => exact h
            | cons_cons _ h => exact absurd List.mem_cons_self hyu
          exact step hp' hlt' (key hu) (key hu') fun a _ h => h

end Lists

/-! ### Unions of sets of subwords -/

section Connectivity

variable {V : Type*}

/-- Gluing the order complexes of two sets that are closed under passing to smaller elements. -/
theorem isConnBelow_orderComplex_union {X : Type*} [PartialOrder X] {S T : Set X}
    (hS : IsLowerSet S) (hT : IsLowerSet T) {m : ℕ} (h₁ : IsConnBelow (m + 1) (Poly Δ[S]))
    (h₂ : IsConnBelow (m + 1) (Poly Δ[T])) (h : IsConnBelow m (Poly Δ[S ∩ T])) :
    IsConnBelow (m + 1) (Poly Δ[S ∪ T]) := by
  classical
  rw [← fullSub_orderComplex_sup fun x hx hx' y hy hy' =>
    ⟨fun h => hx' (hT h hy), fun h => hy' (hS h hx)⟩]
  refine ConnectedMaps.isConnBelow_poly_sup ⊤ h₁ h₂ ?_
  rwa [fullSub_inf_fullSub]

/-- The complex of the subwords of a nonempty word is contractible. -/
theorem contractibleSpace_subwords {l : List V} (hl : l.Nodup) (hne : l ≠ []) :
    ContractibleSpace (Poly Δ[{u : InjWord V | u.toList.Sublist l}]) := by
  classical
  exact contractibleSpace_poly_top_of_isCone
    (isCone_fullSub_orderComplex (c := (⟨l, hl, hne⟩ : InjWord V)) (List.Sublist.refl l)
      fun t ht => Or.inl ht)

theorem isLowerSet_subwords (l : List V) : IsLowerSet {u : InjWord V | u.toList.Sublist l} :=
  fun _ _ h h' => List.Sublist.trans h h'

/-- Let `w` be a word with `m + 2` letters and `A` a nonempty set of letters of `w`. The nonempty
subwords of `w` that avoid some letter in `A` form an `(m - 1)`-connected complex. -/
theorem isConnBelow_subwords_avoiding [DecidableEq V] {m : ℕ} : ∀ {w : List V} {A : Finset V},
    w.Nodup → w.length = m + 2 → (∀ a ∈ A, a ∈ w) → A.Nonempty →
      IsConnBelow m (Poly Δ[{u : InjWord V | ∃ a ∈ A, u.toList.Sublist (w.erase a)}]) := by
  have hcone : ∀ {m : ℕ} {w : List V} {a : V}, w.Nodup → w.length = m + 2 → a ∈ w → ∀ n,
      IsConnBelow n (Poly Δ[{u : InjWord V | u.toList.Sublist (w.erase a)}]) := by
    intro m w a hw hl ha n
    have hne : w.erase a ≠ [] := fun h => by
      have := List.length_erase_of_mem ha
      rw [h, hl] at this
      simp at this
    have := contractibleSpace_subwords (hw.erase a) hne
    exact IsConnBelow.of_contractibleSpace _
  induction m with
  | zero =>
    rintro w A hw hl hA ⟨a, ha⟩
    obtain ⟨x⟩ := (hcone hw hl (hA a ha) 0).1
    have hsub : {u : InjWord V | u.toList.Sublist (w.erase a)} ⊆
        {u | ∃ a ∈ A, u.toList.Sublist (w.erase a)} := fun u hu => ⟨a, ha, hu⟩
    exact (isConnBelow_zero _).2 ⟨polyInclusion (fullSub_mono _ hsub) x⟩
  | succ m ih =>
    intro w A hw hl hA hne
    induction hne using Finset.Nonempty.cons_induction with
    | singleton a =>
      have hset : {u : InjWord V | ∃ b ∈ ({a} : Finset V), u.toList.Sublist (w.erase b)} =
          {u | u.toList.Sublist (w.erase a)} := by
        ext u
        simp
      rw [hset]
      exact hcone hw hl (hA a (Finset.mem_singleton_self a)) (m + 1)
    | cons a A ha hne ihA =>
      have haw : a ∈ w := hA a (Finset.mem_cons_self a A)
      have hAw : ∀ b ∈ A, b ∈ w := fun b hb => hA b (Finset.mem_cons_of_mem hb)
      have hset : {u : InjWord V | ∃ b ∈ Finset.cons a A ha, u.toList.Sublist (w.erase b)} =
          {u | u.toList.Sublist (w.erase a)} ∪ {u | ∃ b ∈ A, u.toList.Sublist (w.erase b)} := by
        ext u
        simp
      rw [hset]
      have hlow : IsLowerSet {u : InjWord V | ∃ b ∈ A, u.toList.Sublist (w.erase b)} :=
        fun _ _ h ⟨b, hb, h'⟩ => ⟨b, hb, List.Sublist.trans h h'⟩
      refine isConnBelow_orderComplex_union (isLowerSet_subwords _) hlow
        (hcone hw hl haw _) (ihA hAw) ?_
      have hset' : {u : InjWord V | u.toList.Sublist (w.erase a)} ∩
          {u | ∃ b ∈ A, u.toList.Sublist (w.erase b)} =
            {u | ∃ b ∈ A, u.toList.Sublist ((w.erase a).erase b)} := by
        ext u
        constructor
        · rintro ⟨h₁, b, hb, h₂⟩
          exact ⟨b, hb, sublist_erase_of_notMem h₁ fun h =>
            (hw.mem_erase_iff.1 (h₂.subset h)).1 rfl⟩
        · rintro ⟨b, hb, h⟩
          exact ⟨h.trans List.erase_sublist, b, hb,
            h.trans (List.erase_sublist.erase b)⟩
      rw [hset']
      refine ih (hw.erase a) (by rw [List.length_erase_of_mem haw, hl]; rfl) (fun b hb => ?_) hne
      exact hw.mem_erase_iff.2 ⟨fun h => ha (h ▸ hb), hAw b hb⟩

/-- **Initial segments of the lexicographic order.** Let `w₀` be a word with `n ≥ 1` letters, and
let `S` be a nonempty set of words with the letters of `w₀` that contains with a word all smaller
words with these letters. The complex of the nonempty subwords of the words in `S` is
`(n - 2)`-connected. -/
theorem isConnBelow_orderComplex_generated [LinearOrder V] {w₀ : List V} (hw₀ : w₀.Nodup) {m : ℕ}
    (hl : w₀.length = m + 1) (S : Finset (List V)) (hne : S.Nonempty)
    (hS : ∀ w ∈ S, w.Perm w₀) (hS' : ∀ w ∈ S, ∀ w', w'.Perm w₀ → w' < w → w' ∈ S) :
    IsConnBelow m (Poly Δ[{u : InjWord V | ∃ w ∈ S, u.toList.Sublist w}]) := by
  induction S using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert w S hw ih =>
    have hpw : w.Perm w₀ := hS w (Finset.mem_insert_self w S)
    have hnd : w.Nodup := hpw.nodup_iff.2 hw₀
    have hlw : w.length = m + 1 := hpw.length_eq.trans hl
    have hcone (n : ℕ) : IsConnBelow n (Poly Δ[{u : InjWord V | u.toList.Sublist w}]) := by
      have := contractibleSpace_subwords hnd (List.ne_nil_of_length_eq_add_one hlw)
      exact IsConnBelow.of_contractibleSpace _
    have hset : {u : InjWord V | ∃ w' ∈ insert w S, u.toList.Sublist w'} =
        {u | u.toList.Sublist w} ∪ {u | ∃ w' ∈ S, u.toList.Sublist w'} := by
      ext u
      simp
    rw [hset]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have h0 : {u : InjWord V | ∃ w' ∈ (∅ : Finset (List V)), u.toList.Sublist w'} = ∅ := by
        ext u
        simp
      rw [h0, Set.union_empty]
      exact hcone m
    have hSp : ∀ w' ∈ S, w'.Perm w₀ := fun w' h => hS w' (Finset.mem_insert_of_mem h)
    have hmem : ∀ w', w'.Perm w₀ → w' < w → w' ∈ S := fun w' h h' =>
      (Finset.mem_insert.1 (hS' w (Finset.mem_insert_self w S) w' h h')).resolve_left h'.ne
    have ih' := ih hSne hSp fun w₁ h₁ w' h h' => hmem w' h (h'.trans (hw w₁ h₁))
    cases m with
    | zero =>
      obtain ⟨x⟩ := (hcone 0).1
      exact (isConnBelow_zero _).2 ⟨polyInclusion (fullSub_mono _ Set.subset_union_left) x⟩
    | succ m =>
    have hlow : IsLowerSet {u : InjWord V | ∃ w' ∈ S, u.toList.Sublist w'} :=
      fun _ _ h ⟨w', hw', h'⟩ => ⟨w', hw', List.Sublist.trans h h'⟩
    refine isConnBelow_orderComplex_union (isLowerSet_subwords w) hlow (hcone _) ih' ?_
    classical
    -- the letters that can be removed
    let A : Finset V := w.toFinset.filter fun a =>
      ∃ w'' : List V, w''.Perm w ∧ w'' < w ∧ (w.erase a).Sublist w''
    have hA : ∀ {a}, a ∈ A ↔ a ∈ w ∧
        ∃ w'' : List V, w''.Perm w ∧ w'' < w ∧ (w.erase a).Sublist w'' := by simp [A]
    have hset' : {u : InjWord V | u.toList.Sublist w} ∩ {u | ∃ w' ∈ S, u.toList.Sublist w'} =
        {u | ∃ a ∈ A, u.toList.Sublist (w.erase a)} := by
      ext u
      constructor
      · rintro ⟨h₁, w', hw', h₂⟩
        obtain ⟨a, haw, hau, h⟩ := exists_erase_sublist_of_lt hnd
          ((hSp w' hw').trans hpw.symm) (hw w' hw') h₁ h₂
        exact ⟨a, hA.2 ⟨haw, h⟩, sublist_erase_of_notMem h₁ hau⟩
      · rintro ⟨a, ha, h⟩
        obtain ⟨-, w'', h₁, h₂, h₃⟩ := hA.1 ha
        exact ⟨h.trans List.erase_sublist, w'', hmem w'' (h₁.trans hpw) h₂, h.trans h₃⟩
    rw [hset']
    refine isConnBelow_subwords_avoiding hnd hlw (fun a ha => (hA.1 ha).1) ?_
    obtain ⟨w', hw'⟩ := hSne
    obtain ⟨a, haw, -, h⟩ := exists_erase_sublist_of_lt hnd ((hSp w' hw').trans hpw.symm)
      (hw w' hw') (List.nil_sublist w) (List.nil_sublist w')
    exact ⟨a, hA.2 ⟨haw, h⟩⟩

/-- **The poset of the injective words on `n ≥ 1` letters is `(n - 2)`-connected.** -/
theorem isConnBelow_orderComplex_letters_subset (σ : Finset V) (hσ : σ.Nonempty) :
    IsConnBelow (σ.card - 1) (Poly Δ[{u : InjWord V | u.letters ⊆ σ}]) := by
  classical
  let := IsWellOrder.linearOrder (WellOrderingRel (α := V))
  have hl : σ.toList.length = σ.card - 1 + 1 := by
    rw [Finset.length_toList, Nat.sub_add_cancel hσ.card_pos]
  have h := isConnBelow_orderComplex_generated σ.nodup_toList hl σ.toList.permutations.toFinset
    ⟨σ.toList, by simp⟩ (fun w hw => by simpa using hw) fun w _ w' h _ => by simpa using h
  have hset : {u : InjWord V | ∃ w ∈ σ.toList.permutations.toFinset, u.toList.Sublist w} =
      {u | u.letters ⊆ σ} := by
    ext u
    constructor
    · rintro ⟨w, hw, h⟩ a ha
      have hw' : w.Perm σ.toList := by simpa using hw
      exact Finset.mem_toList.1 (hw'.subset (h.subset ha))
    · intro hu
      refine ⟨u.toList ++ (σ \ u.letters).toList, ?_, List.sublist_append_left _ _⟩
      rw [List.mem_toFinset, List.mem_permutations]
      refine (List.perm_ext_iff_of_nodup ?_ σ.nodup_toList).2 fun a => ?_
      · refine List.nodup_append'.2 ⟨u.nodup, Finset.nodup_toList _, fun a ha ha' => ?_⟩
        exact (Finset.mem_sdiff.1 (Finset.mem_toList.1 ha')).2 ha
      · simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff, InjWord.mem_letters]
        exact ⟨fun h => h.elim (fun h => hu h) And.left, fun h => by tauto⟩
  rwa [hset] at h

end Connectivity

end TopComb.InjectiveWords
