module

public import TopComb.Shelling.SelectionLabeling
public import TopComb.Shelling.ChangeOfLabels
public import Mathlib.Combinatorics.Colex

/-!
# A LEX-labeling of the rank selections of the Boolean lattice

Let `α` be a finite linearly ordered set, `1 ≤ k ≤ m < |α|`, and let `P̂` be the poset
`TopComb.SizeSelectionHat α k m` of the subsets `S` of `α` with `k ≤ |S| ≤ m` and of `⊥` and `⊤`.
Consider labelings of the covering relations of `P̂` for which

* the covering relations `⊥ ⋖ S` are ordered as the sets `S`, lexicographically: `S` comes before
  `T` if the least element in which they differ belongs to `S`;
* for each `S` the covering relations `S ⋖ T` are ordered as the elements of `T ∖ S`;
* the covering relations `S ⋖ ⊤` have arbitrary labels.

Labels of covering relations with different lower elements do not have to be related
(`TopComb.IsLexSelectionLabeling`).

## Main results

* `TopComb.IsLexSelectionLabeling.isLexLabeling`: these labelings are LEX-labelings, and the
  lexicographically least chains are those with increasing labels in the EL-labeling
  `TopComb.IsSelectionLabeling`.
* `TopComb.exists_isLexSelectionLabeling`: the sets `S` themselves, in lexicographic order, can be
  used as labels.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.3, p. 222.
-/

@[expose] public section

open CategoryTheory

universe w u

namespace TopComb

open AcyclicCat ArrowChain SizeSelection

variable {α : Type u} [LinearOrder α] {k m : ℕ} {Λ : Type w}

/-- Labelings of the rank selection by sets in lexicographic order; see the head of this file. The
labels of the covering relations `S ⋖ ⊤` are arbitrary. -/
structure IsLexSelectionLabeling [LT Λ]
    (ℓ : SizeSelectionHat α k m → SizeSelectionHat α k m → Λ) : Prop where
  /-- The covering relations `⊥ ⋖ S` are ordered as the sets `S`. -/
  bot (S T : SizeSelection α k m) (hS : ⊥ ⋖ S.hat) (hT : ⊥ ⋖ T.hat) (e : α) (he : e ∈ S.1)
    (he' : e ∉ T.1) (h : ∀ f < e, f ∈ S.1 ↔ f ∈ T.1) : ℓ ⊥ S.hat < ℓ ⊥ T.hat
  /-- The covering relations `S ⋖ T` are ordered as the elements that are added to `S`. -/
  hat (S T T' : SizeSelection α k m) (hT : S.hat ⋖ T.hat) (hT' : S.hat ⋖ T'.hat) (e e' : α)
    (he : e ∈ T.1 \ S.1) (he' : e' ∈ T'.1 \ S.1) (h : e < e') : ℓ S.hat T.hat < ℓ S.hat T'.hat

/-- The sets, in lexicographic order, are possible labels: `⊥ ⋖ S` is labelled by `S`, and `S ⋖ T`
by the set `T ∖ S`, which has one element. The lexicographic order on the finite subsets of `α` is
the opposite of the colexicographic order for the opposite order on `α`. -/
theorem exists_isLexSelectionLabeling (α : Type u) [LinearOrder α] (k m : ℕ) :
    ∃ ℓ : SizeSelectionHat α k m → SizeSelectionHat α k m → (Colex (Finset αᵒᵈ))ᵒᵈ,
      IsLexSelectionLabeling ℓ := by
  let lex : Finset α → (Colex (Finset αᵒᵈ))ᵒᵈ := fun S =>
    OrderDual.toDual (toColex (S.map OrderDual.toDual.toEmbedding))
  have hlex : ∀ (S T : Finset α) (e : α), e ∈ S → e ∉ T → (∀ f ∈ T, f ∉ S → e < f) →
      lex S < lex T := by
    intro S T e he he' h
    refine OrderDual.toDual_lt_toDual.mpr (Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
      ⟨OrderDual.toDual e, ?_, ?_, ?_⟩)
    · simpa using he
    · simpa using he'
    · intro f hf hf'
      exact h (OrderDual.ofDual f) (by simpa using hf) (by simpa using hf')
  let und : SizeSelectionHat α k m → Finset α := fun x =>
    WithBot.recBotCoe ∅ (fun x => WithTop.recTopCoe ∅ (fun S => S.1) x) x
  refine ⟨fun x y => lex (und y \ und x), ⟨fun S T hS hT e he he' h => ?_,
    fun S T T' hT hT' e e' he he' h => ?_⟩⟩
  · refine hlex _ _ e (by simpa [und] using he) (by simpa [und] using he') fun f hf hf' => ?_
    have hf : f ∈ T.1 := by simpa [und] using hf
    have hf' : f ∉ S.1 := by simpa [und] using hf'
    refine lt_of_not_ge fun hle => ?_
    rcases hle.lt_or_eq with hlt | rfl
    · exact hf' ((h f hlt).mpr hf)
    · exact he' hf
  · have key : ∀ (T : SizeSelection α k m) (hT : S.hat ⋖ T.hat) (e f : α), e ∈ T.1 \ S.1 →
        f ∈ T.1 \ S.1 → f = e := by
      intro T hT e f he hf
      obtain ⟨g, hg, hgT⟩ := hat_covBy_hat_iff.mp hT
      rw [Finset.mem_sdiff, ← hgT, Finset.mem_insert] at he hf
      rw [he.1.resolve_right he.2, hf.1.resolve_right hf.2]
    refine hlex _ _ e he (fun h' => h.ne (key T' hT' _ _ he' h')) fun f hf _ => ?_
    rwa [key T' hT' _ _ he' hf]

namespace IsLexSelectionLabeling

variable [Fintype α] [LinearOrder Λ] {ℓ : SizeSelectionHat α k m → SizeSelectionHat α k m → Λ}
  (hℓ : IsLexSelectionLabeling ℓ)

include hℓ

/-- Different covering relations with the same lower element have different labels, so the prefix
condition holds. -/
theorem prefixCondition (hkm : k ≤ m) (hm : m ≤ Fintype.card α) :
    PrefixCondition (edgeLabeling ℓ) := by
  have := SizeSelection.nonempty (α := α) hkm hm
  -- two sets with the same number of elements differ in a least element
  have hbot : ∀ S T : SizeSelection α k m, ⊥ ⋖ S.hat → ⊥ ⋖ T.hat → S ≠ T →
      ℓ ⊥ S.hat ≠ ℓ ⊥ T.hat := by
    intro S T hS hT hne
    have hne' : (symmDiff S.1 T.1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h => hne (Subtype.ext (symmDiff_eq_bot.mp h))
    obtain ⟨he, hmin⟩ := Finset.isLeast_min' _ hne'
    generalize (symmDiff S.1 T.1).min' hne' = e at he hmin
    have hlt : ∀ f < e, f ∈ S.1 ↔ f ∈ T.1 := fun f hf => by
      by_contra hcon
      refine hf.not_ge (hmin (Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr ?_)))
      tauto
    rcases Finset.mem_symmDiff.mp he with he | he
    · exact (hℓ.bot S T hS hT e he.1 he.2 hlt).ne
    · exact (hℓ.bot T S hT hS e he.1 he.2 fun f hf => (hlt f hf).symm).ne'
  have hno : ∀ S T : SizeSelection α k m, S.hat ⋖ T.hat → ¬ S.hat ⋖ ⊤ := by
    intro S T hT hS
    obtain ⟨e, he, heT⟩ := hat_covBy_hat_iff.mp hT
    have h₁ := (hat_covBy_top_iff hm).mp hS
    have h₂ := Finset.card_insert_of_notMem he
    have h₃ := T.2.2
    rw [← heT] at h₃
    omega
  refine prefixCondition_of_injective fun x y y' hy hy' e => ?_
  rcases hat_cases x with rfl | rfl | ⟨S, rfl⟩
  · rcases hat_cases y with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hy.lt).elim
    · exact (not_bot_covBy_top hy).elim
    · rcases hat_cases y' with rfl | rfl | ⟨T', rfl⟩
      · exact (not_lt_bot hy'.lt).elim
      · exact (not_bot_covBy_top hy').elim
      · by_contra hne
        exact hbot T T' hy hy' (fun h => hne (congrArg SizeSelection.hat h)) e
  · exact (not_top_lt hy.lt).elim
  · rcases hat_cases y with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hy.lt).elim
    · rcases hat_cases y' with rfl | rfl | ⟨T', rfl⟩
      · exact (not_lt_bot hy'.lt).elim
      · rfl
      · exact (hno S T' hy' hy).elim
    · rcases hat_cases y' with rfl | rfl | ⟨T', rfl⟩
      · exact (not_lt_bot hy'.lt).elim
      · exact (hno S T hy hy').elim
      · obtain ⟨f, hf, hfT⟩ := hat_covBy_hat_iff.mp hy
        obtain ⟨f', hf', hfT'⟩ := hat_covBy_hat_iff.mp hy'
        have h₁ : f ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hfT ▸ Finset.mem_insert_self _ _, hf⟩
        have h₂ : f' ∈ T'.1 \ S.1 :=
          Finset.mem_sdiff.mpr ⟨hfT' ▸ Finset.mem_insert_self _ _, hf'⟩
        rcases lt_trichotomy f f' with h | rfl | h
        · exact ((hℓ.hat S T T' hy hy' f f' h₁ h₂ h).ne e).elim
        · exact congrArg SizeSelection.hat (Subtype.ext (hfT.symm.trans hfT'))
        · exact ((hℓ.hat S T' T hy' hy f' f h₂ h₁ h).ne' e).elim

/-- **The lexicographic labeling of the rank selection is a LEX-labeling.** The lexicographically
least chains are the chains with increasing labels in the EL-labeling. -/
theorem isLexLabeling (hkm : k ≤ m) (hm : m ≤ Fintype.card α)
    {ℓ₀ : SizeSelectionHat α k m → SizeSelectionHat α k m → α} (hℓ₀ : IsSelectionLabeling ℓ₀) :
    IsLexLabeling (edgeLabeling ℓ) ∧ ∀ ⦃x z : SizeSelectionHat α k m⦄ (c : ArrowChain x z),
      c.IsSaturated → (IsLexLeast (edgeLabeling ℓ) c ↔ IsIncreasing (edgeLabeling ℓ₀) c) := by
  have := SizeSelection.nonempty (α := α) hkm hm
  refine (hℓ₀.isELLabeling hkm hm).isLexLabeling_of_pairs
    (isLexTotal_iff_prefixCondition.mpr (hℓ.prefixCondition hkm hm))
      fun x y z f hf g hg hf' hg' hl => ?_
  have hxy := (indecomposable_iff_covBy f).mp hf'
  have hyz := (indecomposable_iff_covBy g).mp hg'
  -- a chain through another element cannot have a smaller first label
  have key : ∀ y', x ⋖ y' → y' ⋖ z → ¬ ℓ x y' < ℓ x y := by
    intro y' h₁ h₂ hlt
    have hne : covCons h₁ (covCons h₂ (.nil z)) ≠ cons f hf (single g hg) := fun h => by
      obtain rfl : y' = y := (cons.inj h).1
      exact lt_irrefl _ hlt
    refine (hl _ ?_ (Subsingleton.elim _ _) hne).asymm (lexPrec_cons_cons.mpr (Or.inl hlt))
    exact (isSaturated_covCons _ _).mpr ((isSaturated_covCons _ _).mpr trivial)
  rw [edgeLabeling_apply, edgeLabeling_apply]
  by_contra hcon
  -- the label `q` of the second step in the EL-labeling can be exchanged with that of the first
  rcases hat_cases y with rfl | rfl | ⟨S, rfl⟩
  · exact (not_lt_bot hxy.lt).elim
  · exact (not_top_lt hyz.lt).elim
  have hq : ℓ₀ S.hat z ∉ S.1 ∧ ∀ (R : SizeSelection α k m) (p : α), p ∈ S.1 →
      R.1 = insert (ℓ₀ S.hat z) (S.1.erase p) → R.hat ⋖ z := by
    rcases hat_cases z with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hyz.lt).elim
    · have h := (hℓ₀.top S hyz).1
      refine ⟨h, fun R p hp hR => (hat_covBy_top_iff hm).mpr ?_⟩
      rw [hR, Finset.card_insert_of_notMem fun h' => h (Finset.mem_of_mem_erase h'),
        Finset.card_erase_add_one hp]
      exact (hat_covBy_top_iff hm).mp hyz
    · obtain ⟨q, hq, hqT⟩ := hat_covBy_hat_iff.mp hyz
      rw [hℓ₀.apply_hat hq hqT]
      refine ⟨hq, fun R p hp hR => hat_covBy_hat_iff.mpr ⟨p, ?_, ?_⟩⟩
      · rw [hR, Finset.mem_insert, not_or]
        exact ⟨fun h => hq (h ▸ hp), Finset.notMem_erase _ _⟩
      · rw [hR, Finset.insert_comm, Finset.insert_erase hp, hqT]
  generalize ℓ₀ S.hat z = q at hq hcon
  obtain ⟨hqS, hR⟩ := hq
  rcases hat_cases x with rfl | rfl | ⟨S', rfl⟩
  · have hS := bot_covBy_hat_iff.mp hxy
    have hp := (hℓ₀.bot S hxy).1
    generalize ℓ₀ ⊥ S.hat = p at hp hcon
    have hqp : q < p := lt_of_le_of_ne (not_lt.mp hcon) fun h => hqS (h ▸ hp)
    have hc : (insert q (S.1.erase p)).card = k := by
      rw [Finset.card_insert_of_notMem fun h' => hqS (Finset.mem_of_mem_erase h'),
        Finset.card_erase_add_one hp, hS]
    let R : SizeSelection α k m := ⟨insert q (S.1.erase p), hc.ge, hc.trans_le hkm⟩
    refine key R.hat (bot_covBy_hat_iff.mpr hc) (hR R p hp rfl)
      (hℓ.bot R S (bot_covBy_hat_iff.mpr hc) hxy q (Finset.mem_insert_self _ _) hqS
        fun f hf => ?_)
    simp only [R, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => (h.resolve_left hf.ne).2, fun h => Or.inr ⟨(hf.trans hqp).ne, h⟩⟩
  · exact (not_top_lt hxy.lt).elim
  · obtain ⟨p, hp, hpS⟩ := hat_covBy_hat_iff.mp hxy
    rw [hℓ₀.apply_hat hp hpS] at hcon
    have hpS' : p ∈ S.1 := hpS ▸ Finset.mem_insert_self _ _
    have hqp : q < p := lt_of_le_of_ne (not_lt.mp hcon) fun h => hqS (h ▸ hpS')
    have hqS' : q ∉ S'.1 := fun h => hqS (hpS ▸ Finset.mem_insert_of_mem h)
    have he : S.1.erase p = S'.1 := by rw [← hpS, Finset.erase_insert hp]
    have hc : (insert q S'.1).card = S.1.card := by
      rw [Finset.card_insert_of_notMem hqS', ← hpS, Finset.card_insert_of_notMem hp]
    let R : SizeSelection α k m := ⟨insert q S'.1, hc ▸ S.2.1, hc ▸ S.2.2⟩
    have hR' : S'.hat ⋖ R.hat := hat_covBy_hat_iff.mpr ⟨q, hqS', rfl⟩
    exact key R.hat hR' (hR R p hpS' (by rw [he])) (hℓ.hat S' R S hR' hxy q p
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hqS'⟩)
      (Finset.mem_sdiff.mpr ⟨hpS', hp⟩) hqp)

end IsLexSelectionLabeling

end TopComb
