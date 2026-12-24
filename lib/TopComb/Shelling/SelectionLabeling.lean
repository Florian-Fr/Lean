module

public import TopComb.Shelling.BooleanLabeling

/-!
# An EL-labeling of the rank selections of the Boolean lattice

Let `α` be a finite linearly ordered set and `1 ≤ k ≤ m < |α|`. Let `P` be the poset of the subsets
`S` of `α` with `k ≤ |S| ≤ m` (`TopComb.SizeSelection`), and let `P̂` be `P` with a least element
`⊥` and a greatest element `⊤` added (`TopComb.SizeSelectionHat`). The covering relations of `P̂`
are labelled by elements of `α` (`TopComb.IsSelectionLabeling`):

* `S ⋖ T` for `S, T` in `P` by the element of `T ∖ S`;
* `⊥ ⋖ S` by the greatest element of `S`;
* `S ⋖ ⊤` by the least element that is not in `S`.

## Main results

* `TopComb.IsSelectionLabeling.isELLabeling`: this is an EL-labeling. Different maximal chains may
  have the same labels; for instance for `α = {1, 2, 3, 4}` and `k = m = 2` the chains through
  `{2, 4}` and `{3, 4}` both have the labels `4, 1`.
* `TopComb.IsSelectionLabeling.exists_equiv_decreasing`: the maximal chains with weakly decreasing
  labels correspond to the pairs `S ⊆ U` of sets with `k` and `m` elements such that the elements of
  `U ∖ S` are smaller than the greatest element of `S` and greater than the least element outside
  `U`, which for `k = m` is replaced by the condition that the greatest element of `S` is greater
  than the least element outside `S` (`TopComb.IsDecreasingPair`).
* `TopComb.nonempty_homotopyEquiv_sphereWedge_sizeSelection`: the order complex of `P` is homotopy
  equivalent to a wedge of spheres of dimension `m - k` that are indexed by these pairs.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Example 12.10 (2),
  pp. 218–219.
-/

@[expose] public section

open CategoryTheory TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe w u

namespace TopComb

open AcyclicCat ArrowChain

/-- The poset of the subsets of `α` with at least `k` and at most `m` elements. -/
abbrev SizeSelection (α : Type u) (k m : ℕ) : Type u :=
  {S : Finset α // k ≤ S.card ∧ S.card ≤ m}

/-- The poset `TopComb.SizeSelection α k m` with a least and a greatest element added. -/
abbrev SizeSelectionHat (α : Type u) (k m : ℕ) : Type u := WithBot (WithTop (SizeSelection α k m))

namespace SizeSelection

variable {α : Type u} {k m : ℕ}

/-- A set as an element of the poset with added `⊥` and `⊤`. -/
abbrev hat (S : SizeSelection α k m) : SizeSelectionHat α k m :=
  ((S : WithTop (SizeSelection α k m)) : WithBot (WithTop (SizeSelection α k m)))

theorem hat_cases (x : SizeSelectionHat α k m) : x = ⊥ ∨ x = ⊤ ∨ ∃ S : SizeSelection α k m,
    x = S.hat := by
  induction x using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe x => exact Or.inr (Or.inr ⟨x, rfl⟩)

instance [Finite α] : Finite (SizeSelectionHat α k m) :=
  inferInstanceAs (Finite (Option (Option (SizeSelection α k m))))

theorem hat_le_hat_iff {S T : SizeSelection α k m} : S.hat ≤ T.hat ↔ S.1 ⊆ T.1 := by
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe]
  rfl

theorem hat_injective : Function.Injective (hat : SizeSelection α k m → _) := fun _ _ h =>
  WithTop.coe_injective (WithBot.coe_injective h)

theorem hat_ne_bot (S : SizeSelection α k m) : S.hat ≠ ⊥ := WithBot.coe_ne_bot

theorem hat_ne_top (S : SizeSelection α k m) : S.hat ≠ ⊤ := fun h =>
  WithTop.coe_ne_top (WithBot.coe_injective h)

/-- The covering relations between sets add one element. -/
theorem hat_covBy_hat_iff [DecidableEq α] {S T : SizeSelection α k m} :
    S.hat ⋖ T.hat ↔ ∃ e ∉ S.1, insert e S.1 = T.1 := by
  rw [WithBot.coe_covBy_coe, WithTop.coe_covBy_coe]
  constructor
  · intro h
    obtain ⟨e, he, heS⟩ := Finset.exists_of_ssubset (Subtype.coe_lt_coe.mpr h.lt)
    have hsub : insert e S.1 ⊆ T.1 := Finset.insert_subset he (Subtype.coe_lt_coe.mpr h.lt).1
    let R : SizeSelection α k m := ⟨insert e S.1,
      S.2.1.trans (Finset.card_le_card (Finset.subset_insert _ _)),
      (Finset.card_le_card hsub).trans T.2.2⟩
    have hSR : S < R := Subtype.coe_lt_coe.mp (Finset.ssubset_insert heS)
    exact ⟨e, heS, congrArg Subtype.val
      ((show R ≤ T from hsub).eq_of_not_lt fun h' => h.2 hSR h')⟩
  · rintro ⟨e, he, h⟩
    have h' : S.1 ⋖ T.1 := Finset.covBy_iff_exists_insert.mpr ⟨e, he, h⟩
    exact ⟨h'.lt, fun R h₁ h₂ => h'.2 (c := R.1) h₁ h₂⟩

/-- The sets that cover `⊥` are those with `k` elements. -/
theorem bot_covBy_hat_iff {S : SizeSelection α k m} : ⊥ ⋖ S.hat ↔ S.1.card = k := by
  classical
  rw [WithBot.bot_covBy_coe]
  constructor
  · intro h
    by_contra hne
    have hk : k < S.1.card := lt_of_le_of_ne S.2.1 (Ne.symm hne)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
    have hc := Finset.card_erase_of_mem he
    let R : SizeSelection α k m := ⟨S.1.erase e, by omega, by have := S.2.2; omega⟩
    have hRS : R ≤ S := Finset.erase_subset e S.1
    have h' : S ≤ R := WithTop.coe_le_coe.mp (h (b := (R : WithTop _))
      (WithTop.coe_le_coe.mpr hRS))
    exact Finset.notMem_erase e S.1 (h' he)
  · intro h x hx
    induction x using WithTop.recTopCoe with
    | top => exact (WithTop.not_top_le_coe _ hx).elim
    | coe R =>
      have hR : R ≤ S := WithTop.coe_le_coe.mp hx
      have h' : S = R := Subtype.ext
        (Finset.eq_of_subset_of_card_le hR (h.trans_le R.2.1)).symm
      exact WithTop.coe_le_coe.mpr h'.le

/-- The sets that are covered by `⊤` are those with `m` elements. -/
theorem hat_covBy_top_iff [Fintype α] (hm : m ≤ Fintype.card α) {S : SizeSelection α k m} :
    S.hat ⋖ ⊤ ↔ S.1.card = m := by
  classical
  have h₀ : S.hat ⋖ ⊤ ↔ IsMax S := WithBot.coe_covBy_coe.trans WithTop.coe_covBy_top
  rw [h₀]
  constructor
  · intro h
    by_contra hne
    have hlt : S.1.card < m := lt_of_le_of_ne S.2.2 hne
    obtain ⟨e, he⟩ : ∃ e, e ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.eq_univ_of_forall hcon, Finset.card_univ] at hlt
      omega
    have hc := Finset.card_insert_of_notMem he
    let R : SizeSelection α k m := ⟨insert e S.1, by have := S.2.1; omega, by omega⟩
    exact he (h (b := R) (Finset.subset_insert e S.1) (Finset.mem_insert_self e S.1))
  · intro h R hR
    have h' : S = R := Subtype.ext (Finset.eq_of_subset_of_card_le hR (R.2.2.trans h.ge))
    exact h'.ge

theorem nonempty [Fintype α] (hkm : k ≤ m) (hm : m ≤ Fintype.card α) :
    Nonempty (SizeSelection α k m) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
    (hkm.trans hm)
  exact ⟨S, hS.ge, hS.trans_le hkm⟩

theorem not_bot_covBy_top [Nonempty (SizeSelection α k m)] :
    ¬ (⊥ : SizeSelectionHat α k m) ⋖ ⊤ := fun h =>
  h.2 (bot_lt_iff_ne_bot.mpr (hat_ne_bot (Classical.arbitrary _)))
    (lt_top_iff_ne_top.mpr (hat_ne_top (Classical.arbitrary _)))

end SizeSelection

open SizeSelection

variable {α : Type u} [LinearOrder α] {k m : ℕ}

/-- A finite set with at least `k` elements has a subset of its `k` smallest elements. -/
theorem exists_initial_subset {U : Finset α} (hk : k ≤ U.card) :
    ∃ K ⊆ U, K.card = k ∧ ∀ e ∈ K, ∀ f ∈ U, f ∉ K → e < f := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨K, hKU, hK, h⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (U \ K).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hKU]
      omega
    obtain ⟨he, hmin⟩ := Finset.isLeast_min' _ hne
    generalize (U \ K).min' hne = e at he hmin
    have he' := Finset.mem_sdiff.mp he
    refine ⟨insert e K, Finset.insert_subset he'.1 hKU, by
      rw [Finset.card_insert_of_notMem he'.2, hK], fun f hf g hg hg' => ?_⟩
    rw [Finset.mem_insert, not_or] at hg'
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact lt_of_le_of_ne (hmin (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hg, hg'.2⟩)))
        (Ne.symm hg'.1)
    · exact h f hf g hg hg'.2

/-- **The labels of the rank selection**: `⊥ ⋖ S` is labelled by the greatest element of `S`, the
covering relation `S ⋖ T` by the element of `T ∖ S`, and `S ⋖ ⊤` by the least element outside `S`.
-/
structure IsSelectionLabeling [Fintype α]
    (ℓ : SizeSelectionHat α k m → SizeSelectionHat α k m → α) : Prop where
  /-- The label of `⊥ ⋖ S`. -/
  bot (S : SizeSelection α k m) (h : ⊥ ⋖ S.hat) : IsGreatest (S.1 : Set α) (ℓ ⊥ S.hat)
  /-- The label of `S ⋖ T`. -/
  hat (S T : SizeSelection α k m) (h : S.hat ⋖ T.hat) : ℓ S.hat T.hat ∈ T.1 \ S.1
  /-- The label of `S ⋖ ⊤`. -/
  top (S : SizeSelection α k m) (h : S.hat ⋖ ⊤) : IsLeast ((S.1 : Set α)ᶜ) (ℓ S.hat ⊤)

/-- For `1 ≤ k` and `m < |α|` the labels exist: the sets with `k` elements are not empty, and the
sets with `m` elements are not all of `α`. -/
theorem exists_isSelectionLabeling [Fintype α] (hk : 1 ≤ k) (hm : m < Fintype.card α) :
    ∃ ℓ : SizeSelectionHat α k m → SizeSelectionHat α k m → α, IsSelectionLabeling ℓ := by
  have hα : Nonempty α := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hm)
  have h : ∀ x y : SizeSelectionHat α k m, ∃ e : α,
      (∀ S : SizeSelection α k m, x = ⊥ → y = S.hat → IsGreatest (S.1 : Set α) e) ∧
      (∀ S T : SizeSelection α k m, x = S.hat → y = T.hat → x ⋖ y → e ∈ T.1 \ S.1) ∧
      ∀ S : SizeSelection α k m, x = S.hat → y = ⊤ → IsLeast ((S.1 : Set α)ᶜ) e := by
    intro x y
    rcases hat_cases x with rfl | rfl | ⟨S, rfl⟩
    · rcases hat_cases y with rfl | rfl | ⟨T, rfl⟩
      · exact ⟨hα.some, fun S _ h => (hat_ne_bot S h.symm).elim,
          fun S _ h => (hat_ne_bot S h.symm).elim, fun S h => (hat_ne_bot S h.symm).elim⟩
      · exact ⟨hα.some, fun S _ h => (hat_ne_top S h.symm).elim,
          fun S _ h => (hat_ne_bot S h.symm).elim, fun S h => (hat_ne_bot S h.symm).elim⟩
      · have hne : T.1.Nonempty := Finset.card_pos.mp (hk.trans T.2.1)
        refine ⟨T.1.max' hne, fun S _ h => ?_, fun S _ h => (hat_ne_bot S h.symm).elim,
          fun S h => (hat_ne_bot S h.symm).elim⟩
        obtain rfl := hat_injective h
        exact Finset.isGreatest_max' _ hne
    · exact ⟨hα.some, fun _ h => (WithBot.coe_ne_bot h).elim,
        fun S _ h => (hat_ne_top S h.symm).elim, fun S h => (hat_ne_top S h.symm).elim⟩
    · rcases hat_cases y with rfl | rfl | ⟨T, rfl⟩
      · exact ⟨hα.some, fun _ h => (hat_ne_bot S h).elim,
          fun _ T _ h => (hat_ne_bot T h.symm).elim, fun _ _ h => (WithBot.bot_ne_coe h).elim⟩
      · have hne : (S.1ᶜ : Finset α).Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl]
          have := S.2.2
          omega
        refine ⟨(S.1ᶜ).min' hne, fun _ h => (hat_ne_bot S h).elim,
          fun _ T _ h => (hat_ne_top T h.symm).elim, fun S' h _ => ?_⟩
        obtain rfl := hat_injective h
        rw [← Finset.coe_compl]
        exact Finset.isLeast_min' _ hne
      · by_cases h : S.hat ⋖ T.hat
        · obtain ⟨e, he, heT⟩ := hat_covBy_hat_iff.mp h
          refine ⟨e, fun _ h => (hat_ne_bot S h).elim, fun S' T' h h' _ => ?_,
            fun _ _ h => (hat_ne_top T h).elim⟩
          obtain rfl := hat_injective h
          obtain rfl := hat_injective h'
          exact Finset.mem_sdiff.mpr ⟨heT ▸ Finset.mem_insert_self _ _, he⟩
        · exact ⟨hα.some, fun _ h => (hat_ne_bot S h).elim, fun _ _ _ _ h' => (h h').elim,
            fun _ _ h => (hat_ne_top T h).elim⟩
  choose ℓ h₁ h₂ h₃ using h
  exact ⟨ℓ, fun S _ => h₁ _ _ S rfl rfl, fun S T h => h₂ _ _ S T rfl rfl h,
    fun S _ => h₃ _ _ S rfl rfl⟩

/-- **Decreasing pairs.** The sets `S ⊆ U` with `k` and `m` elements are a decreasing pair if every
element of `U ∖ S` is smaller than the greatest element of `S` and greater than the least element
outside `U`, and if the greatest element of `S` is greater than the least element outside `U`. For
`k < m` the last condition follows from the others. -/
def IsDecreasingPair (k m : ℕ) (S U : Finset α) : Prop :=
  S.card = k ∧ U.card = m ∧ S ⊆ U ∧ (∀ e ∈ U \ S, ∃ f ∈ S, e < f) ∧
    (∀ e ∈ U \ S, ∃ f, f ∉ U ∧ f < e) ∧ ∃ f ∈ S, ∃ e, e ∉ U ∧ e < f

namespace IsSelectionLabeling

variable [Fintype α] {ℓ : SizeSelectionHat α k m → SizeSelectionHat α k m → α}
  (hℓ : IsSelectionLabeling ℓ)

include hℓ

theorem apply_hat {S T : SizeSelection α k m} {e : α} (he : e ∉ S.1) (h : insert e S.1 = T.1) :
    ℓ S.hat T.hat = e := by
  have h' := Finset.mem_sdiff.mp (hℓ.hat S T (hat_covBy_hat_iff.mpr ⟨e, he, h⟩))
  rw [← h] at h'
  exact (Finset.mem_insert.mp h'.1).resolve_right h'.2

/-- A maximal chain that begins at a set `S`, and ends at a set that contains `e ∉ S` or at `⊤`, has
a label that is at most `e`: this is the label `e` or that of the last step to `⊤`. -/
theorem exists_label_le {y z : SizeSelectionHat α k m} {d : ArrowChain y z} (hd : d.IsSaturated)
    {S : SizeSelection α k m} (hS : y = S.hat) {e : α} (he : e ∉ S.1)
    (hz : z = ⊤ ∨ ∃ U : SizeSelection α k m, z = U.hat ∧ e ∈ U.1) :
    ∃ l ∈ d.labels (edgeLabeling ℓ), l ≤ e := by
  induction d generalizing S with
  | nil =>
    subst hS
    rcases hz with h | ⟨U, h, heU⟩
    · exact (hat_ne_top S h).elim
    · obtain rfl := hat_injective h
      exact (he heU).elim
  | @cons y y' z f hf d ih =>
    subst hS
    have hcov := (indecomposable_iff_covBy f).mp hd.1
    rcases hat_cases y' with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hcov.lt).elim
    · exact ⟨_, List.mem_cons_self, (hℓ.top S hcov).2 he⟩
    · by_cases heT : e ∈ T.1
      · obtain ⟨g, hg, hgT⟩ := hat_covBy_hat_iff.mp hcov
        obtain rfl : e = g := (Finset.mem_insert.mp (hgT ▸ heT)).resolve_right he
        exact ⟨_, List.mem_cons_self, (hℓ.apply_hat hg hgT).le⟩
      · obtain ⟨l, hl, hle⟩ := ih hd.2 rfl heT hz
        exact ⟨l, List.mem_cons_of_mem _ hl, hle⟩

/-- **The labeling of the rank selection is an EL-labeling.** -/
theorem isELLabeling (hkm : k ≤ m) (hm : m ≤ Fintype.card α) : IsELLabeling (edgeLabeling ℓ) := by
  have hne := SizeSelection.nonempty (α := α) hkm hm
  refine isELLabeling_of_first_step fun x z hxz => ?_
  -- the set `U` of all elements that may be used
  obtain ⟨U, hU, hUz, hUtop, hzU⟩ : ∃ U : Finset α, k ≤ U.card ∧
      (∀ S : SizeSelection α k m, S.hat ≤ z ↔ S.1 ⊆ U) ∧ (z = ⊤ → U = Finset.univ) ∧
      ∀ e ∈ U, z = ⊤ ∨ ∃ T : SizeSelection α k m, z = T.hat ∧ e ∈ T.1 := by
    rcases hat_cases z with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hxz).elim
    · exact ⟨Finset.univ, by rw [Finset.card_univ]; exact hkm.trans hm,
        fun S => iff_of_true le_top (Finset.subset_univ _), fun _ => rfl, fun _ _ => Or.inl rfl⟩
    · exact ⟨T.1, T.2.1, fun S => hat_le_hat_iff, fun h => (hat_ne_top T h).elim,
        fun e he => Or.inr ⟨T, rfl, he⟩⟩
  rcases hat_cases x with rfl | rfl | ⟨S, rfl⟩
  · -- chains that begin at `⊥`: the first step is the set `K` of the `k` smallest elements of `U`
    obtain ⟨K, hKU, hK, hinit⟩ := exists_initial_subset hU
    let K' : SizeSelection α k m := ⟨K, hK.ge, hK.trans_le hkm⟩
    have hcov : ⊥ ⋖ K'.hat := bot_covBy_hat_iff.mpr hK
    have hmem : ℓ ⊥ K'.hat ∈ K := (hℓ.bot K' hcov).1
    refine ⟨K'.hat, hcov, (hUz K').mpr hKU, fun b hb hbz => ?_, fun b hb hbz hne' => ?_⟩
    · rcases hat_cases b with rfl | rfl | ⟨T, rfl⟩
      · exact (not_lt_bot hb.lt).elim
      · refine hinit _ hmem _ ?_ (hℓ.top K' hb).1
        rw [hUtop (top_le_iff.mp hbz)]
        exact Finset.mem_univ _
      · obtain ⟨e, he, heT⟩ := hat_covBy_hat_iff.mp hb
        rw [hℓ.apply_hat he heT]
        exact hinit _ hmem _ ((hUz T).mp hbz (heT ▸ Finset.mem_insert_self _ _)) he
    · rcases hat_cases b with rfl | rfl | ⟨T, rfl⟩
      · exact (not_lt_bot hb.lt).elim
      · exact (not_bot_covBy_top hb).elim
      · have hT : T.1.card = k := bot_covBy_hat_iff.mp hb
        have hTK : T.1 ≠ K := fun h => hne' (congrArg SizeSelection.hat
          (Subtype.ext h : T = K'))
        obtain ⟨f, hfT, hfK⟩ := Finset.not_subset.mp fun h =>
          hTK (Finset.eq_of_subset_of_card_le h (hK.trans hT.symm).le)
        obtain ⟨e, heK, heT⟩ := Finset.not_subset.mp fun h =>
          hTK (Finset.eq_of_subset_of_card_le h (hT.trans hK.symm).le).symm
        have hfU : f ∈ U := (hUz T).mp hbz hfT
        have hf := (hℓ.bot T hb).2 (Finset.mem_coe.mpr hfT)
        refine ⟨(hinit _ hmem _ hfU hfK).trans_le hf, fun d hd => ?_⟩
        obtain ⟨l, hl, hle⟩ := hℓ.exists_label_le hd rfl heT (hzU e (hKU heK))
        exact ⟨l, hl, not_lt.mpr (hle.trans ((hinit e heK f hfU hfK).le.trans hf))⟩
  · exact (not_top_lt hxz).elim
  · have hSU : S.1 ⊆ U := (hUz S).mp hxz.le
    by_cases hSz : S.1.card = m ∧ z = ⊤
    · -- the last step
      obtain ⟨hS, rfl⟩ := hSz
      refine ⟨⊤, (hat_covBy_top_iff hm).mpr hS, le_rfl, fun b hb => (not_top_lt hb.lt).elim,
        fun b hb _ hne' => ?_⟩
      rcases hat_cases b with rfl | rfl | ⟨T, rfl⟩
      · exact (not_lt_bot hb.lt).elim
      · exact (hne' rfl).elim
      · obtain ⟨e, he, heT⟩ := hat_covBy_hat_iff.mp hb
        have h₁ := Finset.card_insert_of_notMem he
        have h₂ := T.2.2
        rw [← heT] at h₂
        omega
    · -- the first step adds the least element of `U ∖ S`
      have hS : S.1.card < m ∧ (U \ S.1).Nonempty := by
        rw [Finset.sdiff_nonempty]
        rcases hat_cases z with rfl | rfl | ⟨T, rfl⟩
        · exact (not_lt_bot hxz).elim
        · have hSm : S.1.card < m := lt_of_le_of_ne S.2.2 fun h => hSz ⟨h, rfl⟩
          refine ⟨hSm, fun h => ?_⟩
          rw [hUtop rfl] at h
          have := Finset.card_le_card h
          rw [Finset.card_univ] at this
          omega
        · have hST : S.1 ⊂ T.1 := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hat_le_hat_iff.mp hxz.le, fun h => ?_⟩
            exact hxz.ne (congrArg SizeSelection.hat (Subtype.ext h))
          exact ⟨(Finset.card_lt_card hST).trans_le T.2.2,
            fun h => hST.2 (((hUz T).mp le_rfl).trans h)⟩
      obtain ⟨hSm, hne''⟩ := hS
      obtain ⟨he, hmin⟩ := Finset.isLeast_min' _ hne''
      generalize (U \ S.1).min' hne'' = e at he hmin
      obtain ⟨heU, heS⟩ := Finset.mem_sdiff.mp he
      have hlt : ∀ f ∈ U, f ∉ S.1 → f ≠ e → e < f := fun f hf hf' hne =>
        lt_of_le_of_ne (hmin (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hf, hf'⟩))) hne.symm
      have hc := Finset.card_insert_of_notMem heS
      let T₀ : SizeSelection α k m := ⟨insert e S.1, by have := S.2.1; omega, by omega⟩
      have hℓ₀ : ℓ S.hat T₀.hat = e := hℓ.apply_hat heS rfl
      refine ⟨T₀.hat, hat_covBy_hat_iff.mpr ⟨e, heS, rfl⟩,
        (hUz T₀).mpr (Finset.insert_subset heU hSU), fun b hb hbz => ?_, fun b hb hbz hne' => ?_⟩
      · rw [hℓ₀]
        rcases hat_cases b with rfl | rfl | ⟨T, rfl⟩
        · exact (not_lt_bot hb.lt).elim
        · have h' : ℓ T₀.hat ⊤ ∉ insert e S.1 := (hℓ.top T₀ hb).1
          rw [Finset.mem_insert, not_or] at h'
          exact hlt _ (hUtop (top_le_iff.mp hbz) ▸ Finset.mem_univ _) h'.2 h'.1
        · obtain ⟨f, hf, hfT⟩ := hat_covBy_hat_iff.mp hb
          rw [hℓ.apply_hat hf hfT]
          have hf' : f ∉ insert e S.1 := hf
          rw [Finset.mem_insert, not_or] at hf'
          exact hlt _ ((hUz T).mp hbz (hfT ▸ Finset.mem_insert_self _ _)) hf'.2 hf'.1
      · rw [hℓ₀]
        rcases hat_cases b with rfl | rfl | ⟨T, rfl⟩
        · exact (not_lt_bot hb.lt).elim
        · exact (hSm.ne ((hat_covBy_top_iff hm).mp hb)).elim
        · obtain ⟨f, hf, hfT⟩ := hat_covBy_hat_iff.mp hb
          have hfe : f ≠ e := by
            rintro rfl
            exact hne' (congrArg SizeSelection.hat (Subtype.ext hfT.symm : T = T₀))
          have hef := hlt f ((hUz T).mp hbz (hfT ▸ Finset.mem_insert_self _ _)) hf hfe
          rw [hℓ.apply_hat hf hfT]
          refine ⟨hef, fun d hd => ?_⟩
          have heT : e ∉ T.1 := by
            rw [← hfT, Finset.mem_insert, not_or]
            exact ⟨hfe.symm, heS⟩
          obtain ⟨l, hl, hle⟩ := hℓ.exists_label_le hd rfl heT (hzU e heU)
          exact ⟨l, hl, not_lt.mpr (hle.trans hef.le)⟩

omit hℓ [Fintype α] [LinearOrder α] in
theorem _root_.TopComb.SizeSelection.hat_ne_hat_of_not_subset {S T : SizeSelection α k m}
    (h : ¬ T.1 ⊆ S.1) :
    S.hat ≠ T.hat := fun h' => h (hat_injective h' ▸ Finset.Subset.rfl)

/-- The labels of a maximal chain from the set `S` to the set `U` are the elements of `U ∖ S`. -/
theorem mem_labels_iff {y z : SizeSelectionHat α k m} {d : ArrowChain y z} (hd : d.IsSaturated)
    {S U : SizeSelection α k m} (hS : y = S.hat) (hU : z = U.hat) {e : α} :
    e ∈ d.labels (edgeLabeling ℓ) ↔ e ∈ U.1 ∧ e ∉ S.1 := by
  induction d generalizing S with
  | nil =>
    obtain rfl := hat_injective (hS.symm.trans hU)
    simp
  | @cons y y' z f hf d ih =>
    subst hS
    have hcov := (indecomposable_iff_covBy f).mp hd.1
    have hle := d.le
    rcases hat_cases y' with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hcov.lt).elim
    · exact (hat_ne_top U (hU ▸ top_le_iff.mp hle)).elim
    · obtain ⟨g, hg, hgT⟩ := hat_covBy_hat_iff.mp hcov
      rw [labels_cons, List.mem_cons, ih hd.2 rfl hU, edgeLabeling_apply, hℓ.apply_hat hg hgT,
        ← hgT, Finset.mem_insert, not_or]
      have hgU : g ∈ U.1 := hat_le_hat_iff.mp (hU ▸ hle) (hgT ▸ Finset.mem_insert_self _ _)
      constructor
      · rintro (rfl | h)
        exacts [⟨hgU, hg⟩, ⟨h.1, h.2.2⟩]
      · exact fun h => or_iff_not_imp_left.mpr fun h' => ⟨h.1, h', h.2⟩

/-- Between two sets `S ⊆ U` there is exactly one maximal chain with weakly decreasing labels. -/
theorem existsUnique_isWeaklyDecreasing {S U : SizeSelection α k m} (h : S.1 ⊆ U.1) :
    ∃! d : ArrowChain S.hat U.hat,
      d.IsSaturated ∧ IsWeaklyDecreasing (edgeLabeling ℓ) d := by
  induction S using WellFoundedGT.induction with
  | ind S ih =>
    rcases h.eq_or_ssubset with h' | hSU
    · obtain rfl : S = U := Subtype.ext h'
      exact ⟨.nil _, ⟨trivial, List.isChain_nil⟩, fun d _ => d.eq_nil⟩
    have hne : (U.1 \ S.1).Nonempty := Finset.sdiff_nonempty.mpr hSU.2
    obtain ⟨he, hmax⟩ := Finset.isGreatest_max' _ hne
    generalize (U.1 \ S.1).max' hne = e at he hmax
    obtain ⟨heU, heS⟩ := Finset.mem_sdiff.mp he
    have hsub : insert e S.1 ⊆ U.1 := Finset.insert_subset heU h
    let T : SizeSelection α k m := ⟨insert e S.1,
      S.2.1.trans (Finset.card_le_card (Finset.subset_insert _ _)),
      (Finset.card_le_card hsub).trans U.2.2⟩
    have hcov : S.hat ⋖ T.hat := hat_covBy_hat_iff.mpr ⟨e, heS, rfl⟩
    have hST : S < T := Subtype.coe_lt_coe.mp (Finset.ssubset_insert heS)
    obtain ⟨c, ⟨hc, hd⟩, hu⟩ := ih T hST hsub
    refine ⟨covCons hcov c, ⟨(isSaturated_covCons _ _).mpr hc, ?_⟩, ?_⟩
    · rw [IsWeaklyDecreasing, labels_covCons, hℓ.apply_hat heS rfl, List.isChain_cons]
      refine ⟨fun f hf => ?_, hd⟩
      have hf := (hℓ.mem_labels_iff hc rfl rfl).mp (List.mem_of_mem_head? hf)
      exact not_lt.mpr (hmax (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨hf.1, fun h => hf.2 (Finset.mem_insert_of_mem h)⟩)))
    · rintro d ⟨hds, hdd⟩
      obtain ⟨y, hy, d, rfl, hds'⟩ := exists_eq_covCons hds (hat_ne_hat_of_not_subset hSU.2)
      rcases hat_cases y with rfl | rfl | ⟨R, rfl⟩
      · exact (not_lt_bot hy.lt).elim
      · exact (hat_ne_top U (top_le_iff.mp d.le)).elim
      obtain ⟨f, hf, hfR⟩ := hat_covBy_hat_iff.mp hy
      have hRU : R.1 ⊆ U.1 := hat_le_hat_iff.mp d.le
      rw [IsWeaklyDecreasing, labels_covCons, hℓ.apply_hat hf hfR] at hdd
      obtain rfl : e = f := by
        by_contra hef
        refine hef ((hmax (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨hRU (hfR ▸ Finset.mem_insert_self _ _), hf⟩))).antisymm' ?_)
        have hdd' : List.Pairwise (fun a b => b ≤ a) (f :: d.labels (edgeLabeling ℓ)) :=
          List.isChain_iff_pairwise.mp (hdd.imp fun _ _ => not_lt.mp)
        refine List.rel_of_pairwise_cons hdd' ((hℓ.mem_labels_iff hds' rfl rfl).mpr ⟨heU, ?_⟩)
        rw [← hfR]
        exact fun h => (Finset.mem_insert.mp h).elim hef heS
      obtain rfl : R = T := Subtype.ext hfR.symm
      rw [hu d ⟨hds', hdd.tail⟩]

omit hℓ [Fintype α] [LinearOrder α] in
/-- The number of steps of a maximal chain between two sets. -/
theorem _root_.TopComb.SizeSelection.length_add_card {y z : SizeSelectionHat α k m}
    {d : ArrowChain y z} (hd : d.IsSaturated) {S U : SizeSelection α k m} (hS : y = S.hat)
    (hU : z = U.hat) : d.length + S.1.card = U.1.card := by
  classical
  induction d generalizing S with
  | nil =>
    obtain rfl := hat_injective (hS.symm.trans hU)
    exact Nat.zero_add _
  | @cons y y' z f hf d ih =>
    subst hS
    have hcov := (indecomposable_iff_covBy f).mp hd.1
    have hle := d.le
    rcases hat_cases y' with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hcov.lt).elim
    · exact (hat_ne_top U (hU ▸ top_le_iff.mp hle)).elim
    · obtain ⟨g, hg, hgT⟩ := hat_covBy_hat_iff.mp hcov
      rw [length_cons, ← ih hd.2 rfl hU, ← hgT, Finset.card_insert_of_notMem hg]
      omega

omit hℓ [Fintype α] [LinearOrder α] in
/-- A maximal chain from a set to `⊤` ends with a step `U ⋖ ⊤`. -/
theorem _root_.TopComb.SizeSelection.exists_last_step {y z : SizeSelectionHat α k m}
    {c : ArrowChain y z} (hc : c.IsSaturated) {S : SizeSelection α k m} (hS : y = S.hat)
    (hz : z = ⊤) : ∃ (U : SizeSelection α k m) (h : U.hat ⋖ z) (d : ArrowChain y U.hat),
      c = d ++ covCons h (.nil z) ∧ d.IsSaturated := by
  induction c generalizing S with
  | nil => exact (hat_ne_top S (hS.symm.trans hz)).elim
  | @cons y y' z f hf c ih =>
    have hcov := (indecomposable_iff_covBy f).mp hc.1
    rcases hat_cases y' with rfl | rfl | ⟨T, rfl⟩
    · exact (not_lt_bot hcov.lt).elim
    · subst hz hS
      obtain rfl := c.eq_nil
      exact ⟨S, hcov, .nil _, rfl, trivial⟩
    · obtain ⟨U, h, d, rfl, hd⟩ := ih hc.2 rfl hz
      exact ⟨U, h, cons f hf d, rfl, hc.1, hd⟩

/-- The maximal chain `⊥ ⋖ S, …, U ⋖ ⊤` has weakly decreasing labels if and only if its part from
`S` to `U` has weakly decreasing labels and `S, U` is a decreasing pair. -/
theorem isWeaklyDecreasing_iff (hm : m ≤ Fintype.card α) {S U : SizeSelection α k m}
    (h₁ : ⊥ ⋖ S.hat) {d : ArrowChain S.hat U.hat} (hd : d.IsSaturated) (h₂ : U.hat ⋖ ⊤) :
    IsWeaklyDecreasing (edgeLabeling ℓ) (covCons h₁ (d ++ covCons h₂ (.nil ⊤))) ↔
      IsWeaklyDecreasing (edgeLabeling ℓ) d ∧ IsDecreasingPair k m S.1 U.1 := by
  have hpw : ∀ l : List α, l.IsChain (fun a b => ¬ a < b) ↔ l.Pairwise fun a b => b ≤ a := by
    intro l
    simp only [not_lt]
    exact List.isChain_iff_pairwise
  have hS := hℓ.bot S h₁
  have hU := hℓ.top U h₂
  have hSU : S.1 ⊆ U.1 := hat_le_hat_iff.mp d.le
  have hmem : ∀ e, e ∈ d.labels (edgeLabeling ℓ) ↔ e ∈ U.1 \ S.1 := fun e =>
    (hℓ.mem_labels_iff hd rfl rfl).trans Finset.mem_sdiff.symm
  rw [IsWeaklyDecreasing, IsWeaklyDecreasing, hpw, hpw, labels_covCons, labels_append,
    labels_covCons, labels_nil, List.pairwise_cons, List.pairwise_append]
  simp only [hmem, List.mem_append, List.mem_singleton, List.pairwise_singleton, true_and]
  generalize ℓ ⊥ S.hat = p at hS
  generalize ℓ U.hat ⊤ = q at hU
  have h₃ : (∀ e ∈ U.1 \ S.1, e ≤ p) ↔ ∀ e ∈ U.1 \ S.1, ∃ f ∈ S.1, e < f := by
    refine forall₂_congr fun e he => ⟨fun h => ⟨p, hS.1, lt_of_le_of_ne h ?_⟩,
      fun ⟨f, hf, h⟩ => h.le.trans (hS.2 hf)⟩
    rintro rfl
    exact (Finset.mem_sdiff.mp he).2 hS.1
  have h₄ : (∀ e ∈ U.1 \ S.1, q ≤ e) ↔ ∀ e ∈ U.1 \ S.1, ∃ f, f ∉ U.1 ∧ f < e := by
    refine forall₂_congr fun e he => ⟨fun h => ⟨q, hU.1, lt_of_le_of_ne h ?_⟩,
      fun ⟨f, hf, h⟩ => (hU.2 hf).trans h.le⟩
    rintro rfl
    exact hU.1 (Finset.mem_sdiff.mp he).1
  have h₅ : q ≤ p ↔ ∃ f ∈ S.1, ∃ e, e ∉ U.1 ∧ e < f := by
    refine ⟨fun h => ⟨p, hS.1, q, hU.1, lt_of_le_of_ne h ?_⟩,
      fun ⟨f, hf, e, he, h⟩ => (hU.2 he).trans (h.le.trans (hS.2 hf))⟩
    rintro rfl
    exact hU.1 (hSU hS.1)
  rw [IsDecreasingPair, ← h₃, ← h₄, ← h₅]
  have hk := bot_covBy_hat_iff.mp h₁
  have hm' := (hat_covBy_top_iff hm).mp h₂
  constructor
  · rintro ⟨h, h', h''⟩
    exact ⟨h', hk, hm', hSU, fun e he => h e (Or.inl he), fun e he => h'' e he q rfl,
      h q (Or.inr rfl)⟩
  · rintro ⟨h', -, -, -, h, h'', h₆⟩
    refine ⟨?_, h', ?_⟩
    · rintro e (he | rfl)
      exacts [h e he, h₆]
    · rintro e he _ rfl
      exact h'' e he

/-- **The weakly decreasing chains of the rank selection.** The maximal chains from `⊥` to `⊤` with
weakly decreasing labels correspond to the decreasing pairs `S ⊆ U`: here `S` is the first and `U`
the last set of the chain. -/
theorem exists_equiv_decreasing (hkm : k ≤ m) (hm : m ≤ Fintype.card α) :
    ∃ φ : {c : SaturatedChain (⊥ : SizeSelectionHat α k m) ⊤ //
        IsWeaklyDecreasing (edgeLabeling ℓ) c.1} ≃
          {p : Finset α × Finset α // IsDecreasingPair k m p.1 p.2},
      ∀ c, ∀ S U : SizeSelection α k m, (φ c).1 = (S.1, U.1) ↔ S.hat ∈ c.1.1.objs ∧
        U.hat ∈ c.1.1.objs ∧ ∀ T : SizeSelection α k m, T.hat ∈ c.1.1.objs →
          S.1 ⊆ T.1 ∧ T.1 ⊆ U.1 := by
  have := SizeSelection.nonempty (α := α) hkm hm
  -- each maximal chain has a first and a last set
  have hdec : ∀ c : {c : SaturatedChain (⊥ : SizeSelectionHat α k m) ⊤ //
      IsWeaklyDecreasing (edgeLabeling ℓ) c.1}, ∃ (S U : SizeSelection α k m) (h₁ : ⊥ ⋖ S.hat)
        (d : ArrowChain S.hat U.hat) (h₂ : U.hat ⋖ ⊤), d.IsSaturated ∧
          c.1.1 = covCons h₁ (d ++ covCons h₂ (.nil ⊤)) := by
    rintro ⟨⟨c, hc⟩, -⟩
    obtain ⟨y, hy, c, rfl, hc'⟩ := exists_eq_covCons hc bot_ne_top
    rcases hat_cases y with rfl | rfl | ⟨S, rfl⟩
    · exact (not_lt_bot hy.lt).elim
    · exact (not_bot_covBy_top hy).elim
    · obtain ⟨U, h₂, d, rfl, hd⟩ := exists_last_step hc' rfl rfl
      exact ⟨S, U, hy, d, h₂, hd, rfl⟩
  choose S U h₁ d h₂ hd hc using hdec
  have hpair := fun c => (hℓ.isWeaklyDecreasing_iff hm (h₁ c) (hd c) (h₂ c)).mp (hc c ▸ c.2)
  -- they are the least and the greatest set of the chain
  have hends' : ∀ (S U : SizeSelection α k m) (h₁ : ⊥ ⋖ S.hat) (d : ArrowChain S.hat U.hat)
      (h₂ : U.hat ⋖ ⊤), S.hat ∈ (covCons h₁ (d ++ covCons h₂ (.nil ⊤))).objs ∧
        U.hat ∈ (covCons h₁ (d ++ covCons h₂ (.nil ⊤))).objs ∧ ∀ T : SizeSelection α k m,
          T.hat ∈ (covCons h₁ (d ++ covCons h₂ (.nil ⊤))).objs → S.1 ⊆ T.1 ∧ T.1 ⊆ U.1 := by
    intro S U h₁ d h₂
    have hobj : ∀ x, x ∈ (covCons h₁ (d ++ covCons h₂ (.nil ⊤))).objs ↔
        x = S.hat ∨ x ∈ d.objs ∨ x = ⊤ := fun x => by simp
    refine ⟨(hobj _).mpr (Or.inl rfl), (hobj _).mpr ?_, fun T hT => ?_⟩
    · by_cases h : S.hat = U.hat
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl (mem_objs_of_ne h _))
    · rcases (hobj _).mp hT with h | h | h
      · obtain rfl := hat_injective h
        exact ⟨Finset.Subset.rfl, hat_le_hat_iff.mp d.le⟩
      · obtain ⟨a, b, -⟩ := exists_eq_append h
        exact ⟨hat_le_hat_iff.mp a.le, hat_le_hat_iff.mp b.le⟩
      · exact (hat_ne_top T h).elim
  have hends : ∀ c, (S c).hat ∈ c.1.1.objs ∧ (U c).hat ∈ c.1.1.objs ∧
      ∀ T : SizeSelection α k m, T.hat ∈ c.1.1.objs → (S c).1 ⊆ T.1 ∧ T.1 ⊆ (U c).1 := by
    intro c
    rw [hc c]
    exact hends' _ _ _ _ _
  have huniq : ∀ c, ∀ S' U' : SizeSelection α k m, S'.hat ∈ c.1.1.objs → U'.hat ∈ c.1.1.objs →
      (∀ T : SizeSelection α k m, T.hat ∈ c.1.1.objs → S'.1 ⊆ T.1 ∧ T.1 ⊆ U'.1) →
        S c = S' ∧ U c = U' := by
    intro c S' U' hS' hU' h
    obtain ⟨h₃, h₄, h₅⟩ := hends c
    exact ⟨Subtype.ext ((h₅ _ hS').1.antisymm (h _ h₃).1),
      Subtype.ext ((h _ h₄).2.antisymm (h₅ _ hU').2)⟩
  let F : {c : SaturatedChain (⊥ : SizeSelectionHat α k m) ⊤ //
      IsWeaklyDecreasing (edgeLabeling ℓ) c.1} →
        {p : Finset α × Finset α // IsDecreasingPair k m p.1 p.2} :=
    fun c => ⟨((S c).1, (U c).1), (hpair c).2⟩
  have key : ∀ (S U S' U' : SizeSelection α k m) (h₁ : ⊥ ⋖ S.hat) (d : ArrowChain S.hat U.hat)
      (h₂ : U.hat ⋖ ⊤) (h₁' : ⊥ ⋖ S'.hat) (d' : ArrowChain S'.hat U'.hat) (h₂' : U'.hat ⋖ ⊤),
      S = S' → U = U' → d.IsSaturated → d'.IsSaturated →
        IsWeaklyDecreasing (edgeLabeling ℓ) d → IsWeaklyDecreasing (edgeLabeling ℓ) d' →
          covCons h₁ (d ++ covCons h₂ (.nil ⊤)) = covCons h₁' (d' ++ covCons h₂' (.nil ⊤)) := by
    rintro S U _ _ h₁ d h₂ h₁' d' h₂' rfl rfl hd hd' h h'
    rw [(hℓ.existsUnique_isWeaklyDecreasing (hat_le_hat_iff.mp d.le)).unique ⟨hd, h⟩ ⟨hd', h'⟩]
  have hF : Function.Bijective F := by
    constructor
    · intro c c' hcc'
      have h := Prod.ext_iff.mp (congrArg Subtype.val hcc')
      refine Subtype.ext (Subtype.ext ?_)
      rw [hc c, hc c']
      exact key _ _ _ _ _ _ _ _ _ _ (Subtype.ext h.1) (Subtype.ext h.2) (hd c) (hd c')
        (hpair c).1 (hpair c').1
    · rintro ⟨⟨S', U'⟩, hp⟩
      have hSU : S' ⊆ U' := hp.2.2.1
      let S₁ : SizeSelection α k m := ⟨S', hp.1.ge, hp.1.trans_le hkm⟩
      let U₁ : SizeSelection α k m := ⟨U', hkm.trans hp.2.1.ge, hp.2.1.le⟩
      obtain ⟨e, ⟨he, he'⟩, -⟩ :=
        hℓ.existsUnique_isWeaklyDecreasing (S := S₁) (U := U₁) hSU
      have h₃ : ⊥ ⋖ S₁.hat := bot_covBy_hat_iff.mpr hp.1
      have h₄ : U₁.hat ⋖ ⊤ := (hat_covBy_top_iff hm).mpr hp.2.1
      have hsat : (covCons h₃ (e ++ covCons h₄ (.nil ⊤))).IsSaturated :=
        (isSaturated_covCons _ _).mpr (isSaturated_append.mpr
          ⟨he, (isSaturated_covCons _ _).mpr trivial⟩)
      refine ⟨⟨⟨_, hsat⟩, (hℓ.isWeaklyDecreasing_iff hm h₃ he h₄).mpr ⟨he', hp⟩⟩, ?_⟩
      obtain ⟨h₅, h₆, h₇⟩ := hends' S₁ U₁ h₃ e h₄
      obtain ⟨h₈, h₉⟩ := huniq ⟨⟨_, hsat⟩, (hℓ.isWeaklyDecreasing_iff hm h₃ he h₄).mpr
        ⟨he', hp⟩⟩ S₁ U₁ h₅ h₆ h₇
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h₈) (congrArg Subtype.val h₉))
  refine ⟨.ofBijective F hF, fun c S' U' => ⟨fun h => ?_, fun ⟨h, h', h''⟩ => ?_⟩⟩
  · have h := Prod.ext_iff.mp h
    obtain rfl : S c = S' := Subtype.ext h.1
    obtain rfl : U c = U' := Subtype.ext h.2
    exact hends c
  · obtain ⟨h₃, h₄⟩ := huniq c S' U' h h' h''
    exact Prod.ext (congrArg Subtype.val h₃) (congrArg Subtype.val h₄)

end IsSelectionLabeling

omit [LinearOrder α] in
/-- Every maximal chain from `⊥` to `⊤` has `m - k + 2` steps. -/
theorem SizeSelection.length_eq [Fintype α] (hkm : k ≤ m) (hm : m ≤ Fintype.card α)
    (c : SaturatedChain (⊥ : SizeSelectionHat α k m) ⊤) : c.1.length = m - k + 2 := by
  have := SizeSelection.nonempty (α := α) hkm hm
  obtain ⟨c, hc⟩ := c
  obtain ⟨y, hy, c, rfl, hc'⟩ := exists_eq_covCons hc bot_ne_top
  rcases hat_cases y with rfl | rfl | ⟨S, rfl⟩
  · exact (not_lt_bot hy.lt).elim
  · exact (not_bot_covBy_top hy).elim
  · obtain ⟨U, h, d, rfl, hd⟩ := exists_last_step hc' rfl rfl
    have h₁ := SizeSelection.length_add_card hd rfl rfl
    rw [bot_covBy_hat_iff.mp hy, (hat_covBy_top_iff hm).mp h] at h₁
    rw [length_covCons, length_append, length_covCons, length_nil]
    omega

/-- **The rank selections of the Boolean lattice.** Let `1 ≤ k ≤ m < |α|`. The order complex of the
poset of the subsets of `α` with at least `k` and at most `m` elements is homotopy equivalent to a
wedge of spheres of dimension `m - k`, which are indexed by the decreasing pairs. -/
theorem nonempty_homotopyEquiv_sphereWedge_sizeSelection (α : Type u) [LinearOrder α] [Fintype α]
    (hk : 1 ≤ k) (hkm : k ≤ m) (hm : m < Fintype.card α) : Nonempty (Nerve.Poly
      (orderComplex (SizeSelection α k m)).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphereWedge.{u}
        fun _ : {p : Finset α × Finset α // IsDecreasingPair k m p.1 p.2} => m - k) := by
  obtain ⟨ℓ, hℓ⟩ := exists_isSelectionLabeling (α := α) hk hm
  have hEL := hℓ.isELLabeling hkm hm.le
  have := SizeSelection.nonempty (α := α) hkm hm.le
  let ι : SizeSelection α k m ↪o SizeSelectionHat α k m :=
    ⟨⟨SizeSelection.hat, hat_injective⟩, hat_le_hat_iff⟩
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_orderComplex (ι := ι)
    exists_eq_coe_withBot_withTop_iff hEL.hasImprovements
  obtain ⟨e, -⟩ := hℓ.exists_equiv_decreasing hkm hm.le
  let e' : {c : SaturatedChain (⊥ : SizeSelectionHat α k m) ⊤ //
      IsMediocre (edgeLabeling ℓ) c.1} ≃
        {p : Finset α × Finset α // IsDecreasingPair k m p.1 p.2} :=
    (Equiv.subtypeEquivRight fun c => hEL.isMediocre_iff c.2).trans e
  have hd : (fun c : {c : SaturatedChain (⊥ : SizeSelectionHat α k m) ⊤ //
      IsMediocre (edgeLabeling ℓ) c.1} => c.1.1.length - 2) = fun _ => m - k := funext fun c => by
    rw [SizeSelection.length_eq hkm hm.le, Nat.add_sub_cancel]
  rw [hd] at φ
  exact ⟨φ.trans (TopCat.sphereWedgeIndexHomeomorph e' (m - k)).toHomotopyEquiv⟩

end TopComb
