module

public import TopComb.Shelling.SelectionLabeling
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The number of spheres in the rank selections of the Boolean lattice

The order complex of the poset of the subsets `S` of a set with `n` elements such that
`k ≤ |S| ≤ m`, where `1 ≤ k ≤ m < n`, is a wedge of spheres that are indexed by the decreasing pairs
(`TopComb.nonempty_homotopyEquiv_sphereWedge_sizeSelection`). Here these pairs are counted.

## Main results

* `TopComb.isDecreasingPair_iff_of_lt`: for `k < m` the decreasing pairs are described by two
  inequalities.
* `TopComb.isDecreasingPair_self_iff`, `TopComb.card_decreasingPair_self`: for `k = m` they are the
  sets `S` with `k` elements other than the set of the `k` smallest elements, so their number is
  `n.choose k - 1`.
* `TopComb.card_decreasingPair`: in general their number is the sum of
  `j.choose (k - 1) * (j - k).choose (m - k)` over `m ≤ j < n`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Example 12.10 (2), p. 219.
-/

@[expose] public section

open Finset

universe u

namespace TopComb

open AcyclicCat ArrowChain SizeSelection

variable {α : Type u} [LinearOrder α] {k m : ℕ}

instance [Fintype α] (S U : Finset α) : Decidable (IsDecreasingPair k m S U) := by
  unfold IsDecreasingPair
  infer_instance

/-- For `k < m` the last condition on decreasing pairs follows from the others: `S ⊆ U` is a
decreasing pair if every element of `U ∖ S` is smaller than some element of `S` and greater than
some element outside `U`. -/
theorem isDecreasingPair_iff_of_lt (hkm : k < m) {S U : Finset α} : IsDecreasingPair k m S U ↔
    S.card = k ∧ U.card = m ∧ S ⊆ U ∧ (∀ e ∈ U \ S, ∃ f ∈ S, e < f) ∧
      ∀ e ∈ U \ S, ∃ f, f ∉ U ∧ f < e := by
  refine ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, _⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ =>
    ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩⟩
  obtain ⟨e, he⟩ : (U \ S).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset h₃]
    omega
  obtain ⟨f, hf, hef⟩ := h₄ e he
  obtain ⟨g, hg, hge⟩ := h₅ e he
  exact ⟨f, hf, g, hg, hge.trans hef⟩

/-- For `k = m` the decreasing pairs are the pairs `S, S` for the sets `S` with `k` elements that
contain an element greater than some element outside `S`. -/
theorem isDecreasingPair_self_iff {S U : Finset α} : IsDecreasingPair k k S U ↔
    S = U ∧ S.card = k ∧ ∃ f ∈ S, ∃ e, e ∉ S ∧ e < f := by
  constructor
  · rintro ⟨h₁, h₂, h₃, -, -, h₄⟩
    obtain rfl := eq_of_subset_of_card_le h₃ (h₂.trans h₁.symm).le
    exact ⟨rfl, h₁, h₄⟩
  · rintro ⟨rfl, h₁, h₂⟩
    exact ⟨h₁, h₁, Subset.rfl, by simp, by simp, h₂⟩

variable [Fintype α]

/-- **The case of one rank.** For `k = m ≤ n` there are `n.choose k - 1` decreasing pairs: all sets
with `k` elements except the set of the `k` smallest elements. -/
theorem card_decreasingPair_self (hk : k ≤ Fintype.card α) :
    Nat.card {p : Finset α × Finset α // IsDecreasingPair k k p.1 p.2} =
      (Fintype.card α).choose k - 1 := by
  obtain ⟨K, -, hK, hinit⟩ := exists_initial_subset (U := (univ : Finset α)) (k := k)
    (by rwa [card_univ])
  have h : ∀ S : Finset α, S ∈ (powersetCard k univ).erase K ↔
      S.card = k ∧ ∃ f ∈ S, ∃ e, e ∉ S ∧ e < f := by
    intro S
    rw [mem_erase, mem_powersetCard]
    constructor
    · rintro ⟨hne, -, hS⟩
      obtain ⟨f, hf, hfK⟩ := not_subset.mp fun h =>
        hne (eq_of_subset_of_card_le h (hK.trans hS.symm).le)
      obtain ⟨e, he, heS⟩ := not_subset.mp fun h =>
        hne (eq_of_subset_of_card_le h (hS.trans hK.symm).le).symm
      exact ⟨hS, f, hf, e, heS, hinit e he f (mem_univ f) hfK⟩
    · rintro ⟨hS, f, hf, e, he, hef⟩
      refine ⟨?_, subset_univ _, hS⟩
      rintro rfl
      exact (hinit f hf e (mem_univ e) he).asymm hef
  let φ : {S // S ∈ (powersetCard k (univ : Finset α)).erase K} ≃
      {p : Finset α × Finset α // IsDecreasingPair k k p.1 p.2} :=
    { toFun := fun S => ⟨(S.1, S.1), isDecreasingPair_self_iff.mpr ⟨rfl, (h _).mp S.2⟩⟩
      invFun := fun p => ⟨p.1.1, (h _).mpr (isDecreasingPair_self_iff.mp p.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (isDecreasingPair_self_iff.mp p.2).1) }
  rw [← Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_erase_of_mem (mem_powersetCard.mpr ⟨subset_univ _, hK⟩), card_powersetCard, card_univ]

/-- **The number of decreasing pairs.** For `1 ≤ k ≤ m` and the set `Fin n` the number of the
decreasing pairs is the sum of `j.choose (k - 1) * (j - k).choose (m - k)` over `m ≤ j < n`. Here
`j` stands for the greatest element of `S`, the first factor for the choice of the other elements of
`S`, and the second one for the choice of `U ∖ S`, which must not contain the least element outside
`S`. -/
theorem card_decreasingPair (hk : 1 ≤ k) (hkm : k ≤ m) (n : ℕ) :
    Nat.card {p : Finset (Fin n) × Finset (Fin n) // IsDecreasingPair k m p.1 p.2} =
      ∑ j ∈ Ico m n, j.choose (k - 1) * (j - k).choose (m - k) := by
  classical
  -- the least element below `x` that is not in `S`
  let μ : Fin n → Finset (Fin n) → Fin n := fun x S =>
    if h : (Iio x \ S).Nonempty then (Iio x \ S).min' h else x
  have hμ : ∀ (x : Fin n) (S : Finset (Fin n)), (Iio x \ S).Nonempty →
      μ x S ∈ Iio x \ S ∧ ∀ y ∈ Iio x \ S, μ x S ≤ y := fun x S h => by
    have e : μ x S = (Iio x \ S).min' h := dite_eq_left h
    rw [e]
    exact ⟨min'_mem _ h, fun y hy => min'_le _ y hy⟩
  let A : Finset (Σ _ : Fin n, Σ _ : Finset (Fin n), Finset (Fin n)) :=
    (univ.filter fun x : Fin n => m ≤ x).sigma fun x =>
      (powersetCard (k - 1) (Iio x)).sigma fun S => powersetCard (m - k) ((Iio x \ S).erase (μ x S))
  have hrest : ∀ (x : Fin n) (S : Finset (Fin n)), m ≤ x → S ⊆ Iio x → S.card = k - 1 →
      (Iio x \ S).card = x - (k - 1) ∧ (Iio x \ S).Nonempty := by
    intro x S hx hS hc
    have h : (Iio x \ S).card = x - (k - 1) := by rw [card_sdiff_of_subset hS, hc, Fin.card_Iio]
    refine ⟨h, card_pos.mp ?_⟩
    omega
  have hA : A.card = ∑ j ∈ Ico m n, j.choose (k - 1) * (j - k).choose (m - k) := by
    have h₁ : ∀ x ∈ univ.filter (fun x : Fin n => m ≤ x),
        ((powersetCard (k - 1) (Iio x)).sigma fun S =>
          powersetCard (m - k) ((Iio x \ S).erase (μ x S))).card =
            (x : ℕ).choose (k - 1) * ((x : ℕ) - k).choose (m - k) := by
      intro x hx
      rw [card_sigma, sum_congr rfl fun S hS => ?_, sum_const, card_powersetCard, Fin.card_Iio,
        smul_eq_mul]
      obtain ⟨hS, hc⟩ := mem_powersetCard.mp hS
      obtain ⟨h, h'⟩ := hrest x S (mem_filter.mp hx).2 hS hc
      rw [card_powersetCard, card_erase_of_mem (hμ x S h').1, h]
      congr 1
      omega
    rw [card_sigma, sum_congr rfl h₁, sum_filter, Fin.sum_univ_eq_sum_range
      (fun j => if m ≤ j then j.choose (k - 1) * (j - k).choose (m - k) else 0), ← sum_filter]
    congr 1
    ext j
    simp [and_comm]
  rw [← hA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  refine card_nbij (fun q => (insert q.1 q.2.1, insert q.1 q.2.1 ∪ q.2.2)) ?_ ?_ ?_
  · -- the pair of a triple is decreasing
    rintro ⟨x, S, W⟩ hq
    obtain ⟨hx, hq⟩ := mem_sigma.mp hq
    obtain ⟨hS, hW⟩ := mem_sigma.mp hq
    have hx : m ≤ x := (mem_filter.mp hx).2
    obtain ⟨hS, hSc⟩ : S ⊆ Iio x ∧ S.card = k - 1 := mem_powersetCard.mp hS
    obtain ⟨hW, hWc⟩ : W ⊆ (Iio x \ S).erase (μ x S) ∧ W.card = m - k := mem_powersetCard.mp hW
    obtain ⟨hμ₁, hμ₂⟩ := hμ x S (hrest x S hx hS hSc).2
    obtain ⟨hμx, hμS⟩ := mem_sdiff.mp hμ₁
    have hμx := mem_Iio.mp hμx
    have hxS : x ∉ S := fun h => lt_irrefl x (mem_Iio.mp (hS h))
    have hW' : ∀ e ∈ W, e < x ∧ e ∉ S ∧ μ x S < e := fun e he => by
      obtain ⟨h₁, h₂⟩ := mem_erase.mp (hW he)
      obtain ⟨h₃, h₄⟩ := mem_sdiff.mp h₂
      exact ⟨mem_Iio.mp h₃, h₄, lt_of_le_of_ne (hμ₂ e h₂) h₁.symm⟩
    have hdisj : Disjoint (insert x S) W := by
      rw [disjoint_left]
      intro e he he'
      rcases mem_insert.mp he with rfl | he
      · exact lt_irrefl _ (hW' _ he').1
      · exact (hW' _ he').2.1 he
    have hμU : μ x S ∉ insert x S ∪ W := by
      rw [mem_union, mem_insert]
      rintro ((h | h) | h)
      exacts [hμx.ne h, hμS h, lt_irrefl _ (hW' _ h).2.2]
    have hsub : ∀ e ∈ (insert x S ∪ W) \ insert x S, e ∈ W := fun e he =>
      (mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2
    have hc : (insert x S).card = k := by
      rw [card_insert_of_notMem hxS, hSc]
      omega
    refine mem_filter.mpr ⟨mem_univ _, hc, ?_, subset_union_left, fun e he =>
      ⟨x, mem_insert_self _ _, (hW' e (hsub e he)).1⟩, fun e he =>
        ⟨μ x S, hμU, (hW' e (hsub e he)).2.2⟩, x, mem_insert_self _ _, μ x S, hμU, hμx⟩
    rw [card_union_of_disjoint hdisj, hc, hWc]
    omega
  · -- the triple is determined by the pair
    have hmem : ∀ q ∈ A, q.2.1 ⊆ Iio q.1 ∧ q.2.2 ⊆ Iio q.1 \ q.2.1 := by
      rintro ⟨x, S, W⟩ hq
      obtain ⟨-, hq⟩ := mem_sigma.mp hq
      obtain ⟨hS, hW⟩ := mem_sigma.mp hq
      exact ⟨(mem_powersetCard.mp hS).1, (mem_powersetCard.mp hW).1.trans (erase_subset _ _)⟩
    rintro ⟨x, S, W⟩ hq ⟨y, T, V⟩ hr h
    obtain ⟨hS, hW⟩ := hmem _ hq
    obtain ⟨hT, hV⟩ := hmem _ hr
    dsimp only at hS hW hT hV h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hle : ∀ {x y : Fin n} {S T : Finset (Fin n)}, T ⊆ Iio y → insert x S = insert y T →
        x ≤ y := by
      intro x y S T hT h
      rcases mem_insert.mp (h ▸ mem_insert_self x S) with h | h
      exacts [h.le, (mem_Iio.mp (hT h)).le]
    obtain rfl : x = y := (hle hT h₁).antisymm (hle hS h₁.symm)
    have hxS : x ∉ S := fun h => lt_irrefl x (mem_Iio.mp (hS h))
    have hxT : x ∉ T := fun h => lt_irrefl x (mem_Iio.mp (hT h))
    obtain rfl : S = T := by rw [← erase_insert hxS, h₁, erase_insert hxT]
    have hdisj : ∀ {W : Finset (Fin n)}, W ⊆ Iio x \ S → Disjoint (insert x S) W := by
      intro W hW
      rw [disjoint_left]
      intro e he he'
      obtain ⟨h₃, h₄⟩ := mem_sdiff.mp (hW he')
      rcases mem_insert.mp he with rfl | he
      exacts [lt_irrefl _ (mem_Iio.mp h₃), h₄ he]
    obtain rfl : W = V := by
      rw [← union_sdiff_cancel_left (hdisj hW), h₂, union_sdiff_cancel_left (hdisj hV)]
    rfl
  · -- every pair is obtained
    rintro ⟨S, U⟩ hp
    obtain ⟨hS, hU, hSU, h₁, h₂, f, hf, e, he, hef⟩ := (mem_filter.mp hp).2
    dsimp only at hS hU hSU h₁ h₂ hf he
    have hne : S.Nonempty := ⟨f, hf⟩
    have hxS := max'_mem S hne
    have hmax : ∀ g ∈ S, g ≤ S.max' hne := fun g hg => le_max' S g hg
    generalize S.max' hne = x at hxS hmax
    have hUx : ∀ g ∈ U, g ≤ x := fun g hg => by
      by_cases hgS : g ∈ S
      · exact hmax g hgS
      · obtain ⟨g', hg', hlt⟩ := h₁ g (mem_sdiff.mpr ⟨hg, hgS⟩)
        exact hlt.le.trans (hmax g' hg')
    have hx : m ≤ x := by
      have hsub : insert e U ⊆ Iic x := insert_subset (mem_Iic.mpr (hef.le.trans (hmax f hf)))
        fun g hg => mem_Iic.mpr (hUx g hg)
      have := card_le_card hsub
      rw [card_insert_of_notMem he, hU, Fin.card_Iic] at this
      omega
    have hS' : S.erase x ⊆ Iio x := fun g hg =>
      mem_Iio.mpr (lt_of_le_of_ne (hmax g (mem_of_mem_erase hg)) (ne_of_mem_erase hg))
    have hSc : (S.erase x).card = k - 1 := by rw [card_erase_of_mem hxS, hS]
    have hW : ∀ g ∈ U \ S, g < x := fun g hg => lt_of_le_of_ne (hUx g (mem_sdiff.mp hg).1) (by
      rintro rfl
      exact (mem_sdiff.mp hg).2 hxS)
    refine ⟨⟨x, S.erase x, U \ S⟩, mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩,
      mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hS', hSc⟩, mem_powersetCard.mpr ⟨fun g hg => ?_, ?_⟩⟩⟩),
      Prod.ext (insert_erase hxS) ?_⟩
    · dsimp only at hg ⊢
      obtain ⟨g', hg', hlt⟩ := h₂ g hg
      have hmem : ∀ g', g' ∉ S → g' < x → g' ∈ Iio x \ S.erase x := fun g' h h' =>
        mem_sdiff.mpr ⟨mem_Iio.mpr h', fun h'' => h (mem_of_mem_erase h'')⟩
      have h₃ := (hμ x (S.erase x) (hrest x _ hx hS' hSc).2).2 g'
        (hmem g' (fun h => hg' (hSU h)) (hlt.trans (hW g hg)))
      exact mem_erase.mpr ⟨(h₃.trans_lt hlt).ne', hmem g (mem_sdiff.mp hg).2 (hW g hg)⟩
    · dsimp only
      rw [card_sdiff_of_subset hSU, hU, hS]
    · dsimp only
      rw [insert_erase hxS, union_sdiff_of_subset hSU]

/-- Some values for a set with four elements; they agree with the reduced Euler characteristics of
the order complexes. For `k = 1`, `m = 2` the order complex is the subdivided complete graph on four
vertices. -/
theorem card_decreasingPair_four :
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 1 1 p.1 p.2} = 3 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 1 2 p.1 p.2} = 3 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 1 3 p.1 p.2} = 1 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 2 2 p.1 p.2} = 5 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 2 3 p.1 p.2} = 3 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 3 3 p.1 p.2} = 3 := by
  decide

/-- **Different chains with the same labels.** For the subsets with two elements of `{0, 1, 2, 3}`
the two maximal chains through `{1, 3}` and `{2, 3}` have the same labels `3, 0`. -/
theorem IsSelectionLabeling.exists_labels_eq
    {ℓ : SizeSelectionHat (Fin 4) 2 2 → SizeSelectionHat (Fin 4) 2 2 → Fin 4}
    (hℓ : IsSelectionLabeling ℓ) : ∃ c d : SaturatedChain (⊥ : SizeSelectionHat (Fin 4) 2 2) ⊤,
      c ≠ d ∧ c.1.labels (edgeLabeling ℓ) = [3, 0] ∧ d.1.labels (edgeLabeling ℓ) = [3, 0] := by
  have key : ∀ S : SizeSelection (Fin 4) 2 2, S.1 = {1, 3} ∨ S.1 = {2, 3} →
      ∃ (h : ⊥ ⋖ S.hat) (h' : S.hat ⋖ ⊤), (covCons h (covCons h' (.nil ⊤))).IsSaturated ∧
        (covCons h (covCons h' (.nil ⊤))).labels (edgeLabeling ℓ) = [3, 0] := by
    intro S hS
    have hc : S.1.card = 2 := le_antisymm S.2.2 S.2.1
    have h : ⊥ ⋖ S.hat := bot_covBy_hat_iff.mpr hc
    have h' : S.hat ⋖ ⊤ := (hat_covBy_top_iff (by simp)).mpr hc
    have h₁ : IsGreatest (S.1 : Set (Fin 4)) 3 := by
      rcases hS with hS | hS <;> rw [hS] <;>
        exact ⟨by simp, fun e _ => Fin.le_last e⟩
    have h₂ : IsLeast ((S.1 : Set (Fin 4))ᶜ) 0 := by
      rcases hS with hS | hS <;> rw [hS] <;> exact ⟨by simp, fun e _ => Fin.zero_le e⟩
    refine ⟨h, h', by simp only [isSaturated_covCons, isSaturated_nil], ?_⟩
    rw [labels_covCons, labels_covCons, labels_nil, (hℓ.bot S h).unique h₁,
      (hℓ.top S h').unique h₂]
  let S : SizeSelection (Fin 4) 2 2 := ⟨{1, 3}, by decide⟩
  let T : SizeSelection (Fin 4) 2 2 := ⟨{2, 3}, by decide⟩
  obtain ⟨h₁, h₂, hS, h₃⟩ := key S (Or.inl rfl)
  obtain ⟨h₄, h₅, hT, h₆⟩ := key T (Or.inr rfl)
  refine ⟨⟨_, hS⟩, ⟨_, hT⟩, fun h => ?_, h₃, h₆⟩
  have h := congrArg Subtype.val (hat_injective (eq_of_covCons_eq (h := h₁) (h' := h₄)
    (congrArg Subtype.val h)))
  exact absurd h (by decide)

end TopComb
