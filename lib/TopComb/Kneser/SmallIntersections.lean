module

public import TopComb.Combinatorics.CliqueSupersaturation

/-!
# Monochromatic sets with small pairwise intersections

Color the `r`-subsets of an `n`-set with `t` colors and ask for `k` sets of the same color such that
any two of them have fewer than `s` common elements. N. Alon, P. Frankl and L. Lovász, *The
chromatic number of Kneser hypergraphs* (1986), show that for fixed `r > s`, `k` and large `n` the
answer is governed by the Turán number `T(n, r, s)`, the least number of `s`-sets that meet the
requirement that every `r`-subset contains one of them.

* `exists_basis_of_noSmallIntersections`: the structure of an `r`-uniform family without `k` members
  whose pairwise intersections have fewer than `s` elements (after Theorem 5.1 of the paper): except
  for `O(n ^ (r - s - 1))` members, every member contains one of at most `k - 1` sets of size `s`.
* `exists_monochromatic_card_inter_lt`: Theorem 1.3 (1). The sets exist if
  `t ≤ (1 - ε) T(n, r, s) / (k - 1)` and `n ≥ n₀(ε, r, s, k)`.
* `exists_monochromatic_card_inter_lt_two`: Theorem 1.3 (2). For `s = 2` they exist if
  `t < T(n, r, 2) / (k - 1)` and `n ≥ n₀(r, k)`.
* `exists_coloring_card_inter_ge`: a coloring without such sets, if `t ≥ T(n, r, s) / (k - 1)`.
* `exists_coloring_card_inter_two_iff`: for `s = 2` and `n ≥ n₀(r, k)` the least number of colors in
  a coloring without such sets is `⌈T(n, r, 2) / (k - 1)⌉`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

section Basis

variable {α : Type*}

/-- `F` has no `k` members with pairwise intersections of fewer than `s` elements: the property
`P(k, s)` in Section 5 of N. Alon, P. Frankl and L. Lovász, *The chromatic number of Kneser
hypergraphs* (1986). -/
def NoSmallIntersections [DecidableEq α] (k s : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A : Fin k → Finset α, (∀ j, A j ∈ F) → ∃ j j', j ≠ j' ∧ s ≤ (A j ∩ A j').card

variable [Fintype α] [DecidableEq α] {r s k : ℕ} {F : Finset (Finset α)}

/-- The `s`-sets that lie in more than `k r n ^ (r - s - 1)` members of `F`. -/
def heavySets (F : Finset (Finset α)) (r s k : ℕ) : Finset (Finset α) :=
  (powersetCard s univ).filter fun a =>
    k * r * Fintype.card α ^ (r - s - 1) < (F.filter (a ⊆ ·)).card

theorem mem_heavySets {a : Finset α} : a ∈ heavySets F r s k ↔
    a.card = s ∧ k * r * Fintype.card α ^ (r - s - 1) < (F.filter (a ⊆ ·)).card := by
  rw [heavySets, mem_filter, mem_powersetCard]
  simp

/-- A set in many members of `F` lies in a member that has no further element in common with a
given set of at most `k r` elements. -/
theorem exists_superset_inter_subset (hsr : s < r) (hF : ∀ f ∈ F, f.card = r) {a : Finset α}
    (ha : a ∈ heavySets F r s k) {Z : Finset α} (hZ : Z.card ≤ k * r) :
    ∃ f ∈ F, a ⊆ f ∧ f ∩ Z ⊆ a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hac, hheavy⟩ := mem_heavySets.mp ha
  refine absurd hheavy (not_lt.mpr ?_)
  have hsub : F.filter (a ⊆ ·) ⊆
      (Z \ a).biUnion fun z => (powersetCard r univ).filter (insert z a ⊆ ·) := by
    intro f hf
    obtain ⟨hfF, haf⟩ := mem_filter.mp hf
    obtain ⟨z, hz, hza⟩ := not_subset.mp (hcon f hfF haf)
    rw [mem_inter] at hz
    exact mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨hz.2, hza⟩, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hF f hfF⟩, insert_subset hz.1 haf⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _
    (Fintype.card α ^ (r - s - 1)) fun z hz => ?_).trans
    (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hZ)))
  have hc : (insert z a).card = s + 1 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hz).2, hac]
  rw [card_filter_subset_powersetCard (subset_univ _) (by omega), hc, card_univ]
  calc (Fintype.card α - (s + 1)).choose (r - (s + 1))
      ≤ (Fintype.card α - (s + 1)) ^ (r - (s + 1)) := Nat.choose_le_pow _ _
    _ ≤ Fintype.card α ^ (r - (s + 1)) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ = _ := by congr 1

/-- Adding the sets in many members to the family does not produce `k` sets with small pairwise
intersections (Proposition 5.2 of N. Alon, P. Frankl and L. Lovász (1986)). -/
theorem card_lt_of_pairwise (hsr : s < r) (hF : ∀ f ∈ F, f.card = r)
    (hP : NoSmallIntersections k s F) {B : Finset (Finset α)} (hB : B ⊆ F ∪ heavySets F r s k)
    (hd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (b ∩ b').card < s) : B.card < k := by
  by_contra hk
  push Not at hk
  obtain ⟨B', hB', hc⟩ := exists_subset_card_eq hk
  let e : Fin k ≃ B' := (B'.equivFinOfCardEq hc).symm
  -- replace the sets one after the other by members of `F`
  have hrep : ∀ J : Finset (Fin k), ∃ A : Fin k → Finset α, (∀ j ∈ J, A j ∈ F) ∧
      (∀ j, A j ∈ F ∪ heavySets F r s k) ∧ ∀ j j', j ≠ j' → (A j ∩ A j').card < s := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨fun j => e j, by simp, fun j => hB (hB' (e j).2), fun j j' hj =>
        hd _ (hB' (e j).2) _ (hB' (e j').2) fun h => hj (e.injective (Subtype.ext h))⟩
    | insert i J _ ih =>
      obtain ⟨A, hAJ, hA, hAd⟩ := ih
      rcases mem_union.mp (hA i) with hi | hi
      · refine ⟨A, fun j hj => ?_, hA, hAd⟩
        rcases mem_insert.mp hj with rfl | hj
        exacts [hi, hAJ j hj]
      · have hZ : ((univ.erase i).biUnion A).card ≤ k * r := by
          refine (card_biUnion_le_card_mul _ _ r fun j _ => ?_).trans
            (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp)))
          rcases mem_union.mp (hA j) with h | h
          · exact (hF _ h).le
          · exact (mem_heavySets.mp h).1.le.trans hsr.le
        obtain ⟨f, hf, haf, hfZ⟩ := exists_superset_inter_subset hsr hF hi hZ
        have hfi : ∀ j, j ≠ i → (f ∩ A j).card < s := fun j hj => by
          refine lt_of_le_of_lt (card_le_card (subset_inter (fun x hx => ?_) inter_subset_right))
            (hAd i j hj.symm)
          exact hfZ (mem_inter.mpr ⟨(mem_inter.mp hx).1,
            mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, (mem_inter.mp hx).2⟩⟩)
        refine ⟨Function.update A i f, fun j hj => ?_, fun j => ?_, fun j j' hj => ?_⟩
        · by_cases h : j = i
          · subst h; rwa [Function.update_self]
          · rw [Function.update_of_ne h]
            exact hAJ j ((mem_insert.mp hj).resolve_left h)
        · by_cases h : j = i
          · subst h; rw [Function.update_self]; exact mem_union_left _ hf
          · rw [Function.update_of_ne h]; exact hA j
        · by_cases h : j = i
          · subst h
            rw [Function.update_self, Function.update_of_ne hj.symm]
            exact hfi j' hj.symm
          · by_cases h' : j' = i
            · subst h'
              rw [Function.update_self, Function.update_of_ne h, inter_comm]
              exact hfi j h
            · rw [Function.update_of_ne h, Function.update_of_ne h']
              exact hAd j j' hj
  obtain ⟨A, hA, -, hAd⟩ := hrep univ
  obtain ⟨j, j', hj, hs⟩ := hP A fun j => hA j (mem_univ j)
  exact absurd hs (not_le.mpr (hAd j j' hj))

/-- **The structure of families without `k` members with small pairwise intersections**, after
Theorem 5.1 of N. Alon, P. Frankl and L. Lovász, *The chromatic number of Kneser hypergraphs*
(1986). Let `F` be a family of `r`-subsets of an `n`-set without `k` members whose pairwise
intersections have fewer than `s < r` elements. There are at most `k - 1` sets of size `s` such that
all but `k² r C(r, s) n ^ (r - s - 1)` members of `F` contain one of them; if there are `k - 1` of
these sets, every member of `F` contains one of them. -/
theorem exists_basis_of_noSmallIntersections (hsr : s < r) (hF : ∀ f ∈ F, f.card = r)
    (hP : NoSmallIntersections k s F) :
    ∃ A : Finset (Finset α), (∀ a ∈ A, a.card = s) ∧ A.card < k ∧
      (F.filter fun f => ∀ a ∈ A, ¬ a ⊆ f).card ≤
        k * (r.choose s * (k * r * Fintype.card α ^ (r - s - 1))) ∧
      (A.card + 1 = k → ∀ f ∈ F, ∃ a ∈ A, a ⊆ f) := by
  classical
  have hcard : ∀ a ∈ heavySets F r s k, a.card = s := fun a ha => (mem_heavySets.mp ha).1
  have hdist : ∀ a ∈ heavySets F r s k, ∀ b : Finset α, ¬ a ⊆ b → (a ∩ b).card < s := by
    intro a ha b hab
    rw [← hcard a ha]
    exact card_lt_card ⟨inter_subset_left, fun h => hab (h.trans inter_subset_right)⟩
  have hdd : ∀ a ∈ heavySets F r s k, ∀ b ∈ heavySets F r s k, a ≠ b → (a ∩ b).card < s :=
    fun a ha b hb hab => hdist a ha b fun h =>
      hab (eq_of_subset_of_card_le h (by rw [hcard a ha, hcard b hb]))
  refine ⟨heavySets F r s k, hcard, card_lt_of_pairwise hsr hF hP subset_union_right hdd, ?_, ?_⟩
  · set F' := F.filter fun f => ∀ a ∈ heavySets F r s k, ¬ a ⊆ f with hF'
    -- a maximal subfamily with small pairwise intersections
    let Q := F'.powerset.filter fun B => ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (b ∩ b').card < s
    obtain ⟨M, hM, hmax⟩ := exists_max_image Q card ⟨∅, by simp [Q]⟩
    obtain ⟨hMF, hMd⟩ := mem_filter.mp hM
    rw [mem_powerset] at hMF
    have hMk : M.card < k := card_lt_of_pairwise hsr hF hP
      ((hMF.trans (filter_subset _ _)).trans subset_union_left) hMd
    have hsub : F' ⊆ M.biUnion fun g => ((powersetCard s g).filter
        fun a => a ∉ heavySets F r s k).biUnion fun a => F.filter (a ⊆ ·) := by
      intro f hf
      obtain ⟨hfF, hfa⟩ := mem_filter.mp hf
      obtain ⟨g, hg, hfg⟩ : ∃ g ∈ M, s ≤ (f ∩ g).card := by
        by_contra hcon
        push Not at hcon
        have hfM : f ∉ M := fun h => by
          have := hcon f h
          rw [inter_self, hF f hfF] at this
          omega
        have h1 := hmax (insert f M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf hMF), ?_⟩)
        · rw [card_insert_of_notMem hfM] at h1
          omega
        · intro b hb b' hb' hbb
          rcases mem_insert.mp hb with rfl | h1 <;> rcases mem_insert.mp hb' with rfl | h2
          · exact absurd rfl hbb
          · exact hcon b' h2
          · rw [inter_comm]; exact hcon b h1
          · exact hMd b h1 b' h2 hbb
      obtain ⟨a, ha, hac⟩ := exists_subset_card_eq hfg
      refine mem_biUnion.mpr ⟨g, hg, mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨ha.trans inter_subset_right, hac⟩, fun hah => ?_⟩, mem_filter.mpr
        ⟨hfF, ha.trans inter_subset_left⟩⟩⟩
      exact hfa a hah (ha.trans inter_subset_left)
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun g hg => ?_).trans
      (Nat.mul_le_mul_right _ hMk.le))
    refine (card_biUnion_le_card_mul _ _ (k * r * Fintype.card α ^ (r - s - 1))
      fun a ha => ?_).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_))
    · obtain ⟨h1, h2⟩ := mem_filter.mp ha
      by_contra h3
      exact h2 (mem_heavySets.mpr ⟨(mem_powersetCard.mp h1).2, not_le.mp h3⟩)
    · rw [card_powersetCard, hF g (mem_filter.mp (hMF hg)).1]
  · intro hk f hf
    by_contra hcon
    push Not at hcon
    have hfn : f ∉ heavySets F r s k := fun h => hcon f h subset_rfl
    have h1 := card_lt_of_pairwise hsr hF hP (B := insert f (heavySets F r s k))
      (insert_subset (mem_union_left _ hf) subset_union_right) ?_
    · rw [card_insert_of_notMem hfn] at h1
      omega
    · intro b hb b' hb' hbb
      rcases mem_insert.mp hb with rfl | h1 <;> rcases mem_insert.mp hb' with rfl | h2
      · exact absurd rfl hbb
      · rw [inter_comm]; exact hdist b' h2 b (hcon b' h2)
      · exact hdist b h1 b' (hcon b h1)
      · exact hdd b h1 b' h2 hbb

end Basis

/-- The color classes of a coloring without `k` monochromatic sets with small pairwise intersections
yield a family of `s`-sets: each color with fewer than `k - 1` of them, and only such a color, has
members that contain none of them, at most `D n ^ (r - s - 1)`. -/
theorem exists_family_of_coloring {n r s k t : ℕ} (hsr : s < r) (hk : 2 ≤ k)
    (c : Finset (Fin n) → Fin t)
    (hc : ¬ ∃ (i : Fin t) (A : Fin k → Finset (Fin n)), (∀ j, (A j).card = r ∧ c (A j) = i) ∧
      ∀ j j', j ≠ j' → (A j ∩ A j').card < s) :
    ∃ (A : Finset (Finset (Fin n))) (J : ℕ), (∀ a ∈ A, a.card = s) ∧ J ≤ t ∧
      A.card + J ≤ t * (k - 1) ∧
      (freeSets univ r A).card ≤ J * (k * (r.choose s * (k * r * n ^ (r - s - 1)))) := by
  classical
  let F : Fin t → Finset (Finset (Fin n)) := fun i => (powersetCard r univ).filter (c · = i)
  have hF : ∀ i, ∀ f ∈ F i, f.card = r := fun i f hf =>
    (mem_powersetCard.mp (mem_filter.mp hf).1).2
  have hP : ∀ i, NoSmallIntersections k s (F i) := by
    intro i A hA
    by_contra hcon
    push Not at hcon
    exact hc ⟨i, A, fun j => ⟨hF i _ (hA j), (mem_filter.mp (hA j)).2⟩, hcon⟩
  choose A hAc hAk hAb hAe using fun i => exists_basis_of_noSmallIntersections hsr (hF i) (hP i)
  let J := univ.filter fun i => (A i).card + 1 ≠ k
  refine ⟨univ.biUnion A, J.card, fun a ha => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp ha
    exact hAc i a hi
  · simpa using card_le_univ J
  · calc (univ.biUnion A).card + J.card
        ≤ ∑ i, (A i).card + ∑ i, if (A i).card + 1 ≠ k then 1 else 0 :=
          Nat.add_le_add card_biUnion_le (card_filter _ _).le
      _ = ∑ i, ((A i).card + if (A i).card + 1 ≠ k then 1 else 0) := sum_add_distrib.symm
      _ ≤ ∑ _i : Fin t, (k - 1) := sum_le_sum fun i _ => by
          have := hAk i
          split_ifs <;> omega
      _ = _ := by simp
  · have hsub : freeSets univ r (univ.biUnion A) ⊆
        J.biUnion fun i => (F i).filter fun f => ∀ a ∈ A i, ¬ a ⊆ f := by
      intro H hH
      rw [mem_freeSets] at hH
      have hHF : H ∈ F (c H) := mem_filter.mpr ⟨mem_powersetCard.mpr hH.1, rfl⟩
      have hfree : ∀ a ∈ A (c H), ¬ a ⊆ H := fun a ha =>
        hH.2 a (mem_biUnion.mpr ⟨c H, mem_univ _, ha⟩)
      refine mem_biUnion.mpr ⟨c H, mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩,
        mem_filter.mpr ⟨hHF, hfree⟩⟩
      obtain ⟨a, ha, haH⟩ := hAe (c H) h H hHF
      exact hfree a ha haH
    refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun i _ => ?_)
    simpa using hAb i

/-- **Theorem 1.3 (1) of N. Alon, P. Frankl and L. Lovász**, *The chromatic number of Kneser
hypergraphs* (1986). For `s < r`, `k ≥ 2` and `ε > 0` there is `n₀` such that for `n ≥ n₀` every
coloring of the `r`-subsets of an `n`-set with `t ≤ (1 - ε) T(n, r, s) / (k - 1)` colors has `k`
sets of the same color with pairwise intersections of fewer than `s` elements. -/
theorem exists_monochromatic_card_inter_lt {r s k : ℕ} (hsr : s < r) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ,
      (t : ℝ) * (k - 1) ≤ (1 - ε) * turanSystemNumber n r s → ∀ c : Finset (Fin n) → Fin t,
      ∃ (i : Fin t) (A : Fin k → Finset (Fin n)), (∀ j, (A j).card = r ∧ c (A j) = i) ∧
        ∀ j j', j ≠ j' → (A j ∩ A j').card < s := by
  obtain ⟨δ, hδ, n₁, hfree⟩ := exists_card_free_ge hsr.le hε
  set D : ℝ := k * (r.choose s * (k * r)) with hD
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (D * (2 ^ r * r.factorial) / δ)
  refine ⟨max n₁ (max n₂ (2 * r)), fun n hn t ht c => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn3 : 2 * r ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  by_contra hc
  obtain ⟨A, J, hA, hJ, hAJ, hAf⟩ := exists_family_of_coloring hsr hk c hc
  have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hAt : (A.card : ℝ) ≤ (1 - ε) * turanSystemNumber n r s := by
    refine le_trans ?_ ht
    rw [← hk1]
    exact_mod_cast (Nat.le_add_right _ _).trans hAJ
  have h1 := hfree n hn1 A hA hAt
  have hT : (turanSystemNumber n r s : ℝ) ≤ (n : ℝ) ^ s := by
    exact_mod_cast (turanSystemNumber_le_choose n hsr.le).trans (Nat.choose_le_pow n s)
  have hJn : (J : ℝ) ≤ (n : ℝ) ^ s := by
    have h2 : (t : ℝ) ≤ t * (k - 1) := by
      have : (1 : ℝ) ≤ k - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have h3 : (1 - ε) * turanSystemNumber n r s ≤ turanSystemNumber n r s := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (turanSystemNumber n r s)]
    have h4 : (J : ℝ) ≤ t := by exact_mod_cast hJ
    linarith
  have h5 : ((freeSets univ r A).card : ℝ) ≤ D * (n : ℝ) ^ (r - 1) := by
    calc ((freeSets univ r A).card : ℝ)
        ≤ J * (k * (r.choose s * (k * r * (n : ℝ) ^ (r - s - 1)))) := by
          exact_mod_cast hAf
      _ ≤ (n : ℝ) ^ s * (k * (r.choose s * (k * r * (n : ℝ) ^ (r - s - 1)))) := by gcongr
      _ = D * ((n : ℝ) ^ s * (n : ℝ) ^ (r - s - 1)) := by rw [hD]; ring
      _ = _ := by rw [← pow_add]; congr 2; omega
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h6 : (n : ℝ) ^ r ≤ 2 ^ r * r.factorial * n.choose r := by
    have h7 : ((n + 1 - r : ℕ) : ℝ) ^ r ≤ r.factorial * n.choose r := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
        (by exact_mod_cast r.factorial_ne_zero), mul_div_cancel₀ _
        (by exact_mod_cast r.factorial_ne_zero)]
      exact_mod_cast Nat.pow_sub_le_descFactorial n r
    have h8 : (n : ℝ) ≤ 2 * (n + 1 - r : ℕ) := by exact_mod_cast (show n ≤ 2 * (n + 1 - r) by omega)
    calc (n : ℝ) ^ r ≤ (2 * (n + 1 - r : ℕ)) ^ r := by gcongr
      _ = 2 ^ r * ((n + 1 - r : ℕ) : ℝ) ^ r := mul_pow _ _ _
      _ ≤ 2 ^ r * (r.factorial * n.choose r) := by gcongr
      _ = _ := by ring
  have h9 : δ * (n : ℝ) ^ r ≤ D * (2 ^ r * r.factorial) * (n : ℝ) ^ (r - 1) := by
    calc δ * (n : ℝ) ^ r ≤ δ * (2 ^ r * r.factorial * n.choose r) := by gcongr
      _ = 2 ^ r * r.factorial * (δ * n.choose r) := by ring
      _ ≤ 2 ^ r * r.factorial * (D * (n : ℝ) ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (h1.trans h5) (by positivity)
      _ = _ := by ring
  have h10 : (n : ℝ) ^ r = n * (n : ℝ) ^ (r - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h10, ← mul_assoc] at h9
  have h11 := le_of_mul_le_mul_right h9 (by positivity)
  rw [div_lt_iff₀ hδ] at hn₂
  have h12 : (n₂ : ℝ) ≤ n := by exact_mod_cast hn2
  nlinarith

/-- **Theorem 1.3 (2) of N. Alon, P. Frankl and L. Lovász**, *The chromatic number of Kneser
hypergraphs* (1986). For `r ≥ 3` and `k ≥ 2` there is `n₀` such that for `n ≥ n₀` every coloring of
the `r`-subsets of an `n`-set with `t < T(n, r, 2) / (k - 1)` colors has `k` sets of the same color
with pairwise intersections of at most one element. -/
theorem exists_monochromatic_card_inter_lt_two {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, t * (k - 1) < turanSystemNumber n r 2 →
      ∀ c : Finset (Fin n) → Fin t,
      ∃ (i : Fin t) (A : Fin k → Finset (Fin n)), (∀ j, (A j).card = r ∧ c (A j) = i) ∧
        ∀ j j', j ≠ j' → (A j ∩ A j').card < 2 := by
  obtain ⟨b, hb, hfree⟩ := exists_card_free_two_ge (r := r) (by omega)
  set D : ℝ := k * (r.choose 2 * (k * r)) with hD
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (D / b)
  refine ⟨max n₂ 1, fun n hn t ht c => ?_⟩
  have hn1 : n₂ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 1 ≤ n := le_trans (le_max_right _ _) hn
  by_contra hc
  obtain ⟨A, J, hA, hJ, hAJ, hAf⟩ := exists_family_of_coloring (by omega : 2 < r) hk c hc
  have h1 := hfree n A hA
  have h2 : (J : ℝ) + 1 ≤ turanSystemNumber n r 2 - A.card := by
    have : ((A.card + J + 1 : ℕ) : ℝ) ≤ turanSystemNumber n r 2 := by exact_mod_cast (by omega)
    push_cast at this
    linarith
  have h3 : ((freeSets univ r A).card : ℝ) ≤ J * (D * (n : ℝ) ^ (r - 3)) := by
    calc ((freeSets univ r A).card : ℝ)
        ≤ J * (k * (r.choose 2 * (k * r * (n : ℝ) ^ (r - 2 - 1)))) := by
          exact_mod_cast hAf
      _ = _ := by rw [hD, Nat.sub_sub]; ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn2
  have h4 : (n : ℝ) ^ (r - 2) = n * (n : ℝ) ^ (r - 3) := by
    rw [← pow_succ']
    congr 1
    omega
  have h5 : b * (J + 1) * n * (n : ℝ) ^ (r - 3) ≤ J * D * (n : ℝ) ^ (r - 3) := by
    calc b * (J + 1) * n * (n : ℝ) ^ (r - 3) = b * (J + 1) * (n : ℝ) ^ (r - 2) := by rw [h4]; ring
      _ ≤ b * (turanSystemNumber n r 2 - A.card) * (n : ℝ) ^ (r - 2) := by gcongr
      _ ≤ _ := h1.trans h3
      _ = _ := by ring
  have h6 := le_of_mul_le_mul_right h5 (by positivity)
  have h7 : D < b * n := by
    rw [div_lt_iff₀ hb] at hn₂
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  nlinarith [mul_pos hb hnpos, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (sub_nonneg.mpr h7.le)]

/-- The coloring in Section 1 of N. Alon, P. Frankl and L. Lovász, *The chromatic number of Kneser
hypergraphs* (1986): if `T(n, r, s) ≤ t (k - 1)`, the `r`-subsets of an `n`-set can be colored with
`t` colors so that among any `k` sets of the same color two have at least `s` common elements. A
minimal family of `s`-sets that meets all `r`-sets is divided into `t` parts of at most `k - 1`
members, and an `r`-set gets the number of a part with a member contained in it. -/
theorem exists_coloring_card_inter_ge {n r s k t : ℕ} (hsr : s ≤ r) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (h : turanSystemNumber n r s ≤ t * (k - 1)) :
    ∃ c : Finset (Fin n) → Fin t, ¬ ∃ (i : Fin t) (A : Fin k → Finset (Fin n)),
      (∀ j, (A j).card = r ∧ c (A j) = i) ∧ ∀ j j', j ≠ j' → (A j ∩ A j').card < s := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_isTuranSystem_card_eq (univ : Finset (Fin n)) hsr
  rw [card_univ, Fintype.card_fin] at hSc
  let e : S ↪ Fin t × Fin (k - 1) :=
    (S.equivFin.toEmbedding.trans (Fin.castLEEmb (hSc.trans_le h))).trans
      finProdFinEquiv.symm.toEmbedding
  have hex : ∀ H : Finset (Fin n), H.card = r → ∃ a : S, a.1 ⊆ H := fun H hH => by
    obtain ⟨a, ha, haH⟩ := hS.2 H (mem_powersetCard.mpr ⟨subset_univ _, hH⟩)
    exact ⟨⟨a, ha⟩, haH⟩
  let c : Finset (Fin n) → Fin t := fun H =>
    if hH : H.card = r then (e (hex H hH).choose).1 else ⟨0, ht⟩
  refine ⟨c, ?_⟩
  rintro ⟨i, A, hA, hd⟩
  let f : Fin k → S := fun j => (hex (A j) (hA j).1).choose
  have hf : ∀ j, (f j).1 ⊆ A j := fun j => (hex (A j) (hA j).1).choose_spec
  have hfi : ∀ j, (e (f j)).1 = i := fun j => by
    have := (hA j).2
    simpa only [c, dite_eq_left (hA j).1] using this
  obtain ⟨j, j', hj, hjj⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => (e (f j)).2)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have hff : f j = f j' := e.injective (Prod.ext ((hfi j).trans (hfi j').symm) hjj)
  have h1 := card_le_card (subset_inter (hf j) (hff ▸ hf j'))
  rw [(mem_powersetCard.mp (hS.1 (f j).2)).2] at h1
  exact absurd (hd j j' hj) (not_lt.mpr h1)

/-- Theorem 1.3 (2) and the coloring of Section 1 of N. Alon, P. Frankl and L. Lovász, *The
chromatic number of Kneser hypergraphs* (1986), together: for `r ≥ 3`, `k ≥ 2` and large `n` the
least number of colors in a coloring of the `r`-subsets of an `n`-set without `k` sets of the same
color and with pairwise intersections of at most one element is `⌈T(n, r, 2) / (k - 1)⌉`. -/
theorem exists_coloring_card_inter_two_iff {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : ℕ, 1 ≤ t →
      ((∃ c : Finset (Fin n) → Fin t, ¬ ∃ (i : Fin t) (A : Fin k → Finset (Fin n)),
        (∀ j, (A j).card = r ∧ c (A j) = i) ∧ ∀ j j', j ≠ j' → (A j ∩ A j').card < 2) ↔
      turanSystemNumber n r 2 ≤ t * (k - 1)) := by
  obtain ⟨n₀, h⟩ := exists_monochromatic_card_inter_lt_two hr hk
  refine ⟨n₀, fun n hn t ht => ⟨fun ⟨c, hc⟩ => ?_, fun hT =>
    exists_coloring_card_inter_ge (by omega) (by omega) ht hT⟩⟩
  by_contra hT
  exact hc (h n hn t (not_le.mp hT) c)

end TopComb
