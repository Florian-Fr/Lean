module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.SymmDiff

/-!
# The simplicial order and neighbourhoods in the Hamming cube

The points of the Hamming cube are the subsets of a finite linearly ordered set `S`, and the
distance of two of them is the number of elements of their symmetric difference. In the simplicial
order the smaller sets come first; of two sets with the same number of elements the first one is the
set that contains the largest element of the symmetric difference. So the balls around the empty set
are initial segments.

* `TopComb.simplicialKey`: the order, given by an injective map to a linear order.
* `TopComb.IsSimplicialSegment`: initial segments of the family of all subsets of `S`.
* `TopComb.cubeNeighbourhood`: the sets at distance at most `1` from a member of a family.
* `TopComb.IsSimplicialSegment.cubeNeighbourhood`: the neighbourhood of an initial segment is an
  initial segment.
* `TopComb.exists_isSimplicialSegment_card_eq`: initial segments of all sizes.
* `TopComb.IsSimplicialSegment.sum_lt_sum`: an initial segment has the smallest sum of an increasing
  weight.

The order is the usual simplicial order after the reversal of the order of `S`.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, Journal of Combinatorial
  Theory 1 (1966), 385–393.
-/

@[expose] public section

open Finset

open scoped symmDiff

namespace TopComb

variable {α : Type*} [LinearOrder α]

/-- The simplicial order on finite sets, as an injective map to a linear order: the smaller set
comes first, and of two sets of the same size the one that is larger in the colexicographic
order. -/
def simplicialKey (x : Finset α) : ℕ ×ₗ (Colex (Finset α))ᵒᵈ :=
  toLex (x.card, OrderDual.toDual (toColex x))

omit [LinearOrder α] in
theorem simplicialKey_injective : Function.Injective (simplicialKey (α := α)) := fun x y h => by
  have h1 := congrArg (fun z => (ofLex z).2) h
  exact toColex_inj.1 (OrderDual.toDual_inj.1 h1)

theorem simplicialKey_lt {x y : Finset α} :
    simplicialKey x < simplicialKey y ↔
      x.card < y.card ∨ x.card = y.card ∧ toColex y < toColex x := by
  rw [simplicialKey, simplicialKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual]

theorem simplicialKey_le {x y : Finset α} :
    simplicialKey x ≤ simplicialKey y ↔
      x.card < y.card ∨ x.card = y.card ∧ toColex y ≤ toColex x := by
  rw [simplicialKey, simplicialKey, Prod.Lex.toLex_le_toLex, OrderDual.toDual_le_toDual]

theorem card_le_of_simplicialKey_le {x y : Finset α} (h : simplicialKey x ≤ simplicialKey y) :
    x.card ≤ y.card := by
  rcases simplicialKey_le.1 h with h | h <;> omega

theorem simplicialKey_lt_of_ssubset {x y : Finset α} (h : x ⊂ y) :
    simplicialKey x < simplicialKey y :=
  simplicialKey_lt.2 (.inl (card_lt_card h))

theorem simplicialKey_erase_lt {x : Finset α} {i : α} (hi : i ∈ x) :
    simplicialKey (x.erase i) < simplicialKey x :=
  simplicialKey_lt_of_ssubset (erase_ssubset hi)

/-- A common element does not matter for the order. -/
theorem simplicialKey_insert_lt {x y : Finset α} {i : α} (hx : i ∉ x) (hy : i ∉ y) :
    simplicialKey (insert i x) < simplicialKey (insert i y) ↔
      simplicialKey x < simplicialKey y := by
  have h : toColex (insert i y) < toColex (insert i x) ↔ toColex y < toColex x := by
    have h1 := Colex.toColex_sdiff_lt_toColex_sdiff (s := insert i y) (t := insert i x) (u := {i})
      (by simp) (by simp)
    rwa [insert_sdiff_of_mem _ (mem_singleton_self i), insert_sdiff_of_mem _ (mem_singleton_self i),
      sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_eq_of_notMem hx,
      erase_eq_of_notMem hy, Iff.comm] at h1
  rw [simplicialKey_lt, simplicialKey_lt, card_insert_of_notMem hx, card_insert_of_notMem hy, h,
    Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- An element is exchanged for a larger one: the set comes earlier. -/
theorem simplicialKey_insert_erase_lt {x : Finset α} {i j : α} (hi : i ∈ x) (hj : j ∉ x)
    (hij : i < j) : simplicialKey (insert j (x.erase i)) < simplicialKey x := by
  have hj' : j ∉ x.erase i := fun h => hj (mem_of_mem_erase h)
  refine simplicialKey_lt.2 (.inr ⟨?_, ?_⟩)
  · rw [card_insert_of_notMem hj', card_erase_add_one hi]
  · nth_rw 1 [← insert_erase hi]
    exact (Colex.insert_lt_insert (notMem_erase i x) hj').2 hij

/-! ### Initial segments -/

/-- An initial segment of the simplicial order on the subsets of `S`. -/
def IsSimplicialSegment (S : Finset α) (𝒜 : Finset (Finset α)) : Prop :=
  𝒜 ⊆ S.powerset ∧ ∀ x ∈ 𝒜, ∀ y ⊆ S, simplicialKey y ≤ simplicialKey x → y ∈ 𝒜

/-- Of two initial segments one is contained in the other. -/
theorem IsSimplicialSegment.total {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) (hB : IsSimplicialSegment S ℬ) : 𝒜 ⊆ ℬ ∨ ℬ ⊆ 𝒜 := by
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := not_subset.1 h.1
  obtain ⟨y, hy, hy'⟩ := not_subset.1 h.2
  rcases le_total (simplicialKey x) (simplicialKey y) with hxy | hxy
  · exact hx' (hB.2 y hy x (mem_powerset.1 (hA.1 hx)) hxy)
  · exact hy' (hA.2 x hx y (mem_powerset.1 (hB.1 hy)) hxy)

/-- The union of two initial segments has the size of the larger one. -/
theorem IsSimplicialSegment.card_union {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) (hB : IsSimplicialSegment S ℬ) :
    (𝒜 ∪ ℬ).card = max 𝒜.card ℬ.card := by
  rcases hA.total hB with h | h
  · rw [union_eq_right.2 h, max_eq_right (card_le_card h)]
  · rw [union_eq_left.2 h, max_eq_left (card_le_card h)]

theorem IsSimplicialSegment.subset_of_card_le {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) (hB : IsSimplicialSegment S ℬ) (h : 𝒜.card ≤ ℬ.card) :
    𝒜 ⊆ ℬ := by
  rcases hA.total hB with h1 | h1
  · exact h1
  · exact (eq_of_subset_of_card_le h1 h).ge

/-- There are initial segments of all sizes. -/
theorem exists_isSimplicialSegment_card_eq (S : Finset α) {m : ℕ} (hm : m ≤ 2 ^ S.card) :
    ∃ 𝒜, IsSimplicialSegment S 𝒜 ∧ 𝒜.card = m := by
  induction m with
  | zero => exact ⟨∅, ⟨empty_subset _, by simp⟩, card_empty⟩
  | succ m ih =>
    obtain ⟨𝒜, hA, hm'⟩ := ih (by omega)
    have hne : (S.powerset \ 𝒜).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hA.1, card_powerset]
      omega
    obtain ⟨x, hx, hmin⟩ := exists_min_image _ simplicialKey hne
    rw [mem_sdiff] at hx
    refine ⟨insert x 𝒜, ⟨insert_subset hx.1 hA.1, fun a ha y hy hya => ?_⟩, by
      rw [card_insert_of_notMem hx.2, hm']⟩
    by_contra hyA
    rw [mem_insert, not_or] at hyA
    have h1 := hmin y (mem_sdiff.2 ⟨mem_powerset.2 hy, hyA.2⟩)
    rcases mem_insert.1 ha with rfl | ha
    · exact hyA.1 (simplicialKey_injective (le_antisymm hya h1))
    · exact hx.2 (hA.2 a ha x (mem_powerset.1 hx.1) (h1.trans hya))

/-- The ball of radius `r` around the empty set is an initial segment. -/
theorem isSimplicialSegment_ball (S : Finset α) (r : ℕ) :
    IsSimplicialSegment S (S.powerset.filter fun x => x.card ≤ r) := by
  refine ⟨filter_subset _ _, fun x hx y hy h => ?_⟩
  rw [mem_filter] at hx ⊢
  exact ⟨mem_powerset.2 hy, (card_le_of_simplicialKey_le h).trans hx.2⟩

/-- **Initial segments have the smallest weight.** If `w` is increasing in the simplicial order and
`ℬ` is a family with as many members as the initial segment `𝒜`, different from `𝒜`, then the sum
of `w` over `𝒜` is smaller than the sum over `ℬ`. -/
theorem IsSimplicialSegment.sum_lt_sum {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) (hB : ℬ ⊆ S.powerset) (hcard : 𝒜.card = ℬ.card) (hne : 𝒜 ≠ ℬ)
    {w : Finset α → ℕ} (hw : ∀ x ⊆ S, ∀ y ⊆ S, simplicialKey x < simplicialKey y → w x < w y) :
    ∑ x ∈ 𝒜, w x < ∑ x ∈ ℬ, w x := by
  have h1 : (𝒜 \ ℬ).card = (ℬ \ 𝒜).card := card_sdiff_comm hcard
  have h2 : (𝒜 \ ℬ).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => hne (eq_of_subset_of_card_le h hcard.ge)
  have h3 : ∀ x ∈ 𝒜 \ ℬ, ∀ y ∈ ℬ \ 𝒜, w x < w y := fun x hx y hy => by
    rw [mem_sdiff] at hx hy
    have hyS := mem_powerset.1 (hB hy.1)
    refine hw x (mem_powerset.1 (hA.1 hx.1)) y hyS ?_
    by_contra! h
    exact hy.2 (hA.2 x hx.1 y hyS h)
  obtain ⟨x, hx, hmax⟩ := exists_max_image _ w h2
  have h4 : ∑ x ∈ 𝒜 \ ℬ, w x < ∑ y ∈ ℬ \ 𝒜, w y := by
    calc ∑ z ∈ 𝒜 \ ℬ, w z ≤ (𝒜 \ ℬ).card * w x := by
          simpa using sum_le_card_nsmul _ _ _ hmax
      _ < (ℬ \ 𝒜).card * (w x + 1) := by
          rw [← h1]
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (card_pos.2 h2)
      _ ≤ ∑ y ∈ ℬ \ 𝒜, w y := by
          simpa using card_nsmul_le_sum _ _ _ fun y hy => Nat.succ_le_of_lt (h3 x hx y hy)
  have h5 := sum_inter_add_sum_sdiff 𝒜 ℬ w
  have h6 := sum_inter_add_sum_sdiff ℬ 𝒜 w
  rw [inter_comm] at h6
  omega

/-! ### Neighbourhoods -/

/-- The subsets of `S` at distance at most `1` from a member of the family `𝒜`. -/
def cubeNeighbourhood (S : Finset α) (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  S.powerset.filter fun x => ∃ a ∈ 𝒜, (x ∆ a).card ≤ 1

theorem mem_cubeNeighbourhood {S : Finset α} {𝒜 : Finset (Finset α)} {x : Finset α} :
    x ∈ cubeNeighbourhood S 𝒜 ↔ x ⊆ S ∧ ∃ a ∈ 𝒜, (x ∆ a).card ≤ 1 := by
  rw [cubeNeighbourhood, mem_filter, mem_powerset]

theorem cubeNeighbourhood_subset (S : Finset α) (𝒜 : Finset (Finset α)) :
    cubeNeighbourhood S 𝒜 ⊆ S.powerset :=
  filter_subset _ _

theorem subset_cubeNeighbourhood {S : Finset α} {𝒜 : Finset (Finset α)} (h : 𝒜 ⊆ S.powerset) :
    𝒜 ⊆ cubeNeighbourhood S 𝒜 := fun x hx =>
  mem_cubeNeighbourhood.2 ⟨mem_powerset.1 (h hx), x, hx, by simp⟩

theorem cubeNeighbourhood_mono (S : Finset α) {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    cubeNeighbourhood S 𝒜 ⊆ cubeNeighbourhood S ℬ := fun _ hx => by
  obtain ⟨h1, a, ha, h2⟩ := mem_cubeNeighbourhood.1 hx
  exact mem_cubeNeighbourhood.2 ⟨h1, a, h ha, h2⟩

/-- Two sets have distance at most `1` if they are equal or one of them arises from the other by the
removal of an element. -/
theorem card_symmDiff_le_one_iff {x a : Finset α} :
    (x ∆ a).card ≤ 1 ↔ x = a ∨ (∃ i ∈ x, a = x.erase i) ∨ ∃ i ∈ a, x = a.erase i := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    · exact .inl (symmDiff_eq_bot.1 (card_eq_zero.1 h))
    · obtain ⟨i, hi⟩ := card_eq_one.1 h
      have h1 : ∀ j, (j ∈ x ∧ j ∉ a ∨ j ∈ a ∧ j ∉ x) ↔ j = i := fun j => by
        rw [← mem_symmDiff, hi, mem_singleton]
      rcases (h1 i).2 rfl with h2 | h2
      · refine .inr (.inl ⟨i, h2.1, ?_⟩)
        ext j
        have := h1 j
        rw [mem_erase]
        by_cases hj : j = i
        · subst hj; tauto
        · tauto
      · refine .inr (.inr ⟨i, h2.1, ?_⟩)
        ext j
        have := h1 j
        rw [mem_erase]
        by_cases hj : j = i
        · subst hj; tauto
        · tauto
  · have h1 : ∀ (y : Finset α) (i : α), i ∈ y → (y ∆ y.erase i).card ≤ 1 := fun y i hi => by
      refine (card_le_card (t := {i}) fun j hj => ?_).trans (card_singleton i).le
      rw [mem_symmDiff, mem_erase] at hj
      rw [mem_singleton]
      by_contra hji
      tauto
    rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · simp
    · exact h1 x i hi
    · rw [symmDiff_comm]
      exact h1 a i hi

/-- **The neighbourhood of an initial segment** of the simplicial order is an initial segment. -/
theorem IsSimplicialSegment.cubeNeighbourhood {S : Finset α} {𝒜 : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) : IsSimplicialSegment S (cubeNeighbourhood S 𝒜) := by
  refine ⟨cubeNeighbourhood_subset S 𝒜, fun z hz w hw hwz => ?_⟩
  obtain ⟨hzS, a, ha, hza⟩ := mem_cubeNeighbourhood.1 hz
  by_cases hwA : w ∈ 𝒜
  · exact subset_cubeNeighbourhood hA.1 hwA
  have hmem : ∀ i ∈ w, w.erase i ∈ 𝒜 → w ∈ TopComb.cubeNeighbourhood S 𝒜 := fun i hi h =>
    mem_cubeNeighbourhood.2 ⟨hw, _, h, card_symmDiff_le_one_iff.2 (.inr (.inl ⟨i, hi, rfl⟩))⟩
  have haw : simplicialKey a < simplicialKey w := by
    by_contra! h
    exact hwA (hA.2 a ha w hw h)
  rcases card_symmDiff_le_one_iff.1 hza with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact absurd haw hwz.not_gt
  · -- `z` arises from a member of the family by the addition of `i`
    have hwc := card_le_of_simplicialKey_le hwz
    have hwc' := card_le_of_simplicialKey_le haw.le
    have hzc := card_erase_add_one hi
    have hw0 : w.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      have h1 : z.erase i = ∅ := card_eq_zero.1 (by simpa using hwc')
      rw [h1] at haw
      exact lt_irrefl _ haw
    refine hmem _ (w.min'_mem hw0) (hA.2 _ ha _ ((erase_subset _ _).trans hw) ?_)
    have h1 := card_erase_add_one (w.min'_mem hw0)
    rcases lt_or_eq_of_le hwc with h | h
    · exact simplicialKey_le.2 (.inl (by omega))
    · refine simplicialKey_le.2 (.inr ⟨by omega, ?_⟩)
      have h2 : toColex z ≤ toColex w := by
        rcases simplicialKey_le.1 hwz with h3 | h3
        · omega
        · exact h3.2
      exact Colex.erase_le_erase_min' h2 h.ge hi
  · exact absurd ((simplicialKey_erase_lt hi).trans haw) hwz.not_gt

end TopComb
