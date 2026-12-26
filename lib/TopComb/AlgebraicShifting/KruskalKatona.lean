module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# The Kruskal–Katona theorem with the cascade formula

For `r ≥ 1` each natural number `m ≥ 1` has a unique *cascade representation*
`m = C(a_r, r) + C(a_{r-1}, r - 1) + ⋯ + C(a_i, i)` with `a_r > a_{r-1} > ⋯ > a_i ≥ i ≥ 1`. The
theorem of Kruskal and Katona states that a family of `m` sets with `r` elements has at least
`∂_r(m) = C(a_r, r - 1) + C(a_{r-1}, r - 2) + ⋯ + C(a_i, i - 1)` sets in its shadow.

* `TopComb.AlgebraicShifting.lowerShadowBound r m`: the number `∂_r(m)`, defined by the greedy
  algorithm for the cascade representation; this definition can be evaluated.
* `TopComb.AlgebraicShifting.colexSegment r m`: the first `m` sets with `r` elements of natural
  numbers in the colexicographic order.
* `TopComb.AlgebraicShifting.card_shadow_colexSegment`: its shadow has `∂_r(m)` elements.
* `TopComb.AlgebraicShifting.lowerShadowBound_le_card_shadow`: **the Kruskal–Katona theorem** in the
  numerical form; it follows from the theorem of Mathlib on the shadows of initial segments
  (`Finset.kruskal_katona`).

## References

* J. B. Kruskal, *The number of simplices in a complex*, in: Mathematical Optimization Techniques,
  Univ. of California Press (1963), 251–278.
* G. Katona, *A theorem of finite sets*, in: Theory of Graphs, Akadémiai Kiadó (1968), 187–207.
-/

@[expose] public section

open Finset Finset.Colex
open scoped FinsetFamily

namespace TopComb.AlgebraicShifting

/-! ### The cascade representation -/

/-- For `m ≥ 1` the largest number `a` with `C(a, r + 1) ≤ m`. -/
def cascadeTop (r m : ℕ) : ℕ := Nat.findGreatest (fun a => a.choose (r + 1) ≤ m) (m + r + 1)

theorem lt_choose_add (r m : ℕ) : m < (m + r + 1).choose (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1 + r + 1).choose (r + 1) = (m + r + 1).choose r + (m + r + 1).choose
        (r + 1) := by
      rw [show m + 1 + r + 1 = (m + r + 1) + 1 by omega, Nat.choose_succ_succ']
    have h2 : 0 < (m + r + 1).choose r := Nat.choose_pos (by omega)
    omega

theorem choose_cascadeTop_le (r m : ℕ) : (cascadeTop r m).choose (r + 1) ≤ m :=
  Nat.findGreatest_spec (P := fun a => a.choose (r + 1) ≤ m) (Nat.zero_le _)
    (by rw [Nat.choose_zero_succ]; exact Nat.zero_le _)

theorem lt_choose_cascadeTop_add_one (r m : ℕ) : m < (cascadeTop r m + 1).choose (r + 1) := by
  by_contra h
  rw [not_lt] at h
  have h1 : cascadeTop r m + 1 ≤ m + r + 1 := by
    by_contra h2
    exact absurd (h.trans (lt_choose_add r m).le)
      (by
        have h3 := Nat.choose_le_choose (r + 1) (show m + r + 1 ≤ cascadeTop r m + 1 by omega)
        have h4 := lt_choose_add r m
        omega)
  exact absurd (Nat.le_findGreatest (P := fun a => a.choose (r + 1) ≤ m) h1 h)
    (not_le.mpr (Nat.lt_succ_self _))

/-- The remainder in the greedy algorithm. -/
theorem sub_choose_cascadeTop_lt (r m : ℕ) :
    m - (cascadeTop r m).choose (r + 1) < (cascadeTop r m).choose r := by
  have h1 := lt_choose_cascadeTop_add_one r m
  have h2 := choose_cascadeTop_le r m
  rw [Nat.choose_succ_succ'] at h1
  omega

theorem lt_cascadeTop {r m : ℕ} (hm : m ≠ 0) : r < cascadeTop r m := by
  by_contra h
  have h1 := lt_choose_cascadeTop_add_one r m
  have h2 := Nat.choose_le_choose (r + 1) (show cascadeTop r m + 1 ≤ r + 1 by omega)
  rw [Nat.choose_self] at h2
  omega

theorem cascadeTop_le {r m b : ℕ} (hm : m ≠ 0) (h : m ≤ b.choose (r + 1)) : cascadeTop r m ≤ b := by
  by_contra h1
  have h2 := Nat.choose_le_choose (r + 1) (show b + 1 ≤ cascadeTop r m by omega)
  have h3 := choose_cascadeTop_le r m
  have h4 : 0 < b.choose r := by
    refine Nat.choose_pos ?_
    by_contra h5
    rw [Nat.choose_eq_zero_of_lt (by omega)] at h
    omega
  rw [Nat.choose_succ_succ'] at h2
  omega

/-- **The number `∂_r(m)`** of the theorem of Kruskal and Katona: if
`m = C(a_r, r) + C(a_{r-1}, r - 1) + ⋯ + C(a_i, i)` with `a_r > a_{r-1} > ⋯ > a_i ≥ i ≥ 1`, then
`∂_r(m) = C(a_r, r - 1) + C(a_{r-1}, r - 2) + ⋯ + C(a_i, i - 1)`. -/
def lowerShadowBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | r + 1, m + 1 => (cascadeTop r (m + 1)).choose r +
      lowerShadowBound r (m + 1 - (cascadeTop r (m + 1)).choose (r + 1))

theorem lowerShadowBound_succ {r m : ℕ} (hm : m ≠ 0) : lowerShadowBound (r + 1) m =
    (cascadeTop r m).choose r + lowerShadowBound r (m - (cascadeTop r m).choose (r + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rfl

@[simp] theorem lowerShadowBound_zero_right (r : ℕ) : lowerShadowBound r 0 = 0 := by
  cases r <;> rfl

/-! ### Initial segments of the colexicographic order -/

/-- The first `m` sets with `r` elements of natural numbers in the colexicographic order. -/
def colexSegment : ℕ → ℕ → Finset (Finset ℕ)
  | 0, 0 => ∅
  | 0, _ + 1 => {∅}
  | _ + 1, 0 => ∅
  | r + 1, m + 1 => powersetCard (r + 1) (range (cascadeTop r (m + 1))) ∪
      (colexSegment r (m + 1 - (cascadeTop r (m + 1)).choose (r + 1))).image
        (insert (cascadeTop r (m + 1)))

theorem colexSegment_succ {r m : ℕ} (hm : m ≠ 0) : colexSegment (r + 1) m =
    powersetCard (r + 1) (range (cascadeTop r m)) ∪
      (colexSegment r (m - (cascadeTop r m).choose (r + 1))).image (insert (cascadeTop r m)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rfl

@[simp] theorem colexSegment_zero_right (r : ℕ) : colexSegment r 0 = ∅ := by
  cases r <;> rfl

theorem colexSegment_zero_left {m : ℕ} (hm : m ≠ 0) : colexSegment 0 m = {∅} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rfl

theorem subset_range_of_mem_colexSegment {r m b : ℕ} (h : m ≤ b.choose r) {S : Finset ℕ}
    (hS : S ∈ colexSegment r m) : S ⊆ range b := by
  induction r generalizing m b S with
  | zero =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right] at hS
      exact absurd hS (notMem_empty _)
    · rw [colexSegment_zero_left hm, mem_singleton] at hS
      rw [hS]
      exact empty_subset _
  | succ r ih =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right] at hS
      exact absurd hS (notMem_empty _)
    have hab := cascadeTop_le hm h
    rw [colexSegment_succ hm, mem_union, mem_powersetCard, mem_image] at hS
    rcases hS with hS | ⟨T, hT, rfl⟩
    · exact hS.1.trans (range_subset_range.mpr hab)
    · have hlt : cascadeTop r m < b := by
        refine lt_of_le_of_ne hab fun heq => ?_
        have h1 := choose_cascadeTop_le r m
        rw [heq, show m - b.choose (r + 1) = 0 by omega, colexSegment_zero_right] at hT
        exact absurd hT (notMem_empty _)
      have h1 := ih (sub_choose_cascadeTop_lt r m).le hT
      exact insert_subset (mem_range.mpr hlt) (h1.trans (range_subset_range.mpr hab))

theorem card_eq_of_mem_colexSegment {r m : ℕ} {S : Finset ℕ} (hS : S ∈ colexSegment r m) :
    S.card = r := by
  induction r generalizing m S with
  | zero =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right] at hS
      exact absurd hS (notMem_empty _)
    · rw [colexSegment_zero_left hm, mem_singleton] at hS
      rw [hS, card_empty]
  | succ r ih =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right] at hS
      exact absurd hS (notMem_empty _)
    rw [colexSegment_succ hm, mem_union, mem_powersetCard, mem_image] at hS
    rcases hS with hS | ⟨T, hT, rfl⟩
    · exact hS.2
    · rw [card_insert_of_notMem fun h => ?_, ih hT]
      exact notMem_range_self (subset_range_of_mem_colexSegment (sub_choose_cascadeTop_lt r m).le hT
        h)

/-- A set with the elements of a family of subsets of `{0, …, a - 1}` and the element `a`. -/
theorem card_union_image_insert {a r : ℕ} {𝒜 : Finset (Finset ℕ)} (h𝒜 : ∀ S ∈ 𝒜, S ⊆ range a) :
    (powersetCard r (range a) ∪ 𝒜.image (insert a)).card = a.choose r + 𝒜.card := by
  rw [card_union_of_disjoint, card_powersetCard, card_range, card_image_of_injOn]
  · intro S hS T hT h
    have hS' : a ∉ S := fun h => notMem_range_self (h𝒜 S hS h)
    have hT' : a ∉ T := fun h => notMem_range_self (h𝒜 T hT h)
    rw [← erase_insert hS', ← erase_insert hT']
    exact congrArg (·.erase a) h
  · refine disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨T, -, rfl⟩ := mem_image.mp hS'
    exact notMem_range_self ((mem_powersetCard.mp hS).1 (mem_insert_self a T))

/-- The segment `colexSegment r m` has `m` elements for `r ≥ 1`. -/
theorem card_colexSegment {r m : ℕ} (h : r = 0 → m ≤ 1) : (colexSegment r m).card = m := by
  induction r generalizing m with
  | zero =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right, card_empty]
    · rw [colexSegment_zero_left hm, card_singleton]
      have := h rfl
      omega
  | succ r ih =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right, card_empty]
    have h1 := sub_choose_cascadeTop_lt r m
    have h2 := choose_cascadeTop_le r m
    rw [colexSegment_succ hm, card_union_image_insert fun S hS =>
      subset_range_of_mem_colexSegment h1.le hS, ih]
    · omega
    · rintro rfl
      rw [Nat.choose_zero_right] at h1
      omega

theorem isInitSeg_union_image_insert {a r : ℕ} {𝒜 : Finset (Finset ℕ)} (h𝒜 : ∀ S ∈ 𝒜, S ⊆ range a)
    (h : IsInitSeg 𝒜 r) :
    IsInitSeg (powersetCard (r + 1) (range a) ∪ 𝒜.image (insert a)) (r + 1) := by
  constructor
  · intro S hS
    rcases mem_union.mp hS with hS | hS
    · exact (mem_powersetCard.mp hS).2
    · obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
      rw [card_insert_of_notMem fun h' => notMem_range_self (h𝒜 T hT h'), h.1 hT]
  · rintro S T hS ⟨hTS, hT⟩
    rcases mem_union.mp hS with hS | hS
    · refine mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx => ?_, hT⟩)
      exact mem_range.mpr (forall_lt_mono hTS.le
        (fun b hb => mem_range.mp ((mem_powersetCard.mp hS).1 hb)) x hx)
    · obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
      have haS : a ∉ U := fun h' => notMem_range_self (h𝒜 U hU h')
      have hle : ∀ x ∈ T, x ≤ a := forall_le_mono hTS.le fun b hb =>
        (mem_insert.mp hb).elim (·.le) fun hb => (mem_range.mp (h𝒜 U hU hb)).le
      by_cases haT : a ∈ T
      · refine mem_union_right _ (mem_image.mpr ⟨T.erase a, h.2 hU ⟨?_, ?_⟩, insert_erase haT⟩)
        · have h1 := toColex_sdiff_lt_toColex_sdiff (u := {a}) (singleton_subset_iff.mpr haT)
            (singleton_subset_iff.mpr (mem_insert_self a U))
          rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert haS] at h1
          exact h1.mpr hTS
        · rw [card_erase_of_mem haT, hT]
          rfl
      · refine mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx => mem_range.mpr ?_, hT⟩)
        exact lt_of_le_of_ne (hle x hx) fun h' => haT (h' ▸ hx)

/-- The set `colexSegment r m` is an initial segment of the colexicographic order. -/
theorem isInitSeg_colexSegment (r m : ℕ) : IsInitSeg (colexSegment r m) r := by
  induction r generalizing m with
  | zero =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right]
      exact isInitSeg_empty
    · refine ⟨fun S hS => card_eq_of_mem_colexSegment hS, fun S T _ hT => ?_⟩
      rw [colexSegment_zero_left hm, mem_singleton]
      exact card_eq_zero.mp hT.2
  | succ r ih =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right]
      exact isInitSeg_empty
    · rw [colexSegment_succ hm]
      exact isInitSeg_union_image_insert (fun S hS =>
        subset_range_of_mem_colexSegment (sub_choose_cascadeTop_lt r m).le hS) (ih _)

/-- The shadow of a segment. -/
theorem shadow_colexSegment_succ {r m : ℕ} (hm : m ≠ 0) : ∂ (colexSegment (r + 1) m) =
    powersetCard r (range (cascadeTop r m)) ∪
      (∂ (colexSegment r (m - (cascadeTop r m).choose (r + 1)))).image
        (insert (cascadeTop r m)) := by
  have hsub : ∀ S ∈ colexSegment r (m - (cascadeTop r m).choose (r + 1)),
      S ⊆ range (cascadeTop r m) :=
    fun S hS => subset_range_of_mem_colexSegment (sub_choose_cascadeTop_lt r m).le hS
  rw [colexSegment_succ hm]
  set a := cascadeTop r m with ha
  ext T
  rw [mem_shadow_iff, mem_union, mem_powersetCard, mem_image]
  constructor
  · rintro ⟨S, hS, x, hx, rfl⟩
    rcases mem_union.mp hS with hS | hS
    · obtain ⟨h1, h2⟩ := mem_powersetCard.mp hS
      exact .inl ⟨(erase_subset _ _).trans h1, by rw [card_erase_of_mem hx, h2]; rfl⟩
    · obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
      have haS : a ∉ U := fun h' => notMem_range_self (hsub U hU h')
      by_cases hxa : x = a
      · rw [hxa, erase_insert haS]
        exact .inl ⟨hsub U hU, card_eq_of_mem_colexSegment hU⟩
      · refine .inr ⟨U.erase x, erase_mem_shadow hU ((mem_insert.mp hx).resolve_left hxa), ?_⟩
        rw [erase_insert_of_ne (Ne.symm hxa)]
  · rintro (⟨h1, h2⟩ | ⟨S, hS, rfl⟩)
    · have h3 : ∃ x ∈ range a, x ∉ T := by
        by_contra h
        push Not at h
        have h4 := card_le_card (show range a ⊆ T from h)
        rw [card_range, h2] at h4
        exact absurd (lt_cascadeTop (r := r) hm) (not_lt.mpr h4)
      obtain ⟨x, hx, hxT⟩ := h3
      refine ⟨insert x T, mem_union_left _ (mem_powersetCard.mpr ⟨insert_subset hx h1, ?_⟩), x,
        mem_insert_self _ _, erase_insert hxT⟩
      rw [card_insert_of_notMem hxT, h2]
    · obtain ⟨U, hU, x, hx, rfl⟩ := mem_shadow_iff.mp hS
      have haS : a ∉ U := fun h' => notMem_range_self (hsub U hU h')
      exact ⟨insert a U, mem_union_right _ (mem_image_of_mem _ hU), x, mem_insert_of_mem hx,
        erase_insert_of_ne fun h => haS (h ▸ hx)⟩

theorem shadow_colexSegment_zero (m : ℕ) : ∂ (colexSegment 0 m) = ∅ := by
  by_cases hm : m = 0
  · rw [hm, colexSegment_zero_right, shadow_empty]
  · rw [colexSegment_zero_left hm, shadow_singleton_empty]

theorem subset_range_of_mem_shadow {a : ℕ} {𝒜 : Finset (Finset ℕ)} (h𝒜 : ∀ S ∈ 𝒜, S ⊆ range a)
    {T : Finset ℕ} (hT : T ∈ ∂ 𝒜) : T ⊆ range a :=
  let ⟨S, hS, h⟩ := exists_subset_of_mem_shadow hT
  h.trans (h𝒜 S hS)

/-- **The shadow of an initial segment** with `m` sets with `r` elements has `∂_r(m)` elements. -/
theorem card_shadow_colexSegment (r m : ℕ) : (∂ (colexSegment r m)).card =
    lowerShadowBound r m := by
  induction r generalizing m with
  | zero => rw [shadow_colexSegment_zero, card_empty, lowerShadowBound]
  | succ r ih =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right, shadow_empty, lowerShadowBound_zero_right, card_empty]
    · rw [shadow_colexSegment_succ hm, card_union_image_insert fun S hS =>
        subset_range_of_mem_shadow (fun T hT => subset_range_of_mem_colexSegment
          (sub_choose_cascadeTop_lt r m).le hT) hS, ih, lowerShadowBound_succ hm]

theorem isInitSeg_shadow_colexSegment (r m : ℕ) : IsInitSeg (∂ (colexSegment (r + 1) m)) r := by
  induction r generalizing m with
  | zero =>
    refine ⟨fun S hS => ?_, fun S T hS hT => ?_⟩
    · exact Set.Sized.shadow (𝒜 := colexSegment 1 m) (r := 1)
        (fun S hS => card_eq_of_mem_colexSegment hS) hS
    · have h1 : S.card = 0 := Set.Sized.shadow (𝒜 := colexSegment 1 m) (r := 1)
        (fun S hS => card_eq_of_mem_colexSegment hS) hS
      rwa [card_eq_zero.mp hT.2, ← card_eq_zero.mp h1]
  | succ r ih =>
    by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right, shadow_empty]
      exact isInitSeg_empty
    · rw [shadow_colexSegment_succ hm]
      exact isInitSeg_union_image_insert (fun S hS =>
        subset_range_of_mem_shadow (fun T hT => subset_range_of_mem_colexSegment
          (sub_choose_cascadeTop_lt (r + 1) m).le hT) hS) (ih _)

theorem _root_.Finset.Colex.IsInitSeg.subset_of_card_le {α : Type*} [LinearOrder α]
    {𝒜 ℬ : Finset (Finset α)} {r : ℕ} (h : IsInitSeg 𝒜 r) (h' : IsInitSeg ℬ r)
    (hc : 𝒜.card ≤ ℬ.card) : 𝒜 ⊆ ℬ :=
  (h.total h').elim id fun h1 => (eq_of_subset_of_card_le h1 hc).symm.subset

theorem colexSegment_mono (r : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    colexSegment r m ⊆ colexSegment r n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · by_cases hm : m = 0
    · rw [hm, colexSegment_zero_right]
      exact empty_subset _
    · rw [colexSegment_zero_left hm, colexSegment_zero_left (by omega)]
  · refine (isInitSeg_colexSegment r m).subset_of_card_le (isInitSeg_colexSegment r n) ?_
    rwa [card_colexSegment fun h => absurd h hr.ne', card_colexSegment fun h => absurd h hr.ne']

/-- If `∂_{r+1}(m) ≤ n`, then the shadow of the segment of `m` sets with `r + 1` elements is
contained in the segment of `n` sets with `r` elements. -/
theorem shadow_colexSegment_subset {r m n : ℕ} (h : lowerShadowBound (r + 1) m ≤ n) :
    ∂ (colexSegment (r + 1) m) ⊆ colexSegment r n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro S hS
    have hn : n ≠ 0 := by
      rintro rfl
      rw [← card_shadow_colexSegment, Nat.le_zero, card_eq_zero] at h
      rw [h] at hS
      exact absurd hS (notMem_empty _)
    rw [colexSegment_zero_left hn, mem_singleton, ← card_eq_zero]
    exact (isInitSeg_shadow_colexSegment 0 m).1 hS
  · refine (isInitSeg_shadow_colexSegment r m).subset_of_card_le (isInitSeg_colexSegment r n) ?_
    rwa [card_shadow_colexSegment, card_colexSegment fun h => absurd h hr.ne']

/-! ### The Kruskal–Katona theorem -/

theorem shadow_image {α β : Type*} [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : Function.Injective φ) (𝒜 : Finset (Finset α)) :
    ∂ (𝒜.image (Finset.image φ)) = (∂ 𝒜).image (Finset.image φ) := by
  ext T
  simp only [mem_shadow_iff, mem_image]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨S.erase x, ⟨S, hS, x, hx, rfl⟩, image_erase hφ _ _⟩
  · rintro ⟨_, ⟨S, hS, x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨S, hS, rfl⟩, φ x, mem_image_of_mem _ hx, (image_erase hφ _ _).symm⟩

/-- **The Kruskal–Katona theorem.** A family of at least `m` sets with `r` elements has at least
`∂_r(m)` sets in its shadow. -/
theorem lowerShadowBound_le_card_shadow {α : Type*} [DecidableEq α] [Finite α] {r m : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : ∀ S ∈ 𝒜, S.card = r) (hm : m ≤ 𝒜.card) :
    lowerShadowBound r m ≤ (∂ 𝒜).card := by
  have := Fintype.ofFinite α
  rcases r with _ | r
  · exact Nat.zero_le _
  let N := Fintype.card α + (m + r + 1)
  let φ : α ↪ Fin N := (Fintype.equivFin α).toEmbedding.trans (Fin.castAddEmb _)
  let 𝒞 : Finset (Finset (Fin N)) := univ.filter fun S => S.image Fin.val ∈ colexSegment (r + 1) m
  have h𝒞 : 𝒞.image (Finset.image Fin.val) = colexSegment (r + 1) m := by
    ext S
    rw [mem_image]
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact (mem_filter.mp hT).2
    · intro hS
      have h1 : S ⊆ range N := (subset_range_of_mem_colexSegment (lt_choose_add r m).le hS).trans
        (range_subset_range.mpr (Nat.le_add_left _ _))
      have h2 : (S.attachFin fun x hx => mem_range.mp (h1 hx)).image Fin.val = S := by
        ext x
        simp only [mem_image, mem_attachFin]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, mem_range.mp (h1 hx)⟩, hx, rfl⟩⟩
      exact ⟨_, mem_filter.mpr ⟨mem_univ _, h2.symm ▸ hS⟩, h2⟩
  have hinj : Function.Injective (Finset.image (Fin.val : Fin N → ℕ)) :=
    image_injective Fin.val_injective
  have h𝒞c : 𝒞.card = m := by
    rw [← card_image_of_injective 𝒞 hinj, h𝒞, card_colexSegment fun h =>
      absurd h (Nat.succ_ne_zero r)]
  have h𝒞i : IsInitSeg 𝒞 (r + 1) := by
    have h := isInitSeg_colexSegment (r + 1) m
    refine ⟨fun S hS => ?_, fun S T hS hT => ?_⟩
    · rw [← card_image_of_injective S Fin.val_injective]
      exact h.1 (mem_filter.mp hS).2
    · refine mem_filter.mpr ⟨mem_univ _, h.2 (mem_filter.mp hS).2 ⟨?_, ?_⟩⟩
      · exact (toColex_image_lt_toColex_image Fin.val_strictMono).mpr hT.1
      · rw [card_image_of_injective T Fin.val_injective, hT.2]
  have h1 := kruskal_katona (𝒜 := 𝒜.image (Finset.image φ)) (𝒞 := 𝒞) (r := r + 1) (by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    rw [card_image_of_injective T φ.injective, h𝒜 T hT]) (by
    rwa [h𝒞c, card_image_of_injective _ (image_injective φ.injective)]) h𝒞i
  rw [shadow_image φ.injective, card_image_of_injective _ (image_injective φ.injective),
    ← card_image_of_injective _ hinj, ← shadow_image Fin.val_injective, h𝒞,
    card_shadow_colexSegment] at h1
  exact h1

/-- The bound is monotone in the number of sets. -/
theorem lowerShadowBound_mono (r : ℕ) : Monotone (lowerShadowBound r) := fun m n hmn => by
  rw [← card_shadow_colexSegment, ← card_shadow_colexSegment]
  exact card_le_card (shadow_mono (colexSegment_mono r hmn))

end TopComb.AlgebraicShifting
