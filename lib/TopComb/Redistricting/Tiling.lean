module

public import TopComb.Redistricting.Paths

/-!
# Tiling square grids of both parities

The districts in a band cover every cell in its first `2*h` columns. For odd width, their
extensions cover these columns in the middle row. The last column gives one further district.
The anchor of each district allows the exchanges to be read off from the unlabeled partition.
-/

@[expose] public section

namespace TopComb.Redistricting.Bands

open Finset

variable {h k s i r x : ℕ} {b : Bool} {c d : Choices h k}

/-- The two cells on each side of a boundary always belong to one of its districts. -/
theorem band_cover (c : Choices h k) (s : ℕ) (b : Bool) (hr : r < h) (hx : x < 2 * h) :
    ∃ i < h, (start h s b + r, x) ∈ district c s b i := by
  let i := x / 2
  have hi : i < h := by omega
  rcases show x = 2 * i ∨ x = 2 * i + 1 by omega with he | he
  · rw [he]
    by_cases hm : r ∈ lower c b i
    · have := of_lower hm
      refine ⟨i - 1, by omega, mem_district.mpr (.inr (mem_body.mpr (.inr (.inr ?_))))⟩
      exact ⟨r, by rwa [show i - 1 + 1 = i by omega], by simp; omega⟩
    · exact ⟨i, hi, left_mem hr hm⟩
  · rw [he]
    by_cases hm : r ∈ upper c b (i + 1)
    · have := of_upper hm
      refine ⟨i + 1, by omega, mem_district.mpr (.inr (mem_body.mpr (.inl (.inr ?_))))⟩
      exact ⟨r, hm, by simp; omega⟩
    · exact ⟨i, hi, right_mem hr hm⟩

theorem middle_cover (c : Choices h k) (hx : x < 2 * h) :
    ∃ b i, i < h ∧ (h, x) ∈ district c 1 b i := by
  refine ⟨decide (x = 2 * (x / 2)), x / 2, by omega, mem_district.mpr (.inl ⟨one_ne_zero, ?_⟩)⟩
  simp only [tip, decide_eq_true_eq, Prod.mk.injEq, true_and, eq_self]
  split <;> omega

/-- Index the last column, if present, by the distinguished label `(false, h)`. -/
def labels (h s : ℕ) : Finset (Bool × ℕ) :=
  if s = 0 then univ ×ˢ range h else insert (false, h) (univ ×ˢ range h)

/-- District with a given label. -/
def block (c : Choices h k) (s : ℕ) (a : Bool × ℕ) : Finset Cell :=
  if a.2 < h then district c s a.1 a.2 else range (2 * h + s) ×ˢ {2 * h}

/-- Forget the labels of the constructed districts. -/
def tiling (c : Choices h k) (s : ℕ) : Finset (Finset Cell) :=
  (labels h s).image (block c s)

theorem mem_labels : (b, i) ∈ labels h s ↔ (s ≠ 0 ∧ b = false ∧ i = h) ∨ i < h := by
  by_cases hs : s = 0 <;> simp [labels, hs]

theorem card_labels (hs : s ≤ 1) : #(labels h s) = 2 * h + s := by
  rw [labels]
  split
  · subst s
    simp
  · rw [card_insert_of_notMem (by simp)]
    simp only [card_product, card_range, card_univ, Fintype.card_bool]
    omega

theorem column_contiguous (n x : ℕ) : Contiguous (range n ×ˢ {x}) := by
  have paths (p : Cell) (hp : p ∈ range n ×ˢ ({x} : Finset ℕ)) :
      Joined (range n ×ˢ {x}) (0, x) p := by
    obtain ⟨y, z⟩ := p
    simp only [mem_product, mem_range, mem_singleton] at hp
    obtain ⟨hy, rfl⟩ := hp
    apply Joined.column (Nat.zero_le _)
    intro t _ ht
    exact mem_product.mpr ⟨mem_range.mpr (ht.trans_lt hy), mem_singleton_self _⟩
  exact fun p hp q hq => (paths p hp).symm.trans (paths q hq)

theorem district_mem (hi : i < h) : district c s b i ∈ tiling c s := by
  exact mem_image.mpr ⟨(b, i), mem_labels.mpr (.inr hi), ite_eq_left hi⟩

private theorem blocks_cover (c : Choices h k) (hs : s ≤ 1) (p : Cell)
    (hp : p ∈ board (2 * h + s)) : ∃ a ∈ labels h s, p ∈ block c s a := by
  obtain ⟨y, x⟩ := p
  simp only [board, mem_product, mem_range] at hp
  by_cases hx : x < 2 * h
  · have aux (b : Bool) (r : ℕ) (hr : r < h) (he : start h s b + r = y) :
        ∃ a ∈ labels h s, (y, x) ∈ block c s a := by
      obtain ⟨i, hi, hm⟩ := band_cover c s b hr hx
      rw [he] at hm
      exact ⟨(b, i), mem_labels.mpr (.inr hi), by simpa [block, hi]⟩
    by_cases hy : y < h
    · exact aux false y hy (by simp [start])
    by_cases ht : h + s ≤ y
    · exact aux true (y - (h + s)) (by omega) (by simp [start]; omega)
    have he : y = h := by omega
    have h1 : s = 1 := by omega
    subst y s
    obtain ⟨b, i, hi, hm⟩ := middle_cover c hx
    exact ⟨(b, i), mem_labels.mpr (.inr hi), by simpa [block, hi]⟩
  · refine ⟨(false, h), mem_labels.mpr (.inl ⟨by omega, rfl, rfl⟩), ?_⟩
    simp only [block, lt_self_iff_false, ite_false, mem_product, mem_range, mem_singleton]
    omega

/-- Every set of independent boundary choices gives a plan. -/
theorem tiling_isPlan (c : Choices h k) (hk : 4 * k < h) (hs : s ≤ 1) :
    IsPlan (2 * h + s) (tiling c s) := by
  refine isPlan_image (labels h s) (block c s) (by omega) (card_labels hs) ?_ ?_
    (blocks_cover c hs)
  · intro a _
    unfold block
    split
    · exact card_district hk hs
    · simp
  · intro a _
    unfold block
    split
    · exact contiguous_district hk hs
    · exact column_contiguous _ _

private theorem district_eq (hk : 4 * k < h) (hs : s ≤ 1) (he : tiling c s = tiling d s)
    (hi : i < h) (b : Bool) : district c s b i = district d s b i := by
  have hd : district d s b i ∈ tiling c s := he.symm ▸ district_mem hi
  exact (tiling_isPlan c hk hs).eq_of_mem (district_mem hi) hd (anchor_mem hk) (anchor_mem hk)

private theorem no_tip (hr : r < h) (hs : s ≠ 0) :
    (start h s b + r, x) ≠ tip h b i := by
  intro he
  have hy := (Prod.mk.inj he).1
  cases b <;> simp [start] at hy <;> omega

private theorem lower_iff (hr : r < h) : r ∈ lower c b i ↔
    (start h s b + r, 2 * i) ∉ district c s b i := by
  refine ⟨fun hm hp => ?_, fun hn => by_contra fun hfree => hn (left_mem hr hfree)⟩
  rcases mem_district.mp hp with ⟨hs, he⟩ | hp
  · exact no_tip hr hs he
  have := of_lower hm
  rcases mem_body.mp hp with
    ((⟨t, _, ht, he⟩ | ⟨t, _, he⟩) | (⟨t, _, _, he⟩ | ⟨t, _, he⟩)) <;>
    obtain ⟨hy, hx⟩ := Prod.mk.inj he
  · exact ht ((Nat.add_left_cancel hy).symm ▸ hm)
  all_goals omega

private theorem upper_iff (hr : r < h) : r ∈ upper c b (i + 1) ↔
    (start h s b + r, 2 * i + 1) ∉ district c s b i := by
  refine ⟨fun hm hp => ?_, fun hn => by_contra fun hfree => hn (right_mem hr hfree)⟩
  rcases mem_district.mp hp with ⟨hs, he⟩ | hp
  · exact no_tip hr hs he
  rcases mem_body.mp hp with
    ((⟨t, _, _, he⟩ | ⟨t, _, he⟩) | (⟨t, _, ht, he⟩ | ⟨t, _, he⟩)) <;>
    obtain ⟨hy, hx⟩ := Prod.mk.inj he
  · omega
  · omega
  · exact ht ((Nat.add_left_cancel hy).symm ▸ hm)
  · omega

/-- The selected rows can be recovered from the unlabeled plan. -/
theorem tiling_injective (hk : 4 * k < h) (hs : s ≤ 1) :
    Function.Injective (fun c : Choices h k => tiling c s) := by
  intro c d he
  funext a
  obtain ⟨b, j⟩ := a
  have hi : (j : ℕ) + 1 < h := by omega
  have ht : 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 < h := ⟨Nat.succ_pos _, hi⟩
  have hu : upper c b (j + 1) = upper d b (j + 1) := by
    ext r
    by_cases hr : r < h
    · rw [upper_iff (s := s) hr, upper_iff (s := s) hr, district_eq hk hs he (by omega)]
    · exact iff_of_false (fun hm => by have := of_upper hm; omega)
        (fun hm => by have := of_upper hm; omega)
  have hl : lower c b (j + 1) = lower d b (j + 1) := by
    ext r
    by_cases hr : r < h
    · rw [lower_iff (s := s) hr, lower_iff (s := s) hr, district_eq hk hs he hi]
    · exact iff_of_false (fun hm => by have := of_lower hm; omega)
        (fun hm => by have := of_lower hm; omega)
  simp only [upper, lower, exchange, dite_eq_left ht, Nat.add_sub_cancel, Fin.eta] at hu hl
  exact Prod.ext (Subtype.ext hu) (Subtype.ext hl)

end TopComb.Redistricting.Bands
