module

public import TopComb.Cuttings.RegionScheme
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.NAry

@[expose] public section

/-!
# Intervals between points on a line

The points of a finite linear order `α` are the objects of a decomposition scheme: a finite set `S`
divides the line into open intervals between consecutive points of `S`, two of which are unbounded.
`TopComb.intervalScheme` is the `TopComb.RegionScheme` in which an interval is given by its ends
`l, r : Option α`, where `none` stands for an end at infinity. The defining set consists of the
ends, and the conflict list of the points inside.

* `intervalScheme_definedByAtMost`: (C0) with the constant `2`.
* `card_regions_intervalScheme`: `S` has exactly `|S| + 1` intervals, so that (C3) holds with
  `A = 1` and `k = 1` (`intervalScheme_sizeAtMost`).
* `exists_mem_conflict_intervalScheme`: every point outside `S` lies in one of the intervals.
* `bernoulliMean_card_long_intervals_le`: for `1 ≤ r ≤ n / 2` a random sample of `n` points with
  probability `r / n` has on average at most `768 · 2 ^ (-t) r` intervals that contain at least
  `t n / r` of the points.

This is the one-dimensional case of the decompositions in Section 6.5 of J. Matoušek, *Lectures on
Discrete Geometry*.
-/

open Finset

namespace TopComb

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The points between the ends `l` and `r`, where `none` is an end at infinity. -/
def intervalPoints (Δ : Option α × Option α) : Finset α :=
  {x | (∀ a ∈ Δ.1, a < x) ∧ ∀ b ∈ Δ.2, x < b}

/-- **The scheme of intervals between consecutive points.** The regions of `S` are the pairs of ends
in `S`, in their order, without a point of `S` between them. -/
def intervalScheme (α : Type*) [LinearOrder α] [Fintype α] :
    RegionScheme α (Option α × Option α) :=
  RegionScheme.ofRegions {Δ | ∀ a ∈ Δ.1, ∀ b ∈ Δ.2, a < b}
    (fun Δ => Δ.1.toFinset ∪ Δ.2.toFinset) intervalPoints

theorem mem_intervalPoints {Δ : Option α × Option α} {x : α} :
    x ∈ intervalPoints Δ ↔ (∀ a ∈ Δ.1, a < x) ∧ ∀ b ∈ Δ.2, x < b := by
  simp [intervalPoints]

theorem mem_regions_intervalScheme {S : Finset α} {Δ : Option α × Option α} :
    Δ ∈ (intervalScheme α).regions S ↔ (∀ a ∈ Δ.1, ∀ b ∈ Δ.2, a < b) ∧ (∀ a ∈ Δ.1, a ∈ S) ∧
      (∀ b ∈ Δ.2, b ∈ S) ∧ ∀ x ∈ S, x ∉ intervalPoints Δ := by
  simp only [intervalScheme, RegionScheme.ofRegions, mem_filter, mem_univ, true_and,
    disjoint_right, Finset.subset_iff, mem_union, Option.mem_toFinset, or_imp, forall_and,
    and_assoc]

/-- An interval is defined by at most two points. -/
theorem intervalScheme_definedByAtMost : (intervalScheme α).DefinedByAtMost 2 := by
  rintro S ⟨l, r⟩ -
  refine (card_union_le _ _).trans ?_
  rcases l with _ | l <;> rcases r with _ | r <;> simp

/-- **A set with `s` elements has `s + 1` intervals.** -/
theorem card_regions_intervalScheme (S : Finset α) :
    #((intervalScheme α).regions S) = #S + 1 := by
  rw [← card_insertNone]
  refine card_nbij Prod.fst ?_ ?_ ?_
  · intro Δ hΔ
    have h := (mem_regions_intervalScheme.1 hΔ).2.1
    exact mem_insertNone.2 h
  · rintro ⟨l, r⟩ h ⟨l', r'⟩ h' (rfl : l = l')
    obtain ⟨h1, -, h3, h4⟩ := mem_regions_intervalScheme.1 h
    obtain ⟨h1', -, h3', h4'⟩ := mem_regions_intervalScheme.1 h'
    simp only [mem_intervalPoints, not_and, not_forall] at h1 h3 h4 h1' h3' h4'
    congr 1
    rcases r with _ | b <;> rcases r' with _ | b'
    · rfl
    · obtain ⟨c, hc, -⟩ := h4 b' (h3' b' rfl) fun a ha => h1' a ha b' rfl
      cases hc
    · obtain ⟨c, hc, -⟩ := h4' b (h3 b rfl) fun a ha => h1 a ha b rfl
      cases hc
    · obtain ⟨c, hc, h5⟩ := h4 b' (h3' b' rfl) fun a ha => h1' a ha b' rfl
      obtain ⟨c', hc', h5'⟩ := h4' b (h3 b rfl) fun a ha => h1 a ha b rfl
      cases hc
      cases hc'
      rw [le_antisymm (not_lt.1 h5) (not_lt.1 h5')]
  · intro l hl
    have hl' := mem_insertNone.1 (mem_coe.1 hl)
    set T := {b ∈ S | ∀ a ∈ l, a < b}
    rcases T.eq_empty_or_nonempty with hT | hT
    · refine ⟨(l, none), mem_regions_intervalScheme.2 ⟨by simp, hl', by simp, fun x hx h => ?_⟩,
        rfl⟩
      exact notMem_empty x (hT ▸ mem_filter.2 ⟨hx, (mem_intervalPoints.1 h).1⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (T.min'_mem hT)
      refine ⟨(l, some (T.min' hT)), mem_regions_intervalScheme.2 ⟨?_, hl', ?_, fun x hx h => ?_⟩,
        rfl⟩
      · rintro a ha b ⟨⟩
        exact h2 a ha
      · rintro b ⟨⟩
        exact h1
      · obtain ⟨h3, h4⟩ := mem_intervalPoints.1 h
        exact (h4 _ rfl).not_ge (T.min'_le x (mem_filter.2 ⟨hx, h3⟩))

/-- (C3) with `A = 1` and `k = 1`. -/
theorem intervalScheme_sizeAtMost : (intervalScheme α).SizeAtMost 1 1 := fun S => by
  rw [card_regions_intervalScheme]
  simp

/-- **The intervals of `S` cover the points outside `S`.** -/
theorem exists_mem_conflict_intervalScheme (S : Finset α) {x : α} (hx : x ∉ S) :
    ∃ Δ ∈ (intervalScheme α).regions S, x ∈ (intervalScheme α).conflict Δ := by
  set L := {a ∈ S | a < x} with hL
  have key : ∃ l : Option α, (∀ a ∈ l, a ∈ S ∧ a < x) ∧ ∀ y ∈ S, y < x → ∃ a ∈ l, y ≤ a := by
    rcases L.eq_empty_or_nonempty with h | h
    · exact ⟨none, by simp, fun y hy hyx => absurd (h ▸ mem_filter.2 ⟨hy, hyx⟩) (notMem_empty y)⟩
    · refine ⟨some (L.max' h), ?_, fun y hy hyx =>
        ⟨_, rfl, L.le_max' y (mem_filter.2 ⟨hy, hyx⟩)⟩⟩
      rintro a ⟨⟩
      exact mem_filter.1 (L.max'_mem h)
  obtain ⟨l, h1, h2⟩ := key
  have hl : l ∈ S.insertNone := mem_insertNone.2 fun a ha => (h1 a ha).1
  have key2 : ∃ r : Option α, (∀ b ∈ r, b ∈ S ∧ x < b) ∧ ∀ y ∈ S, x < y → ∃ b ∈ r, b ≤ y := by
    set U := {b ∈ S | x < b}
    rcases U.eq_empty_or_nonempty with h | h
    · exact ⟨none, by simp, fun y hy hyx => absurd (h ▸ mem_filter.2 ⟨hy, hyx⟩) (notMem_empty y)⟩
    · refine ⟨some (U.min' h), ?_, fun y hy hyx =>
        ⟨_, rfl, U.min'_le y (mem_filter.2 ⟨hy, hyx⟩)⟩⟩
      rintro b ⟨⟩
      exact mem_filter.1 (U.min'_mem h)
  obtain ⟨r, h3, h4⟩ := key2
  refine ⟨(l, r), mem_regions_intervalScheme.2 ⟨fun a ha b hb => (h1 a ha).2.trans (h3 b hb).2,
    fun a ha => (h1 a ha).1, fun b hb => (h3 b hb).1, fun y hy h => ?_⟩,
    mem_intervalPoints.2 ⟨fun a ha => (h1 a ha).2, fun b hb => (h3 b hb).2⟩⟩
  obtain ⟨h5, h6⟩ := mem_intervalPoints.1 h
  rcases lt_trichotomy y x with hyx | rfl | hyx
  · obtain ⟨a, ha, hya⟩ := h2 y hy hyx
    exact (h5 a ha).not_ge hya
  · exact hx hy
  · obtain ⟨b, hb, hby⟩ := h4 y hy hyx
    exact (h6 b hb).not_ge hby

/-- **Long intervals are rare**: if each of `n` points is chosen with probability `r / n`, where
`1 ≤ r ≤ n / 2`, then the expected number of intervals that contain at least `t n / r` of the points
is at most `768 · 2 ^ (-t) r`. -/
theorem bernoulliMean_card_long_intervals_le (V : Finset α) {r t : ℝ} (hr : 1 ≤ r)
    (hrV : r ≤ #V / 2) (ht : 0 ≤ t) :
    FiniteSample.bernoulliMean (r / #V) V (fun S =>
      (#{Δ ∈ (intervalScheme α).regions S | t * (#V / r) ≤ #(intervalPoints Δ ∩ V)} : ℝ)) ≤
      768 * (2 : ℝ) ^ (-t) * r := by
  have h := RegionScheme.bernoulliMean_card_conflict_le (V := V) intervalScheme_definedByAtMost
    intervalScheme_sizeAtMost hr hrV ht
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

end TopComb
