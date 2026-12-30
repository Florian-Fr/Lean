module

public import TopComb.Redistricting.Bands

/-!
# Paths within a two-column district

The vertical parts of a district meet in row `2*k`. Every other cell is adjacent to one of
these parts, even after the extension into the middle row of an odd grid.
-/

@[expose] public section

namespace TopComb.Redistricting.Bands

open Finset

variable {h k s i r : ℕ} {b : Bool} {c : Choices h k}

/-- A cell common to all choices for this district. -/
def anchor (h k s : ℕ) (b : Bool) (i : ℕ) : Cell := (start h s b + 2 * k, 2 * i)

theorem left_mem (hr : r < h) (hfree : r ∉ lower c b i) :
    (start h s b + r, 2 * i) ∈ district c s b i :=
  mem_district.mpr (.inr (mem_body.mpr (.inl (.inl ⟨r, hr, hfree, rfl⟩))))

theorem right_mem (hr : r < h) (hfree : r ∉ upper c b (i + 1)) :
    (start h s b + r, 2 * i + 1) ∈ district c s b i :=
  mem_district.mpr (.inr (mem_body.mpr (.inr (.inl ⟨r, hr, hfree, rfl⟩))))

theorem left_segment (hk : 4 * k < h) (hr : r ≤ 2 * k) :
    (start h s b + r, 2 * i) ∈ district c s b i :=
  left_mem (by omega) fun hm => (of_lower hm).2.2.1.not_ge hr

theorem right_segment (hr : 2 * k ≤ r) (hr' : r < h) :
    (start h s b + r, 2 * i + 1) ∈ district c s b i :=
  right_mem hr' fun hm => (of_upper hm).2.2.not_ge hr

theorem anchor_mem (hk : 4 * k < h) : anchor h k s b i ∈ district c s b i :=
  left_segment hk le_rfl

private theorem left_path (hk : 4 * k < h) (hr : r ≤ 2 * k) :
    Joined (district c s b i) (start h s b + r, 2 * i) (anchor h k s b i) := by
  apply Joined.column (by omega)
  intro y hy hy'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show start h s b ≤ y by omega)
  exact left_segment hk (by omega)

private theorem right_path (hk : 4 * k < h) (hr : 2 * k ≤ r) (hr' : r < h) :
    Joined (district c s b i) (start h s b + r, 2 * i + 1) (anchor h k s b i) := by
  apply Joined.symm
  refine (Joined.right (left_segment hk le_rfl) (right_segment le_rfl (by omega))).trans ?_
  apply Joined.column (by omega)
  intro y hy hy'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show start h s b ≤ y by omega)
  exact right_segment (by omega) (by omega)

private theorem body_path {p : Cell} (hk : 4 * k < h) (hp : p ∈ body c s b i) :
    Joined (district c s b i) p (anchor h k s b i) := by
  have hmem := mem_district.mpr (Or.inr hp)
  rcases mem_body.mp hp with
    ((⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩) | (⟨r, hr, _, rfl⟩ | ⟨r, hr, rfl⟩))
  · rcases le_total r (2 * k) with hle | hle
    · exact left_path hk hle
    · exact (Joined.right hmem (right_segment hle hr)).trans (right_path hk hle hr)
  · have hu := of_upper hr
    have ha := left_segment (c := c) (s := s) (b := b) (i := i) hk hu.2.2.le
    have he : 2 * i - 1 + 1 = 2 * i := by omega
    have hp := Joined.right hmem (by rw [he]; exact ha)
    rw [he] at hp
    exact hp.trans (left_path hk hu.2.2.le)
  · rcases le_total r (2 * k) with hle | hle
    · exact (Joined.right (left_segment hk hle) hmem).symm.trans (left_path hk hle)
    · exact right_path hk hle hr
  · have hl := of_lower hr
    exact (Joined.right (right_segment hl.2.2.1.le (by omega)) hmem).symm.trans
      (right_path hk hl.2.2.1.le (by omega))

private theorem tip_path (hk : 4 * k < h) :
    Joined (district c 1 b i) (tip h b i) (anchor h k 1 b i) := by
  have hm : tip h b i ∈ district c 1 b i := mem_district.mpr (.inl ⟨one_ne_zero, rfl⟩)
  cases b with
  | false =>
    have hr : 2 * k ≤ h - 1 := by omega
    have ha := right_segment (c := c) (s := 1) (b := false) (i := i) hr (by omega)
    have he : start h 1 false + (h - 1) + 1 = h := by simp [start]; omega
    have hp := Joined.down ha (by rw [he]; exact hm)
    rw [he] at hp
    exact hp.symm.trans (right_path hk hr (by omega))
  | true =>
    have ha := left_segment (c := c) (s := 1) (b := true) (i := i) hk (Nat.zero_le _)
    exact (Joined.down hm ha).trans (left_path hk (Nat.zero_le _))

/-- The exchanged cells and any extension into the middle row lie in the same connected
district as the two vertical segments. -/
theorem contiguous_district (hk : 4 * k < h) (hs : s ≤ 1) :
    Contiguous (district c s b i) := by
  have paths (p : Cell) (hp : p ∈ district c s b i) :
      Joined (district c s b i) p (anchor h k s b i) := by
    rcases mem_district.mp hp with ⟨hs', rfl⟩ | hb
    · rw [show s = 1 by omega]
      exact tip_path hk
    · exact body_path hk hb
  exact fun p hp q hq => (paths p hp).trans (paths q hq).symm

end TopComb.Redistricting.Bands
