module

public import ValuedNecklaces.Intervals
public import Mathlib.Tactic.Ring

/-!
# Segments, windows and the Shift Lemma

Example 4.3, Corollary 5.3 and Lemma 5.4 of arXiv:2612.09956. The numbers `c i ≥ 0` are indexed by
the natural numbers. A segment is a set `{p, …, p + 2 m - 1}`, and its windows are the sets
`window m (p + g) = {p + g, …, p + g + m - 1}` for `g ≤ m`. A sequence that is indexed by the
integers modulo `N` gives a periodic sequence on the natural numbers, and a segment of `2 m ≤ N`
consecutive indices modulo `N` corresponds to a segment of natural numbers.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision

namespace ValuedNecklaces

variable {m p g : ℕ} {c : ℕ → ℝ}

/-- The set `{p, …, p + m - 1}` of `m` consecutive indices. -/
def window (m p : ℕ) : Finset ℕ := Ico p (p + m)

/-- The rest `{p, …, p + 2 m - 1} \ window m (p + g)` of a segment after the removal of a window. -/
def windowCompl (m p g : ℕ) : Finset ℕ := Ico p (p + 2 * m) \ window m (p + g)

theorem mem_window {i : ℕ} : i ∈ window m p ↔ p ≤ i ∧ i < p + m := mem_Ico

theorem mem_windowCompl {i : ℕ} :
    i ∈ windowCompl m p g ↔ (p ≤ i ∧ i < p + 2 * m) ∧ ¬ (p + g ≤ i ∧ i < p + g + m) := by
  rw [windowCompl, mem_sdiff, mem_Ico, mem_window]

theorem isFlipMatching_window (m p : ℕ) :
    IsFlipMatching m (fun i => p + i) fun i => p + m + i :=
  ⟨fun _ _ _ _ h => Nat.add_left_cancel h, fun _ _ _ _ h => Nat.add_left_cancel h,
    fun i hi j _ h => by omega⟩

/-- **Example 4.3** of arXiv:2612.09956: the windows of a segment are the first sets of a flipping
sequence, in which the window loses its first element and gains the element after it. -/
theorem flipSet_window (hg : g ≤ m) :
    flipSet m (fun i => p + i) (fun i => p + m + i) g = window m (p + g) := by
  ext i
  rw [mem_flipSet, mem_window]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hjm, rfl⟩) <;> omega
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge i (p + m) with h | h
    · exact Or.inr ⟨i - p, by omega, by omega, by omega⟩
    · exact Or.inl ⟨i - (p + m), by omega, by omega⟩

theorem flipSet_windowCompl (hg : g ≤ m) :
    flipSet m (fun i => p + m + i) (fun i => p + i) g = windowCompl m p g := by
  ext i
  rw [mem_flipSet, mem_windowCompl]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hjm, rfl⟩) <;> omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases lt_or_ge i (p + g) with h | h
    · exact Or.inl ⟨i - p, by omega, by omega⟩
    · exact Or.inr ⟨i - (p + m), by omega, by omega, by omega⟩

/-- The number `H(P) = max_g min {v(W), v(P \ W)}`, where `W` runs over the windows of the segment
`P = {p, …, p + 2 m - 1}` (Section 5 of arXiv:2612.09956). -/
def segHigh (c : ℕ → ℝ) (m p : ℕ) : ℝ :=
  highLevel c m (fun g => window m (p + g)) (windowCompl m p)

/-- The number `L(P) = min_g max {v°(W), v°(P \ W)}`, where `W` runs over the windows of the segment
`P = {p, …, p + 2 m - 1}` (Section 5 of arXiv:2612.09956). -/
def segLow (c : ℕ → ℝ) (m p : ℕ) : ℝ :=
  lowLevel c m (fun g => window m (p + g)) (windowCompl m p)

theorem segHigh_eq : segHigh c m p = highLevel c m (flipSet m (fun i => p + i) fun i => p + m + i)
    (flipSet m (fun i => p + m + i) fun i => p + i) :=
  sup'_congr nonempty_range_add_one rfl fun g hg => by
    have hg : g ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hg)
    rw [flipSet_window hg, flipSet_windowCompl hg]

theorem segLow_eq : segLow c m p = lowLevel c m (flipSet m (fun i => p + i) fun i => p + m + i)
    (flipSet m (fun i => p + m + i) fun i => p + i) :=
  inf'_congr nonempty_range_add_one rfl fun g hg => by
    have hg : g ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hg)
    rw [flipSet_window hg, flipSet_windowCompl hg]

/-- **Corollary 5.3 (a)** of arXiv:2612.09956: `L(P) ≤ H(P)` for every segment. -/
theorem corollary_5_3_a (hc : 0 ≤ c) (m p : ℕ) : segLow c m p ≤ segHigh c m p := by
  rw [segLow_eq, segHigh_eq]
  exact (lemma_4_4_a hc (isFlipMatching_window m p)).2

/-- **Corollary 5.3 (b)** of arXiv:2612.09956: for every segment `P` and every `q ∈ [L(P), H(P)]`
there is a window `W` of `P` such that `q` lies in the intervals of `W` and `P \ W`. -/
theorem corollary_5_3_b (hc : 0 ≤ c) {q : ℝ} (hq : q ∈ Set.Icc (segLow c m p) (segHigh c m p)) :
    ∃ g ≤ m, q ∈ Set.Icc (lowValue c (window m (p + g))) (∑ i ∈ window m (p + g), c i) ∧
      q ∈ Set.Icc (lowValue c (windowCompl m p g)) (∑ i ∈ windowCompl m p g, c i) := by
  rw [segLow_eq, segHigh_eq] at hq
  obtain ⟨g, hg, h⟩ := lemma_4_4_b hc (isFlipMatching_window m p) hq
  rw [flipSet_window hg, flipSet_windowCompl hg] at h
  exact ⟨g, hg, h⟩

/-! ### The Shift Lemma -/

/-- The argument of the Shift Lemma: let `Z j` be the windows `{p + j, …, p + j + m - 1}` for
`1 ≤ j ≤ m`, and let `Q j` be the other elements of `{p + 1, …, p + 2 m - 1}`. Then not every `j`
satisfies both `v(Z j) < s` or `v(Q j + x) < s`, and `v°(Z j) > s` or `v°(Q j + y) > s`, where `x`
and `y` are elements outside of `{p + 1, …, p + 2 m - 1}`. -/
theorem false_of_forall_window (hc : 0 ≤ c) (hm : 1 ≤ m) {s : ℝ} {x y : ℕ}
    (hx : x ∉ Ico (p + 1) (p + 2 * m)) (hy : y ∉ Ico (p + 1) (p + 2 * m))
    (hA : ∀ j, 1 ≤ j → j ≤ m → ∑ i ∈ window m (p + j), c i < s ∨
      ∑ i ∈ insert x (Ico (p + 1) (p + 2 * m) \ window m (p + j)), c i < s)
    (hB : ∀ j, 1 ≤ j → j ≤ m → s < lowValue c (window m (p + j)) ∨
      s < lowValue c (insert y (Ico (p + 1) (p + 2 * m) \ window m (p + j)))) : False := by
  set Q : ℕ → Finset ℕ := fun j => Ico (p + 1) (p + 2 * m) \ window m (p + j) with hQ
  have htype : ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ window m (p + j), c i < s ∧ s < ∑ i ∈ Q j, c i) ∨
      (∑ i ∈ Q j, c i < s ∧ s < lowValue c (window m (p + j))) := by
    intro j h1 h2
    have hxQ := sum_mem_Icc_insert hc fun h : x ∈ Q j => hx (mem_sdiff.1 h).1
    have hyQ := sum_mem_Icc_insert hc fun h : y ∈ Q j => hy (mem_sdiff.1 h).1
    have hlow := lowValue_le hc (window m (p + j))
    rcases hA j h1 h2 with h | h
    · exact Or.inl ⟨h, ((hB j h1 h2).resolve_left fun h' => by linarith).trans_le hyQ.1⟩
    · have h3 := hxQ.2.trans_lt h
      exact Or.inr ⟨h3, (hB j h1 h2).resolve_right fun h' => by linarith [h'.trans_le hyQ.1]⟩
  -- consecutive windows have the same type
  have hstep : ∀ j, 1 ≤ j → j < m →
      ∃ D : Finset ℕ, ∑ i ∈ D, c i ∈ Set.Icc (lowValue c (window m (p + j)))
          (∑ i ∈ window m (p + j), c i) ∧
        ∑ i ∈ D, c i ∈ Set.Icc (lowValue c (window m (p + (j + 1))))
          (∑ i ∈ window m (p + (j + 1)), c i) := by
    intro j h1 h2
    have e1 : window m (p + j) = insert (p + j) (Ico (p + j + 1) (p + j + m)) := by
      ext i; rw [mem_window, mem_insert, mem_Ico]; omega
    have e2 : window m (p + (j + 1)) = insert (p + j + m) (Ico (p + j + 1) (p + j + m)) := by
      ext i; rw [mem_window, mem_insert, mem_Ico]; omega
    rw [e1, e2]
    exact ⟨_, sum_mem_Icc_insert hc (by simp), sum_mem_Icc_insert hc (by simp)⟩
  have h1 : window m (p + 1) = insert (p + m) (Q m) := by
    ext i; rw [hQ, mem_window, mem_insert, mem_sdiff, mem_Ico, mem_window]; omega
  have h2 : window m (p + m) = insert (p + m) (Q 1) := by
    ext i; rw [hQ, mem_window, mem_insert, mem_sdiff, mem_Ico, mem_window]; omega
  have h3 : p + m ∉ Q m := by rw [hQ, mem_sdiff, mem_window]; omega
  have h4 : p + m ∉ Q 1 := by rw [hQ, mem_sdiff, mem_window]; omega
  have h5 := sum_mem_Icc_insert hc h3
  have h6 := sum_mem_Icc_insert hc h4
  rw [← h1] at h5
  rw [← h2] at h6
  rcases htype 1 le_rfl hm with h | h
  · have hall : ∀ j, 1 ≤ j → j ≤ m → ∑ i ∈ window m (p + j), c i < s ∧ s < ∑ i ∈ Q j, c i := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => h
      | succ j hj ih =>
        intro hjm
        refine (htype (j + 1) (by omega) hjm).resolve_right fun h' => ?_
        obtain ⟨D, hD1, hD2⟩ := hstep j hj hjm
        linarith [(ih (by omega)).1, hD1.2, hD2.1, h'.2]
    linarith [(hall m hm le_rfl).2, h5.2, h.1]
  · have hall : ∀ j, 1 ≤ j → j ≤ m →
        ∑ i ∈ Q j, c i < s ∧ s < lowValue c (window m (p + j)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => h
      | succ j hj ih =>
        intro hjm
        refine (htype (j + 1) (by omega) hjm).resolve_left fun h' => ?_
        obtain ⟨D, hD1, hD2⟩ := hstep j hj hjm
        linarith [(ih (by omega)).2, hD1.1, hD2.2, h'.1]
    linarith [(hall m hm le_rfl).2, h6.1, h.1]

theorem windowCompl_eq_insert_left {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) :
    windowCompl m p j = insert p (Ico (p + 1) (p + 2 * m) \ window m (p + j)) := by
  ext i
  rw [mem_windowCompl, mem_insert, mem_sdiff, mem_Ico, mem_window]
  omega

theorem windowCompl_eq_insert_right {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) :
    windowCompl m (p + 1) (j - 1) =
      insert (p + 2 * m) (Ico (p + 1) (p + 2 * m) \ window m (p + j)) := by
  ext i
  rw [mem_windowCompl, mem_insert, mem_sdiff, mem_Ico, mem_window]
  omega

/-- **Lemma 5.4** (Shift Lemma) of arXiv:2612.09956: for the segments `P = {p, …, p + 2 m - 1}` and
`P + 1 = {p + 1, …, p + 2 m}` one has `L(P + 1) ≤ H(P)` and `L(P) ≤ H(P + 1)`. -/
theorem lemma_5_4 (hc : 0 ≤ c) (hm : 1 ≤ m) (p : ℕ) :
    segLow c m (p + 1) ≤ segHigh c m p ∧ segLow c m p ≤ segHigh c m (p + 1) := by
  have hshift : ∀ j, 1 ≤ j → p + 1 + (j - 1) = p + j := fun j hj => by omega
  have hp : p ∉ Ico (p + 1) (p + 2 * m) := by simp
  have hp' : p + 2 * m ∉ Ico (p + 1) (p + 2 * m) := by simp
  constructor <;> by_contra! hlt <;> obtain ⟨s, hs1, hs2⟩ := exists_between hlt
  · refine false_of_forall_window hc hm hp hp' (s := s) (fun j h1 h2 => ?_) fun j h1 h2 => ?_
    · have h := (le_highLevel (v := c) (A := fun g => window m (p + g)) (B := windowCompl m p)
        h2).trans_lt hs1
      rwa [min_lt_iff, windowCompl_eq_insert_left h1 h2] at h
    · have h := hs2.trans_le (lowLevel_le (v := c) (m := m) (A := fun g => window m (p + 1 + g))
        (B := windowCompl m (p + 1)) (i := j - 1) (by omega))
      rwa [lt_max_iff, windowCompl_eq_insert_right h1 h2, hshift j h1] at h
  · refine false_of_forall_window hc hm hp' hp (s := s) (fun j h1 h2 => ?_) fun j h1 h2 => ?_
    · have h := (le_highLevel (v := c) (m := m) (A := fun g => window m (p + 1 + g))
        (B := windowCompl m (p + 1)) (i := j - 1) (by omega)).trans_lt hs1
      rwa [min_lt_iff, windowCompl_eq_insert_right h1 h2, hshift j h1] at h
    · have h := hs2.trans_le (lowLevel_le (v := c) (A := fun g => window m (p + g))
        (B := windowCompl m p) h2)
      rwa [lt_max_iff, windowCompl_eq_insert_left h1 h2] at h

end ValuedNecklaces
