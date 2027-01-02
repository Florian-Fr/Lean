module

public import ValuedNecklaces.Circle

/-!
# Three thieves and one color

Theorem 5.1 and Lemmas 5.6 to 5.8 of arXiv:2612.09956. The values `a 0, …, a (3 m - 1)` are extended
to a sequence `c` on the natural numbers with the period `3 m`. For an index `p` the set
`window m p = {p, …, p + m - 1}` is the arc `Y_p` of the paper, and the segment
`{p + m, …, p + 3 m - 1}` is its complement in the circle. The index `p` is good if the interval of
`Y_p` meets the interval `[L, H]` of this segment.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {m p : ℕ} {c : ℕ → ℝ}

/-- The index `p` is **too large** (Definition 5.5 of arXiv:2612.09956). -/
def IsTooLarge (c : ℕ → ℝ) (m p : ℕ) : Prop := segHigh c m (p + m) < lowValue c (window m p)

/-- The index `p` is **too small** (Definition 5.5 of arXiv:2612.09956). -/
def IsTooSmall (c : ℕ → ℝ) (m p : ℕ) : Prop := ∑ i ∈ window m p, c i < segLow c m (p + m)

/-- The index `p` is **good** if it is neither too large nor too small (Definition 5.5 of
arXiv:2612.09956). -/
def IsGood (c : ℕ → ℝ) (m p : ℕ) : Prop := ¬ IsTooLarge c m p ∧ ¬ IsTooSmall c m p

/-- **Lemma 5.6** of arXiv:2612.09956: if `p` is good, then for some `g ≤ m` the arc `Y_p`, the
window `Z = {p + m + g, …, p + 2 m + g - 1}` of the segment `P = {p + m, …, p + 3 m - 1}` and the
rest `P \ Z` are envy-free up to one term. -/
theorem lemma_5_6 (hc : 0 ≤ c) (hp : IsGood c m p) :
    ∃ g ≤ m, IsEF1 c ![window m p, window m (p + m + g), windowCompl m (p + m) g] := by
  obtain ⟨h1, h2⟩ := hp
  rw [IsTooLarge, not_lt] at h1
  rw [IsTooSmall, not_lt] at h2
  have h3 := corollary_5_3_a hc m (p + m)
  have h4 := lowValue_le hc (window m p)
  obtain ⟨g, hg, hg1, hg2⟩ := corollary_5_3_b hc (m := m) (p := p + m)
    (q := max (lowValue c (window m p)) (segLow c m (p + m))) ⟨le_max_right _ _, max_le h1 h3⟩
  refine ⟨g, hg, (isEF1_iff_exists_mem _).2
    ⟨max (lowValue c (window m p)) (segLow c m (p + m)), ?_⟩⟩
  exact Fin.forall_fin_succ.2 ⟨⟨le_max_left _ _, max_le h4 h2⟩, Fin.forall_fin_two.2 ⟨hg1, hg2⟩⟩

theorem windowCompl_zero : windowCompl m p 0 = window m (p + m) := by
  ext i
  rw [mem_windowCompl, mem_window]
  omega

theorem min_le_segHigh (c : ℕ → ℝ) (m p : ℕ) :
    min (∑ i ∈ window m p, c i) (∑ i ∈ window m (p + m), c i) ≤ segHigh c m p := by
  have h := le_highLevel (v := c) (m := m) (A := fun g => window m (p + g))
    (B := windowCompl m p) (Nat.zero_le m)
  rwa [windowCompl_zero, add_zero] at h

theorem segLow_le_max (c : ℕ → ℝ) (m p : ℕ) :
    segLow c m p ≤ max (lowValue c (window m p)) (lowValue c (window m (p + m))) := by
  have h := lowLevel_le (v := c) (m := m) (A := fun g => window m (p + g))
    (B := windowCompl m p) (Nat.zero_le m)
  rwa [windowCompl_zero, add_zero] at h

/-- **Lemma 5.7** of arXiv:2612.09956: for a sequence with the period `3 m` and every `p`, among the
indices `p`, `p + m`, `p + 2 m` there are one that is not too large and one that is not too
small. -/
theorem lemma_5_7 (hc : 0 ≤ c) (hper : ∀ i, c (i + 3 * m) = c i) (p : ℕ) :
    (∃ j < 3, ¬ IsTooLarge c m (p + j * m)) ∧ ∃ j < 3, ¬ IsTooSmall c m (p + j * m) := by
  have hv : ∀ q, ∑ i ∈ window m (q + 3 * m), c i = ∑ i ∈ window m q, c i := sum_window_add hper
  have hlow : ∀ q, lowValue c (window m (q + 3 * m)) = lowValue c (window m q) :=
    lowValue_window_add hper
  have e0 : p + 0 * m = p := by ring
  have e0' : p + 1 * m = p + m := by ring
  have e0'' : p + 2 * m = p + m + m := by ring
  have e1 : p + m + m + m = p + 3 * m := by ring
  have e2 : p + 3 * m + m = p + m + 3 * m := by ring
  have f0 := lowValue_le hc (window m p)
  have f1 := lowValue_le hc (window m (p + m))
  have f2 := lowValue_le hc (window m (p + m + m))
  constructor <;> by_contra! hno
  · have h0 : segHigh c m (p + m) < lowValue c (window m p) := e0 ▸ hno 0 (by omega)
    have h1 : segHigh c m (p + m + m) < lowValue c (window m (p + m)) := e0' ▸ hno 1 (by omega)
    have h2 : segHigh c m (p + m + m + m) < lowValue c (window m (p + m + m)) :=
      e0'' ▸ hno 2 (by omega)
    have g0 := (min_le_segHigh c m (p + m)).trans_lt h0
    have g1 := (min_le_segHigh c m (p + m + m)).trans_lt h1
    have g2 := (min_le_segHigh c m (p + m + m + m)).trans_lt h2
    rw [e1, hv] at g1
    rw [e1, e2, hv, hv] at g2
    rcases min_lt_iff.1 g0 with g0 | g0 <;> rcases min_lt_iff.1 g1 with g1 | g1 <;>
      rcases min_lt_iff.1 g2 with g2 | g2 <;> linarith
  · have h0 : ∑ i ∈ window m p, c i < segLow c m (p + m) := e0 ▸ hno 0 (by omega)
    have h1 : ∑ i ∈ window m (p + m), c i < segLow c m (p + m + m) := e0' ▸ hno 1 (by omega)
    have h2 : ∑ i ∈ window m (p + m + m), c i < segLow c m (p + m + m + m) :=
      e0'' ▸ hno 2 (by omega)
    have g0 := h0.trans_le (segLow_le_max c m (p + m))
    have g1 := h1.trans_le (segLow_le_max c m (p + m + m))
    have g2 := h2.trans_le (segLow_le_max c m (p + m + m + m))
    rw [e1, hlow] at g1
    rw [e1, e2, hlow, hlow] at g2
    rcases lt_max_iff.1 g0 with g0 | g0 <;> rcases lt_max_iff.1 g1 with g1 | g1 <;>
      rcases lt_max_iff.1 g2 with g2 | g2 <;> linarith

/-- **Lemma 5.8** of arXiv:2612.09956: it is not possible that one of the indices `p` and `p + 1` is
too large and the other one is too small. -/
theorem lemma_5_8 (hc : 0 ≤ c) (hm : 1 ≤ m) (p : ℕ) :
    ¬ (IsTooLarge c m p ∧ IsTooSmall c m (p + 1)) ∧
      ¬ (IsTooSmall c m p ∧ IsTooLarge c m (p + 1)) := by
  have e1 : window m p = insert p (Ico (p + 1) (p + m)) := by
    ext i; rw [mem_window, mem_insert, mem_Ico]; omega
  have e2 : window m (p + 1) = insert (p + m) (Ico (p + 1) (p + m)) := by
    ext i; rw [mem_window, mem_insert, mem_Ico]; omega
  have h1 := sum_mem_Icc_insert hc (by simp : p ∉ Ico (p + 1) (p + m))
  have h2 := sum_mem_Icc_insert hc (by simp : p + m ∉ Ico (p + 1) (p + m))
  rw [← e1] at h1
  rw [← e2] at h2
  obtain ⟨h3, h4⟩ := lemma_5_4 hc hm (p + m)
  have e3 : p + m + 1 = p + 1 + m := by ring
  rw [e3] at h3 h4
  constructor <;> rintro ⟨h5, h6⟩ <;> unfold IsTooLarge at * <;> unfold IsTooSmall at * <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- There is a good index. -/
theorem exists_isGood (hc : 0 ≤ c) (hm : 1 ≤ m) (hper : ∀ i, c (i + 3 * m) = c i) :
    ∃ p, IsGood c m p := by
  obtain ⟨j₁, -, h₁⟩ := (lemma_5_7 hc hper 0).1
  obtain ⟨j₂, -, h₂⟩ := (lemma_5_7 hc hper (0 + j₁ * m)).2
  by_contra hno
  rw [not_exists] at hno
  have hall : ∀ t, IsTooSmall c m (0 + j₁ * m + t) := by
    intro t
    induction t with
    | zero => exact by_contra fun h => hno _ ⟨h₁, h⟩
    | succ t ih =>
      by_contra h
      exact (lemma_5_8 hc hm (0 + j₁ * m + t)).2 ⟨ih, by_contra fun h' => hno _ ⟨h', h⟩⟩
  exact h₂ (hall _)

/-- **Theorem 5.1** of arXiv:2612.09956: for `m ≥ 1` and numbers `a 0, …, a (3 m - 1) ≥ 0` the
indices can be divided into three sets of `m` elements that are envy-free up to one term, with at
most four cuts. -/
theorem theorem_5_1 (hm : 1 ≤ m) (a : Fin (3 * m) → ℝ) (ha : 0 ≤ a) :
    ∃ p : Fin (3 * m) → Fin 3, (∀ i, #(bundle p i) = m) ∧ IsEF1 a (bundle p) ∧ numCuts p ≤ 4 := by
  have hn : 0 < 3 * m := by omega
  have hc : 0 ≤ fun i => a (residue hn i) := fun i => ha _
  obtain ⟨q, hq⟩ := exists_isGood hc hm fun i => congrArg a (residue_add hn i)
  obtain ⟨g, hg, hEF⟩ := lemma_5_6 hc hq
  exact exists_three_arcs hn a hg hEF

/-- **Theorem 1.5** of arXiv:2612.09956: for `t = 2` and `t = 3`, a sequence of `t m` nonnegative
numbers can be divided into `t` sets of `m` terms with sums that are envy-free up to one term, with
at most `2 (t - 1)` cuts. -/
theorem theorem_1_5 {t : ℕ} (ht : t = 2 ∨ t = 3) (hm : 1 ≤ m) (a : Fin (t * m) → ℝ) (ha : 0 ≤ a) :
    ∃ p : Fin (t * m) → Fin t,
      (∀ i, #(bundle p i) = m) ∧ IsEF1 a (bundle p) ∧ numCuts p ≤ 2 * (t - 1) := by
  rcases ht with rfl | rfl
  · obtain ⟨g, -, P, -, h⟩ := corollary_4_2 m a ha
    exact ⟨P, h⟩
  · exact theorem_5_1 hm a ha

end ValuedNecklaces
