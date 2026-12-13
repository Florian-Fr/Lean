module

public import FairDivisionKKM.Necklace.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced subnecklaces (Lemmas 2.8 and 2.9)

In the proof of Theorem 2.7 of arXiv:1701.04955 a necklace with two kinds of beads (black and
white) is placed on the interval `[0, k]`. A subnecklace `[x, x + b]` is balanced if it contains the
fraction `b / k` of each color. Since the two colors fill the interval, this is a condition on the
black beads alone: with `F` the cumulative function of the black beads, `[x, x + b]` is balanced if
`F (x + b) - F x = b / k * (F k - F 0)` (`IsBalancedWindow`). The lemmas hold for every function
`F` continuous on `[0, k]`.

* **Lemma 2.8** (`lemma_2_8`): if `b` divides `k`, there is a balanced subnecklace of length `b`.
* **Lemma 2.9** (`lemma_2_9`): for `1 ≤ b ≤ k - 1` there is a balanced subnecklace of length `b`
  or of length `k - b`.

Both proofs use the intermediate value theorem on the window function, at points where its values
add up to zero. For Lemma 2.9 these are the `k` windows of length `b` that start at the integer
points of the necklace closed up into a circle; this is the paper's argument with the `b` copies
of the necklace folded back onto one.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace FairDivisionKKM

/-- The window `[x, x + b]` lies in `[0, k]` and contains the fraction `b / k` of the increment of
`F` (for a necklace of black and white beads on `[0, k]`, with `F` the cumulative function of
the black beads: the subnecklace `[x, x + b]` is balanced). -/
def IsBalancedWindow (F : ℝ → ℝ) (k : ℕ) (x : ℝ) (b : ℕ) : Prop :=
  0 ≤ x ∧ x + b ≤ k ∧ F (x + b) - F x = b / k * (F k - F 0)

/-- A continuous function whose values at finitely many points of an interval add up to zero has
a zero in the interval. -/
theorem exists_zero_of_sum_eq_zero {g : ℝ → ℝ} {lo hi : ℝ} (hg : ContinuousOn g (Icc lo hi))
    {n : ℕ} (hn : 1 ≤ n) (pts : ℕ → ℝ) (hpts : ∀ i < n, pts i ∈ Icc lo hi)
    (hsum : ∑ i ∈ range n, g (pts i) = 0) : ∃ x ∈ Icc lo hi, g x = 0 := by
  have hne : (range n).Nonempty := ⟨0, by simp; omega⟩
  obtain ⟨i, hmi, hgi⟩ : ∃ i ∈ range n, g (pts i) ≤ 0 := by
    by_contra h
    push Not at h
    have := sum_pos h hne
    linarith
  obtain ⟨i', hmi', hgi'⟩ : ∃ i ∈ range n, 0 ≤ g (pts i) := by
    by_contra h
    push Not at h
    have := sum_lt_sum_of_nonempty hne h
    simp only [sum_const_zero] at this
    linarith
  have hsub : uIcc (pts i) (pts i') ⊆ Icc lo hi :=
    uIcc_subset_Icc (hpts i (mem_range.mp hmi)) (hpts i' (mem_range.mp hmi'))
  obtain ⟨x, hx, hgx⟩ :=
    intermediate_value_uIcc (hg.mono hsub) (mem_uIcc.mpr (Or.inl ⟨hgi, hgi'⟩))
  exact ⟨x, hsub hx, hgx⟩

/-- **Lemma 2.8** of arXiv:1701.04955. If `b` divides `k`, every necklace of two colors on
`[0, k]` (cumulative function `F` of one color, continuous on `[0, k]`) has a balanced subnecklace
of length `b`. -/
theorem lemma_2_8 {k b : ℕ} (hk : 1 ≤ k) (hbk : b ∣ k) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 k)) : ∃ x, IsBalancedWindow F k x b := by
  obtain ⟨n, rfl⟩ := hbk
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hk
    · exact h
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set D := F ((b * n : ℕ) : ℝ) - F 0 with hD
  set g : ℝ → ℝ := fun x ↦ F (x + b) - F x - b / ((b * n : ℕ) : ℝ) * D with hg
  have hcont : ContinuousOn g (Icc 0 ((b * n : ℕ) - b)) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ F (x + b)) (Icc 0 ((b * n : ℕ) - b)) := by
      refine hF.comp (continuousOn_id.add continuousOn_const) ?_
      intro x hx
      simp only [Set.mem_Icc] at hx ⊢
      push_cast at hx ⊢
      constructor <;> nlinarith
    have h2 : ContinuousOn F (Icc 0 ((b * n : ℕ) - b)) := by
      refine hF.mono ?_
      intro x hx
      simp only [Set.mem_Icc] at hx ⊢
      push_cast at hx ⊢
      constructor <;> nlinarith
    exact (h1.sub h2).sub continuousOn_const
  have hsum : ∑ i ∈ range n, g (i * b) = 0 := by
    have htel := sum_range_sub (fun i : ℕ ↦ F (i * b)) n
    have e1 : ∀ i : ℕ, g (i * b) =
        (F (((i + 1 : ℕ) : ℝ) * b) - F ((i : ℝ) * b)) - b / ((b * n : ℕ) : ℝ) * D := by
      intro i
      simp only [hg]
      rw [show ((i + 1 : ℕ) : ℝ) * b = i * b + b by push_cast; ring]
    rw [sum_congr rfl (fun i _ ↦ e1 i), sum_sub_distrib, htel]
    simp only [sum_const, card_range, nsmul_eq_mul, hD, Nat.cast_zero, zero_mul]
    field_simp
    push_cast
    ring_nf
  obtain ⟨x, hx, hgx⟩ := exists_zero_of_sum_eq_zero hcont hn (fun i ↦ i * b) (by
    intro i hi
    simp only [Set.mem_Icc]
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    push_cast
    constructor
    · positivity
    · nlinarith) hsum
  simp only [Set.mem_Icc] at hx
  refine ⟨x, hx.1, by push_cast at hx ⊢; linarith, ?_⟩
  simp only [hg] at hgx
  linarith

/-- The window function of Lemma 2.9: the increment of `F` on the window of length `b` starting
at `x`, read on the circle obtained by closing up `[0, k]`. -/
def circWindow (F : ℝ → ℝ) (k b : ℕ) (x : ℝ) : ℝ :=
  F (min (x + b) k) - F x + F (max (x + b - k) 0) - F 0

theorem circWindow_nat (F : ℝ → ℝ) {k b : ℕ} (hbk : b ≤ k) {i : ℕ} (hi : i < k) :
    circWindow F k b i = ∑ r ∈ range b, (F (((i + r) % k : ℕ) + 1) - F ((i + r) % k : ℕ)) := by
  unfold circWindow
  by_cases hib : i + b ≤ k
  · have hib' : ((i : ℝ) + b) ≤ k := by exact_mod_cast hib
    rw [min_eq_left hib', max_eq_right (by linarith)]
    have hmod : ∀ r ∈ range b, (i + r) % k = i + r := fun r hr ↦
      Nat.mod_eq_of_lt (by simp at hr; omega)
    rw [sum_congr rfl (fun r hr ↦ by rw [hmod r hr])]
    have := sum_range_sub (fun r : ℕ ↦ F ((i + r : ℕ) : ℝ)) b
    push_cast at this ⊢
    simp only [← add_assoc] at this
    rw [this]
    simp only [add_zero]
    ring
  · push Not at hib
    have hib' : (k : ℝ) < (i : ℝ) + b := by exact_mod_cast hib
    rw [min_eq_right hib'.le, max_eq_left (by linarith)]
    obtain ⟨e, he⟩ : ∃ e, i + b = k + e := ⟨i + b - k, by omega⟩
    have hsplit := sum_range_add_sum_Ico (fun r ↦ F (((i + r) % k : ℕ) + 1) - F ((i + r) % k : ℕ))
      (show k - i ≤ b by omega)
    rw [← hsplit]
    have h1 : ∑ r ∈ range (k - i), (F (((i + r) % k : ℕ) + 1) - F ((i + r) % k : ℕ)) =
        F k - F i := by
      rw [sum_congr rfl (fun r hr ↦ by
        rw [Nat.mod_eq_of_lt (show i + r < k by simp at hr; omega)])]
      have := sum_range_sub (fun r : ℕ ↦ F ((i + r : ℕ) : ℝ)) (k - i)
      push_cast at this ⊢
      simp only [← add_assoc] at this
      rw [this, Nat.cast_sub hi.le]
      ring_nf
    have h2 : ∑ r ∈ Ico (k - i) b, (F (((i + r) % k : ℕ) + 1) - F ((i + r) % k : ℕ)) =
        F e - F 0 := by
      rw [sum_Ico_eq_sum_range]
      rw [show b - (k - i) = e by omega]
      rw [sum_congr rfl (fun s hs ↦ by
        rw [show i + (k - i + s) = s + k * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show s < k by simp at hs; omega)])]
      have := sum_range_sub (fun r : ℕ ↦ F (r : ℝ)) e
      push_cast at this ⊢
      rw [this]
    rw [h1, h2]
    have : (i : ℝ) + b - k = e := by
      have : ((i + b : ℕ) : ℝ) = ((k + e : ℕ) : ℝ) := by rw [he]
      push_cast at this
      linarith
    rw [this]
    ring

theorem continuousOn_circWindow {F : ℝ → ℝ} {k b : ℕ} (hbk : b ≤ k)
    (hF : ContinuousOn F (Icc 0 k)) : ContinuousOn (circWindow F k b) (Icc 0 k) := by
  have hbR : (b : ℝ) ≤ k := by exact_mod_cast hbk
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have c1 : Continuous fun x : ℝ ↦ min (x + b) k := (continuous_id.add continuous_const).min
    continuous_const
  have c2 : Continuous fun x : ℝ ↦ max (x + b - k) 0 :=
    ((continuous_id.add continuous_const).sub continuous_const).max continuous_const
  have h1 : ContinuousOn (fun x : ℝ ↦ F (min (x + b) k)) (Icc 0 k) := by
    refine hF.comp c1.continuousOn ?_
    intro x hx
    simp only [Set.mem_Icc] at hx ⊢
    exact ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
  have h2 : ContinuousOn (fun x : ℝ ↦ F (max (x + b - k) 0)) (Icc 0 k) := by
    refine hF.comp c2.continuousOn ?_
    intro x hx
    simp only [Set.mem_Icc] at hx ⊢
    exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
  unfold circWindow
  exact ((h1.sub hF).add h2).sub continuousOn_const

/-- **Lemma 2.9** of arXiv:1701.04955. For `1 ≤ b ≤ k - 1`, every necklace of two colors on
`[0, k]` (cumulative function `F` of one color, continuous on `[0, k]`) has a balanced
subnecklace of length `b` or of length `k - b`. -/
theorem lemma_2_9 {k b : ℕ} (hb : 1 ≤ b) (hbk : b + 1 ≤ k) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 k)) :
    (∃ x, IsBalancedWindow F k x b) ∨ ∃ x, IsBalancedWindow F k x (k - b) := by
  have hk : 1 ≤ k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set D := F k - F 0 with hD
  set u : ℕ → ℝ := fun j ↦ F ((j : ℝ) + 1) - F j with hu
  have hsumu : ∑ j ∈ range k, u j = D := by
    have := sum_range_sub (fun j : ℕ ↦ F (j : ℝ)) k
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
    simpa [hu, hD] using this
  -- the windows at the integer points cover the circle `b` times
  have hshift : ∀ r : ℕ, ∑ i ∈ range k, u ((i + r) % k) = D := by
    intro r
    have : NeZero k := ⟨by omega⟩
    rw [← hsumu, ← Fin.sum_univ_eq_sum_range (fun i ↦ u ((i + r) % k)),
      ← Fin.sum_univ_eq_sum_range u]
    have := Equiv.sum_comp (Equiv.addRight (Fin.ofNat k r)) (fun i : Fin k ↦ u i)
    rw [← this]
    refine sum_congr rfl (fun i _ ↦ ?_)
    simp [Fin.val_add, Nat.add_mod_mod]
  have hW : ∑ i ∈ range k, circWindow F k b i = b * D := by
    rw [sum_congr rfl (fun i hi ↦ circWindow_nat F (by omega) (mem_range.mp hi)), sum_comm]
    rw [sum_congr rfl (fun r _ ↦ hshift r)]
    simp
  set g : ℝ → ℝ := fun x ↦ circWindow F k b x - b / k * D with hg
  have hcont : ContinuousOn g (Icc 0 k) :=
    (continuousOn_circWindow (by omega) hF).sub continuousOn_const
  have hsum : ∑ i ∈ range k, g i = 0 := by
    simp only [hg, sum_sub_distrib, hW, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨x, hx, hgx⟩ := exists_zero_of_sum_eq_zero hcont hk (fun i ↦ (i : ℝ)) (by
    intro i hi
    simp only [Set.mem_Icc]
    exact ⟨Nat.cast_nonneg i, by exact_mod_cast hi.le⟩) hsum
  simp only [Set.mem_Icc] at hx
  simp only [hg, circWindow] at hgx
  by_cases hxb : x + b ≤ k
  · left
    rw [min_eq_left hxb, max_eq_right (by linarith)] at hgx
    exact ⟨x, hx.1, hxb, by linarith⟩
  · right
    push Not at hxb
    rw [min_eq_right hxb.le, max_eq_left (by linarith)] at hgx
    refine ⟨x + b - k, by linarith, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega)]
      linarith
    · rw [Nat.cast_sub (by omega)]
      have e : x + b - k + (k - b) = x := by ring
      rw [e]
      field_simp
      field_simp at hgx
      linarith

end FairDivisionKKM
