module

public import TopComb.FairDivision.FlippingSequences
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Intervals of values, flips and flipping sequences

Lemmas 3.1, 3.2, 4.1 and 4.4 of arXiv:2612.09956. Let `v ≥ 0` be values of the elements of a set.
For a finite set `B` the paper writes `I(B)` for the interval from `v°(B) = lowValue v B`, the value
of `B` without its most valuable element, to the value of `B`; this is
`Set.Icc (lowValue v B) (∑ x ∈ B, v x)`.

The flipping sequence of `2 m` different elements `a 0, …, a (m - 1)`, `b 0, …, b (m - 1)` consists
of the bisections `(flipSet m a b i, flipSet m b a i)` for `i ≤ m`, where `flipSet m a b i` contains
`b j` for `j < i` and `a j` for `i ≤ j < m`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FairDivision

namespace ValuedNecklaces

variable {X : Type*} {v : X → ℝ}

/-- **Lemma 3.1 (a)** of arXiv:2612.09956: sets `B 1, …, B t` are envy-free up to one element if and
only if their intervals have a common point. The sets need not be disjoint. -/
theorem lemma_3_1_a {t : ℕ} (ht : 0 < t) (B : Fin t → Finset X) :
    IsEF1 v B ↔ (⋂ i, Set.Icc (lowValue v (B i)) (∑ x ∈ B i, v x)).Nonempty := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [isEF1_iff_exists_mem]
  simp only [Set.Nonempty, Set.mem_iInter]

variable [DecidableEq X]

/-- **Lemma 3.1 (b)** of arXiv:2612.09956: if `x ∉ D`, then the value of `D` lies in the interval of
`D + x`. -/
theorem lemma_3_1_b (hv : 0 ≤ v) {D : Finset X} {x : X} (hx : x ∉ D) :
    ∑ y ∈ D, v y ∈ Set.Icc (lowValue v (insert x D)) (∑ y ∈ insert x D, v y) :=
  sum_mem_Icc_insert hv hx

/-- **Lemma 3.1 (c)** of arXiv:2612.09956: if `x, y ∉ D` and `v x ≤ v y`, then both ends of the
interval of `D + x` are at most the corresponding ends of the interval of `D + y`. -/
theorem lemma_3_1_c (hv : 0 ≤ v) {D : Finset X} {x y : X} (hx : x ∉ D) (hy : y ∉ D)
    (hxy : v x ≤ v y) : ∑ z ∈ insert x D, v z ≤ ∑ z ∈ insert y D, v z ∧
      lowValue v (insert x D) ≤ lowValue v (insert y D) := by
  refine ⟨?_, lowValue_insert_le_lowValue_insert hx hy hv hxy⟩
  rw [sum_insert hx, sum_insert hy]
  linarith

/-- **Lemma 3.2** (Flip Lemma) of arXiv:2612.09956: if the bisections `(A, B)` and `(A', B')` differ
by a flip, `v(A) ≤ v(B)` and `v(A') ≥ v(B')`, then at least one of them is envy-free up to one
element. -/
theorem lemma_3_2 (hv : 0 ≤ v) {A B A' B' : Finset X} (hf : IsFlip A B A' B')
    (h : ∑ x ∈ A, v x ≤ ∑ x ∈ B, v x) (h' : ∑ x ∈ B', v x ≤ ∑ x ∈ A', v x) :
    IsEF1 v ![A, B] ∨ IsEF1 v ![A', B'] :=
  hf.isEF1_or_isEF1 hv h h'

/-- **Lemma 4.1** of arXiv:2612.09956: for every valuation `v ≥ 0`, some bisection of a flipping
sequence is envy-free up to one element. -/
theorem lemma_4_1 (hv : 0 ≤ v) {m : ℕ} {a b : ℕ → X} (h : IsFlipMatching m a b) :
    ∃ i ≤ m, IsEF1 v ![flipSet m a b i, flipSet m b a i] :=
  h.exists_isEF1 hv

omit [DecidableEq X] in
/-- **Envy-freeness of bisections** (Definition 1.1 of arXiv:2612.09956): a bisection `(A, B)`
with a nonempty part `A` and `v(A) ≥ v(B)` is envy-free up to one element if and only if `v(A) -
v(B) ≤ v x` for some `x ∈ A`. -/
theorem isEF1_bisection_iff (hv : 0 ≤ v) {A B : Finset X} (hA : A.Nonempty)
    (h : ∑ x ∈ B, v x ≤ ∑ x ∈ A, v x) :
    IsEF1 v ![A, B] ↔ ∃ x ∈ A, ∑ x ∈ A, v x - ∑ x ∈ B, v x ≤ v x := by
  rw [isEF1_pair_iff hv]
  constructor
  · rintro ⟨h1, -⟩
    obtain ⟨x, hx, hmax⟩ := exists_maxValue_eq (v := v) hA
    exact ⟨x, hx, by rw [lowValue, hmax] at h1; linarith⟩
  · rintro ⟨x, hx, h1⟩
    have h2 := le_maxValue (v := v) hx
    exact ⟨by rw [lowValue]; linarith, (lowValue_le hv B).trans h⟩

/-! ### The levels of a sequence of bisections -/

omit [DecidableEq X] in
/-- The number `L = min_i max {v°(A i), v°(B i)}` of a sequence of bisections `(A i, B i)`, for
`i = 0, …, m` (Lemma 4.4 of arXiv:2612.09956). -/
def lowLevel (v : X → ℝ) (m : ℕ) (A B : ℕ → Finset X) : ℝ :=
  (range (m + 1)).inf' nonempty_range_add_one fun i => max (lowValue v (A i)) (lowValue v (B i))

omit [DecidableEq X] in
/-- The number `H = max_i min {v(A i), v(B i)}` of a sequence of bisections `(A i, B i)`, for
`i = 0, …, m` (Lemma 4.4 of arXiv:2612.09956). -/
def highLevel (v : X → ℝ) (m : ℕ) (A B : ℕ → Finset X) : ℝ :=
  (range (m + 1)).sup' nonempty_range_add_one fun i => min (∑ x ∈ A i, v x) (∑ x ∈ B i, v x)

section Levels

omit [DecidableEq X]

variable {m : ℕ} {A B : ℕ → Finset X}

theorem lowLevel_le {i : ℕ} (hi : i ≤ m) :
    lowLevel v m A B ≤ max (lowValue v (A i)) (lowValue v (B i)) :=
  inf'_le (fun i => max (lowValue v (A i)) (lowValue v (B i))) (mem_range.2 (Nat.lt_succ_of_le hi))

theorem le_highLevel {i : ℕ} (hi : i ≤ m) :
    min (∑ x ∈ A i, v x) (∑ x ∈ B i, v x) ≤ highLevel v m A B :=
  le_sup' (fun i => min (∑ x ∈ A i, v x) (∑ x ∈ B i, v x)) (mem_range.2 (Nat.lt_succ_of_le hi))

theorem lowLevel_le_iff {q : ℝ} :
    lowLevel v m A B ≤ q ↔ ∃ i ≤ m, lowValue v (A i) ≤ q ∧ lowValue v (B i) ≤ q := by
  rw [lowLevel, inf'_le_iff]
  simp only [mem_range, Nat.lt_succ_iff, max_le_iff]

theorem le_highLevel_iff {q : ℝ} :
    q ≤ highLevel v m A B ↔ ∃ i ≤ m, q ≤ ∑ x ∈ A i, v x ∧ q ≤ ∑ x ∈ B i, v x := by
  rw [highLevel, le_sup'_iff]
  simp only [mem_range, Nat.lt_succ_iff, le_min_iff]

end Levels

/-- **Lemma 4.4 (a)** of arXiv:2612.09956: in a flipping sequence there is a bisection `i` with
`max {v°(A i), v°(B i)} ≤ min {v(A i), v(B i)}`; in particular `L ≤ H`. -/
theorem lemma_4_4_a (hv : 0 ≤ v) {m : ℕ} {a b : ℕ → X} (h : IsFlipMatching m a b) :
    (∃ i ≤ m, max (lowValue v (flipSet m a b i)) (lowValue v (flipSet m b a i)) ≤
      min (∑ x ∈ flipSet m a b i, v x) (∑ x ∈ flipSet m b a i, v x)) ∧
    lowLevel v m (flipSet m a b) (flipSet m b a) ≤
      highLevel v m (flipSet m a b) (flipSet m b a) := by
  obtain ⟨i, hi, hEF⟩ := h.exists_isEF1 hv
  obtain ⟨h1, h2⟩ := (isEF1_pair_iff hv).1 hEF
  have h3 := max_le (le_min (lowValue_le hv _) h1) (le_min h2 (lowValue_le hv _))
  exact ⟨⟨i, hi, h3⟩, (lowLevel_le hi).trans (h3.trans (le_highLevel hi))⟩

/-- **Lemma 4.4 (b)** of arXiv:2612.09956, the discrete Darboux property: for every `q ∈ [L, H]`
there is a bisection of the flipping sequence such that `q` lies in the intervals of both of its
sets. -/
theorem lemma_4_4_b (hv : 0 ≤ v) {m : ℕ} {a b : ℕ → X} (h : IsFlipMatching m a b) {q : ℝ}
    (hq : q ∈ Set.Icc (lowLevel v m (flipSet m a b) (flipSet m b a))
      (highLevel v m (flipSet m a b) (flipSet m b a))) :
    ∃ i ≤ m, q ∈ Set.Icc (lowValue v (flipSet m a b i)) (∑ x ∈ flipSet m a b i, v x) ∧
      q ∈ Set.Icc (lowValue v (flipSet m b a i)) (∑ x ∈ flipSet m b a i, v x) :=
  h.exists_mem_Icc hv (lowLevel_le_iff.1 hq.1) (le_highLevel_iff.1 hq.2)

end ValuedNecklaces
