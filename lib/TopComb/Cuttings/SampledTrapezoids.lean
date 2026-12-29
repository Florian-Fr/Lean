module

public import TopComb.Cuttings.LineCuttings
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Cuttings from random draws

Let `n` lines be given, and let `S` be the set of the lines that occur in `s ≥ 6 r ln n` independent
random draws with replacement. A trapezoid whose interior meets more than `n / r` lines is missed by
all draws with probability less than `n ^ (-6)`. The number of the trapezoids that occur in the
vertical decomposition for some set of lines is less than `n ^ 6`. So with positive probability no
trapezoid of the vertical decomposition for `S` meets more than `n / r` lines. This gives
`1/r`-cuttings with `O(r² log² n)` members.

A sequence of draws is a function `ω : Fin s → ι`, and probabilities are the numbers of the
sequences, divided by `n ^ s`.

## Main definitions

* `possibleTrapezoids l`: a finite set that contains all trapezoids that can occur.

## Main results

* `mem_possibleTrapezoids`, `card_possibleTrapezoids_lt`: **fewer than `n ^ 6` possible
  trapezoids**.
* `card_draws_lt`: **the sampling lemma**: fewer than `n ^ s` sequences are bad.
* `exists_isCutting_log`: **the weaker cutting lemma** with at most `200 r² ln² n` generalized
  triangles.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 4.6.1.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ} {S : Finset ι} {Δ : Set (ℝ × ℝ)}

/-! ### The number of possible trapezoids -/

open scoped Classical in
/-- The possible abscissas of a vertical side that contains a vertex on the line `l i`: the
abscissas of the crossings with the other lines. -/
def crossingEnds (l : ι → ℝ × ℝ) (i : ι) : Finset ℝ :=
  (Finset.univ.erase i).image fun j => crossingAbscissa (l i) (l j)

open scoped Classical in
/-- The trapezoids with the lower line `g`, the upper line `h` and vertical sides at the abscissas
in `A`, which may be missing. -/
def trapezoidsWith (l : ι → ℝ × ℝ) (g h : Option ι) (A : Finset ℝ) : Finset (Set (ℝ × ℝ)) :=
  (Finset.insertNone A ×ˢ Finset.insertNone A).image fun p =>
    trapezoid p.1 p.2 (g.map l) (h.map l)

open scoped Classical in
/-- **The possible trapezoids** for a family of lines: the plane, the trapezoids with one of the
lower and the upper side, and those with both sides. Each vertical side contains a crossing on the
lower or the upper line. -/
def possibleTrapezoids (l : ι → ℝ × ℝ) : Finset (Set (ℝ × ℝ)) :=
  trapezoidsWith l none none ∅ ∪
    ((Finset.univ.biUnion fun i => trapezoidsWith l (some i) none (crossingEnds l i)) ∪
      ((Finset.univ.biUnion fun i => trapezoidsWith l none (some i) (crossingEnds l i)) ∪
        (Finset.univ : Finset ι).offDiag.biUnion fun p =>
          trapezoidsWith l (some p.1) (some p.2) (crossingEnds l p.1 ∪ crossingEnds l p.2)))

omit [Fintype ι] in
theorem mem_trapezoidsWith {g h : Option ι} {A : Finset ℝ} {L R : Option ℝ}
    (hL : ∀ c ∈ L, c ∈ A) (hR : ∀ c ∈ R, c ∈ A) :
    trapezoid L R (g.map l) (h.map l) ∈ trapezoidsWith l g h A := by
  classical
  exact Finset.mem_image.2 ⟨(L, R), Finset.mem_product.2 ⟨Finset.mem_insertNone.2 hL,
    Finset.mem_insertNone.2 hR⟩, rfl⟩

omit [Fintype ι] in
theorem card_trapezoidsWith_le (g h : Option ι) (A : Finset ℝ) :
    (trapezoidsWith l g h A).card ≤ (A.card + 1) ^ 2 := by
  classical
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_insertNone, sq]

/-- **Every trapezoid of the vertical decomposition** for a set of lines of the family is one of the
possible trapezoids. -/
theorem mem_possibleTrapezoids (hΔ : Δ ∈ lineDecomposition l S) : Δ ∈ possibleTrapezoids l := by
  classical
  obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
  have h1 : ∀ c, (c ∈ L ∨ c ∈ R) → ∃ i, (i ∈ g ∨ i ∈ h) ∧ c ∈ crossingEnds l i := by
    intro c hc
    obtain ⟨i, hi, j, -, hij, h1⟩ := T.exists_vertex c hc
    refine ⟨i, hi, Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨fun h => hij (by rw [h]),
      Finset.mem_univ j⟩, ?_⟩⟩
    exact ((lineHeight_eq_iff (fst_ne_of_lineHeight_eq hij h1)).1 h1).symm
  rw [T.eq_trapezoid, possibleTrapezoids, Finset.mem_union, Finset.mem_union, Finset.mem_union]
  rcases g with _ | i <;> rcases h with _ | j
  · refine .inl (mem_trapezoidsWith (fun c hc => ?_) fun c hc => ?_)
    · obtain ⟨i, hi, -⟩ := h1 c (.inl hc)
      simp at hi
    · obtain ⟨i, hi, -⟩ := h1 c (.inr hc)
      simp at hi
  · refine .inr (.inr (.inl (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
      mem_trapezoidsWith (fun c hc => ?_) fun c hc => ?_⟩)))
    · obtain ⟨i, hi, h2⟩ := h1 c (.inl hc)
      have h3 : j = i := by simpa using hi
      exact h3 ▸ h2
    · obtain ⟨i, hi, h2⟩ := h1 c (.inr hc)
      have h3 : j = i := by simpa using hi
      exact h3 ▸ h2
  · refine .inr (.inl (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      mem_trapezoidsWith (fun c hc => ?_) fun c hc => ?_⟩))
    · obtain ⟨j, hj, h2⟩ := h1 c (.inl hc)
      have h3 : i = j := by simpa using hj
      exact h3 ▸ h2
    · obtain ⟨j, hj, h2⟩ := h1 c (.inr hc)
      have h3 : i = j := by simpa using hj
      exact h3 ▸ h2
  · have hij : i ≠ j := by
      rintro rfl
      obtain ⟨x, hx⟩ := T.exists_mem_between
      exact lt_irrefl _ (T.lt i rfl i rfl x hx)
    have h2 : ∀ c, (c ∈ L ∨ c ∈ R) → c ∈ crossingEnds l i ∪ crossingEnds l j := fun c hc => by
      obtain ⟨k, hk, h3⟩ := h1 c hc
      rcases hk with hk | hk
      · have h4 : i = k := by simpa using hk
        exact Finset.mem_union_left _ (h4 ▸ h3)
      · have h4 : j = k := by simpa using hk
        exact Finset.mem_union_right _ (h4 ▸ h3)
    exact .inr (.inr (.inr (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_offDiag.2
      ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, mem_trapezoidsWith (fun c hc => h2 c (.inl hc))
        fun c hc => h2 c (.inr hc)⟩)))

/-- **The number of the possible trapezoids** is at most `4 n⁴`. -/
theorem card_possibleTrapezoids_le (l : ι → ℝ × ℝ) :
    ((possibleTrapezoids l).card : ℝ) ≤
      Fintype.card ι * (Fintype.card ι - 1) * (2 * Fintype.card ι - 1) ^ 2 +
        2 * Fintype.card ι ^ 3 + 1 := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have := Fintype.card_eq_zero_iff.1 h0
    have h1 := card_trapezoidsWith_le (l := l) none none ∅
    simp only [possibleTrapezoids, Finset.univ_eq_empty, Finset.biUnion_empty, Finset.offDiag_empty,
      Finset.union_empty]
    rw [h0]
    have h2 : ((trapezoidsWith l none none ∅).card : ℝ) ≤ 1 := by exact_mod_cast h1
    norm_num
    exact_mod_cast h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
  have hends : ∀ i, (crossingEnds l i).card ≤ m := fun i => by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hm]
    exact le_rfl
  have h1 := card_trapezoidsWith_le (l := l) none none ∅
  have h2 : (Finset.univ.biUnion fun i => trapezoidsWith l (some i) none (crossingEnds l i)).card ≤
      (m + 1) * (m + 1) ^ 2 := by
    rw [← hm, ← Finset.card_univ (α := ι)]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => (card_trapezoidsWith_le _ _ _).trans ?_
    rw [Finset.card_univ, hm]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (hends i)) 2
  have h3 : (Finset.univ.biUnion fun i => trapezoidsWith l none (some i) (crossingEnds l i)).card ≤
      (m + 1) * (m + 1) ^ 2 := by
    rw [← hm, ← Finset.card_univ (α := ι)]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => (card_trapezoidsWith_le _ _ _).trans ?_
    rw [Finset.card_univ, hm]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (hends i)) 2
  have h4 : ((Finset.univ : Finset ι).offDiag.biUnion fun p => trapezoidsWith l (some p.1)
      (some p.2) (crossingEnds l p.1 ∪ crossingEnds l p.2)).card ≤
      (m + 1) * m * (2 * m + 1) ^ 2 := by
    have h5 : (Finset.univ : Finset ι).offDiag.card = (m + 1) * m := by
      rw [Finset.offDiag_card, Finset.card_univ, hm, ← Nat.mul_sub_one, Nat.add_sub_cancel]
    rw [← h5]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun p _ => (card_trapezoidsWith_le _ _ _).trans ?_
    refine Nat.pow_le_pow_left (Nat.succ_le_succ ((Finset.card_union_le _ _).trans ?_)) 2
    have h6 := hends p.1
    have h7 := hends p.2
    omega
  have h5 : (possibleTrapezoids l).card ≤
      1 + ((m + 1) * (m + 1) ^ 2 + ((m + 1) * (m + 1) ^ 2 + (m + 1) * m * (2 * m + 1) ^ 2)) := by
    unfold possibleTrapezoids
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (by simpa using h1) ?_)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add h2 ?_)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h3 h4)
  have h6 : ((possibleTrapezoids l).card : ℝ) ≤
      1 + ((m + 1) * (m + 1) ^ 2 + ((m + 1) * (m + 1) ^ 2 + (m + 1) * m * (2 * m + 1) ^ 2)) := by
    exact_mod_cast h5
  rw [hm]
  push_cast
  refine h6.trans (le_of_eq ?_)
  ring

/-- **There are fewer than `n ^ 6` possible trapezoids** for `n ≥ 2` lines. -/
theorem card_possibleTrapezoids_lt (l : ι → ℝ × ℝ) (hn : 2 ≤ Fintype.card ι) :
    ((possibleTrapezoids l).card : ℝ) < (Fintype.card ι : ℝ) ^ 6 := by
  refine (card_possibleTrapezoids_le l).trans_lt ?_
  have h1 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ)
  have h2 : 4 * n ^ 4 ≤ n ^ 6 := by
    have h3 : n ^ 6 = n ^ 4 * n ^ 2 := by ring
    have h4 : (0 : ℝ) ≤ n ^ 4 := by positivity
    have h5 : 4 ≤ n ^ 2 := by nlinarith
    rw [h3, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 h4
  have h3 : n * (n - 1) * (2 * n - 1) ^ 2 + 2 * n ^ 3 + 1 =
      4 * n ^ 4 - (6 * n ^ 3 - 5 * n ^ 2 + n - 1) := by
    ring
  have h4 : 0 < 6 * n ^ 3 - 5 * n ^ 2 + n - 1 := by
    have h5 : 6 * n ^ 3 - 5 * n ^ 2 = n ^ 2 * (6 * n - 5) := by ring
    have h6 : 0 ≤ n ^ 2 * (6 * n - 5) := mul_nonneg (sq_nonneg n) (by linarith)
    linarith
  linarith

/-! ### The draws -/

open scoped Classical in
/-- The set of the elements that occur in a sequence of draws. -/
def drawn {s : ℕ} (ω : Fin s → ι) : Finset ι := Finset.univ.image ω

omit [Fintype ι] in
theorem mem_drawn {s : ℕ} {ω : Fin s → ι} {i : ι} : i ∈ drawn ω ↔ ∃ a, ω a = i := by
  simp [drawn]

omit [Fintype ι] in
theorem card_drawn_le {s : ℕ} (ω : Fin s → ι) : (drawn ω).card ≤ s := by
  classical
  exact Finset.card_image_le.trans_eq (Finset.card_fin s)

open scoped Classical in
/-- **All draws miss a large set** with probability at most `n ^ (-6)`: if `|I| > n / r` and
`s ≥ 6 r ln n`, then at most `n ^ s / n ^ 6` sequences of `s` draws contain no element of `I`. -/
theorem card_draws_disjoint_le {r : ℝ} (hr : 0 < r) (hn : 1 ≤ Fintype.card ι) {s : ℕ}
    (hs : 6 * r * Real.log (Fintype.card ι) ≤ s) {I : Finset ι}
    (hI : (Fintype.card ι : ℝ) / r < I.card) :
    ((Finset.univ.filter fun ω : Fin s → ι => Disjoint I (drawn ω)).card : ℝ) *
      (Fintype.card ι : ℝ) ^ 6 ≤ (Fintype.card ι : ℝ) ^ s := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h1 : (Finset.univ.filter fun ω : Fin s → ι => Disjoint I (drawn ω)) =
      Fintype.piFinset fun _ : Fin s => Iᶜ := by
    ext ω
    rw [Finset.mem_filter_univ, Fintype.mem_piFinset, Finset.disjoint_right]
    simp only [Finset.mem_compl, mem_drawn, forall_exists_index, forall_apply_eq_imp_iff]
  have h2 : (((Finset.univ.filter fun ω : Fin s → ι => Disjoint I (drawn ω)).card : ℕ) : ℝ) =
      ((Fintype.card ι : ℝ) - I.card) ^ s := by
    rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Finset.card_compl,
      Nat.cast_pow, Nat.cast_sub (Finset.card_le_univ I)]
  rw [h2]
  set n : ℝ := (Fintype.card ι : ℝ)
  -- `n - |I| ≤ n exp (- 1 / r)`
  have h3 : n - I.card ≤ n * Real.exp (-(1 / r)) := by
    have h4 := Real.add_one_le_exp (-(1 / r))
    have h5 := mul_le_mul_of_nonneg_left h4 hn0.le
    have h6 : n * (-(1 / r) + 1) = n - n / r := by ring
    linarith
  have h4 : 0 ≤ n - I.card := sub_nonneg.2 (Nat.cast_le.2 (Finset.card_le_univ I))
  have h5 : Real.exp (-(1 / r)) ^ s * n ^ 6 ≤ 1 := by
    have h6 : n ^ 6 = Real.exp (6 * Real.log n) := by
      rw [show 6 * Real.log n = ((6 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
        Real.exp_log hn0]
    rw [h6, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
    have h7 : 6 * Real.log n ≤ s * (1 / r) := by
      rw [mul_one_div, le_div_iff₀ hr]
      linarith
    linarith
  calc (n - I.card) ^ s * n ^ 6 ≤ (n * Real.exp (-(1 / r))) ^ s * n ^ 6 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4 h3 s) (by positivity)
    _ = n ^ s * (Real.exp (-(1 / r)) ^ s * n ^ 6) := by ring
    _ ≤ n ^ s * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = n ^ s := mul_one _

open scoped Classical in
/-- **The sampling lemma** (J. Matoušek, *Lectures on Discrete Geometry*, Lemma 4.6.1): let `n ≥ 2`
lines be given, `r > 0`, and `s ≥ 6 r ln n`. For fewer than `n ^ s` of the `n ^ s` sequences of `s`
draws the vertical decomposition for the drawn lines has a trapezoid whose interior meets more than
`n / r` lines. So a random sequence has no such trapezoid with positive probability. -/
theorem card_draws_lt (l : ι → ℝ × ℝ) (hn : 2 ≤ Fintype.card ι) {r : ℝ} (hr : 0 < r) {s : ℕ}
    (hs : 6 * r * Real.log (Fintype.card ι) ≤ s) :
    (Finset.univ.filter fun ω : Fin s → ι => ∃ Δ ∈ lineDecomposition l (drawn ω),
      (Fintype.card ι : ℝ) / r < (lineConflicts l Δ).card).card < Fintype.card ι ^ s := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  set P := (possibleTrapezoids l).filter fun Δ =>
    (Fintype.card ι : ℝ) / r < (lineConflicts l Δ).card
  have h1 : (Finset.univ.filter fun ω : Fin s → ι => ∃ Δ ∈ lineDecomposition l (drawn ω),
      (Fintype.card ι : ℝ) / r < (lineConflicts l Δ).card) ⊆
      P.biUnion fun Δ => Finset.univ.filter fun ω : Fin s → ι =>
        Disjoint (lineConflicts l Δ) (drawn ω) := by
    intro ω hω
    obtain ⟨Δ, hΔ, h2⟩ := (Finset.mem_filter_univ ω).1 hω
    exact Finset.mem_biUnion.2 ⟨Δ, Finset.mem_filter.2 ⟨mem_possibleTrapezoids hΔ, h2⟩,
      (Finset.mem_filter_univ ω).2 (disjoint_lineConflicts hΔ)⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : (∑ Δ ∈ P, ((Finset.univ.filter fun ω : Fin s → ι =>
      Disjoint (lineConflicts l Δ) (drawn ω)).card : ℝ)) * (Fintype.card ι : ℝ) ^ 6 ≤
        P.card * (Fintype.card ι : ℝ) ^ s := by
    rw [Finset.sum_mul, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun Δ hΔ =>
      card_draws_disjoint_le hr (by omega) hs (Finset.mem_filter.1 hΔ).2
  have h4 : (P.card : ℝ) < (Fintype.card ι : ℝ) ^ 6 :=
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans_lt (card_possibleTrapezoids_lt l hn)
  have h5 : ((Finset.univ.filter fun ω : Fin s → ι => ∃ Δ ∈ lineDecomposition l (drawn ω),
      (Fintype.card ι : ℝ) / r < (lineConflicts l Δ).card).card : ℝ) ≤
      ∑ Δ ∈ P, ((Finset.univ.filter fun ω : Fin s → ι =>
        Disjoint (lineConflicts l Δ) (drawn ω)).card : ℝ) := by exact_mod_cast h2
  have h6 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ s := by positivity
  have h7 : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 6 := by positivity
  have h8 := (h3.trans_lt (mul_lt_mul_of_pos_right h4 h6)).trans_eq (mul_comm _ _)
  have h9 := h5.trans_lt (lt_of_mul_lt_mul_right h8 h7.le)
  exact_mod_cast h9

/-- **A good sample**: there is a sequence of draws such that all trapezoids of the vertical
decomposition for the drawn lines meet at most `n / r` lines in their interiors. -/
theorem exists_draws (l : ι → ℝ × ℝ) (hn : 2 ≤ Fintype.card ι) {r : ℝ} (hr : 0 < r) {s : ℕ}
    (hs : 6 * r * Real.log (Fintype.card ι) ≤ s) : ∃ ω : Fin s → ι,
      ∀ Δ ∈ lineDecomposition l (drawn ω),
        ((lineConflicts l Δ).card : ℝ) ≤ Fintype.card ι / r := by
  classical
  by_contra! h
  have h1 := card_draws_lt l hn hr hs
  rw [Finset.filter_true_of_mem fun ω _ => h ω, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at h1
  exact lt_irrefl _ h1

omit [Fintype ι] in
/-- **The weaker cutting lemma** (J. Matoušek, *Lectures on Discrete Geometry*, pp. 71–72): for
every family of `n ≥ 2` lines in a plane and every `r ≥ 1` there is a `1/r`-cutting with at most
`200 r² ln² n` generalized triangles, whose interiors are disjoint. The cutting comes from the
vertical decomposition for `⌈6 r ln n⌉` random lines. -/
theorem exists_isCutting_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) (h : ι → E →ᵃ[ℝ] ℝ) (V : Finset ι)
    (hh : ∀ i ∈ V, ∃ x, h i x ≠ 0) (hV : 2 ≤ V.card) {r : ℝ} (hr : 1 ≤ r) :
    ∃ 𝒞 : Finset (Set E), IsCutting (fun i => {x | h i x = 0}) V r 𝒞 ∧
      (𝒞.card : ℝ) ≤ 200 * r ^ 2 * Real.log V.card ^ 2 ∧
        (𝒞 : Set (Set E)).PairwiseDisjoint interior := by
  have hlog : 0.69 ≤ Real.log V.card := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log V.card :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hV)
    linarith
  obtain ⟨𝒞, h1, h2, h3⟩ := exists_isCutting_of_forall_linesInGeneralPosition (ι := V)
    (r := r) (N := ⌊200 * r ^ 2 * Real.log V.card ^ 2⌋₊) (fun l hl => by
      have hinj : Function.Injective l := fun i j h => hl.1 (congrArg Prod.fst h)
      obtain ⟨ω, hω⟩ := exists_draws l (by rwa [Fintype.card_coe]) (by linarith : 0 < r)
        (s := ⌈6 * r * Real.log V.card⌉₊) (by
          rw [Fintype.card_coe]
          exact Nat.le_ceil _)
      obtain ⟨𝒞, h1, h2, h3⟩ := exists_isCutting_of_trapezoids (H := lineSet l)
        (V := Finset.univ) (r := r) (finite_lineDecomposition l (drawn ω)) (fun Δ hΔ => by
          obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
          exact ⟨L, R, _, _, T.eq_trapezoid, T.nonempty⟩) (exists_mem_lineDecomposition _ _)
        (pairwiseDisjoint_lineDecomposition _ _) hω
      refine ⟨𝒞, h1, Nat.le_floor ?_, h3⟩
      -- the number of the triangles
      set x := r * Real.log V.card
      have hx : 0.69 ≤ x := by nlinarith
      have h4 := ncard_lineDecomposition_le (S := drawn ω) hinj.injOn
      have h5 : ((drawn ω).card : ℝ) ≤ 6 * x + 1 := by
        have h6 := card_drawn_le ω
        have h7 := Nat.ceil_lt_add_one (a := 6 * r * Real.log V.card) (by
          rw [mul_assoc]
          linarith)
        have h8 : 6 * r * Real.log V.card = 6 * x := by rw [mul_assoc]
        rw [← h8]
        exact (Nat.cast_le.2 h6).trans h7.le
      have h6 : (𝒞.card : ℝ) ≤
          2 * (3 * ((drawn ω).card.choose 2 : ℕ) + (drawn ω).card + 1) := by
        exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 h4)
      rw [Nat.cast_choose_two] at h6
      have h7 : (0 : ℝ) ≤ (drawn ω).card := Nat.cast_nonneg _
      have h8 : ((drawn ω).card : ℝ) ^ 2 ≤ (6 * x + 1) ^ 2 := pow_le_pow_left₀ h7 h5 2
      have h9 : 200 * r ^ 2 * Real.log V.card ^ 2 = 200 * x ^ 2 := by
        simp only [x]
        ring
      rw [h9]
      nlinarith) hE (fun i => h i) fun i => hh i i.2
  exact ⟨𝒞, h1.of_subtype, (Nat.le_floor_iff (by positivity)).1 h2, h3⟩

end TopComb.Cuttings
