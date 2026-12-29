module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Gelfand–Tsetlin patterns of staircase shape

A semistandard tableau `T` of shape `(r - 1, …, 1, 0)` with entries in `{1, …, r}` is encoded by the
numbers `g k i` of entries at most `k` in row `i` (rows are numbered from `0`). The conditions on
`T` become the interlacing inequalities `g (k + 1) (i + 1) ≤ g k i ≤ g (k + 1) i`.

* `SymRestr.Schur.IsPattern`: these patterns;
* `SymRestr.Schur.tailSum`: the number `W(k, j)` of entries at most `k` in the columns after the
  first `j`;
* `SymRestr.Schur.gap`: for `v : ℕ → ℕ` and the part `T'` of `T` in the columns after the first `j`,
  the difference of the entries `k` and `k + 1` of `v + wt T'`;
* `SymRestr.Schur.reflect`: the Bender–Knuth involution on the entries `k + 1` and `k + 2` in the
  first `j` columns. It is an involution (`reflect_reflect`), does not change the other columns
  (`tailSum_reflect_of_le`), and exchanges two neighbouring entries of `v + wt T` if the difference
  `gap` is zero after the first `j` columns (`reflect_swap`).
-/

@[expose] public section

open Finset

namespace SymRestr.Schur

/-- Gelfand–Tsetlin patterns with top row `(r - 1, …, 1, 0)`. The number `g k i` is the number of
entries at most `k` in row `i` of a semistandard tableau, and `g k = 0` for `k > r`. -/
structure IsPattern (r : ℕ) (g : ℕ → ℕ → ℕ) : Prop where
  top : ∀ i, g r i = r - 1 - i
  zero : ∀ k i, k ≤ i → g k i = 0
  out : ∀ k i, r < k → g k i = 0
  le_succ : ∀ k i, k < r → g k i ≤ g (k + 1) i
  succ_le : ∀ k i, k < r → g (k + 1) (i + 1) ≤ g k i

variable {r : ℕ} {g : ℕ → ℕ → ℕ}

theorem IsPattern.le_top (h : IsPattern r g) {k : ℕ} (hk : k ≤ r) (i : ℕ) : g k i ≤ r - 1 - i := by
  refine Nat.decreasingInduction (motive := fun k _ => g k i ≤ r - 1 - i)
    (fun k hk ih => (h.le_succ k i hk).trans ih) (h.top i).le hk

theorem IsPattern.mono (h : IsPattern r g) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ r) (i : ℕ) :
    g k i ≤ g l i := by
  induction l, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (ih (by omega)).trans (h.le_succ l i hl)

theorem IsPattern.le (h : IsPattern r g) (k i : ℕ) : g k i ≤ r - 1 := by
  rcases le_or_gt k r with hk | hk
  · exact (h.le_top hk i).trans (Nat.sub_le _ _)
  · simp [h.out k i hk]

theorem finite_isPattern (r : ℕ) : {g | IsPattern r g}.Finite := by
  let F : {g | IsPattern r g} → Fin (r + 1) → Fin (r + 1) → Fin (r + 1) :=
    fun g k i => ⟨g.1 k i, by have := g.2.le k i; omega⟩
  refine Set.finite_coe_iff.1 (Finite.of_injective F fun g g' h => Subtype.ext ?_)
  ext k i
  rcases le_or_gt k r with hk | hk
  · rcases le_or_gt i r with hi | hi
    · exact congrArg Fin.val (congrFun (congrFun h ⟨k, by omega⟩) ⟨i, by omega⟩)
    · rw [g.2.zero k i (by omega), g'.2.zero k i (by omega)]
  · rw [IsPattern.out g.2 k i hk, IsPattern.out g'.2 k i hk]

/-- The finite set of patterns with top row `(r - 1, …, 1, 0)`. -/
noncomputable def patterns (r : ℕ) : Finset (ℕ → ℕ → ℕ) := (finite_isPattern r).toFinset

@[simp] theorem mem_patterns : g ∈ patterns r ↔ IsPattern r g := by simp [patterns]

/-! ### Sums over columns -/

/-- The number of entries at most `k` in the columns after the first `j`. -/
def tailSum (r : ℕ) (g : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := ∑ i ∈ range r, (g k i - j)

/-- The number of entries at most `k` in column `j` (columns are numbered from `0`). -/
def colCount (r : ℕ) (g : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := #{i ∈ range r | j < g k i}

theorem tailSum_eq (r : ℕ) (g : ℕ → ℕ → ℕ) (k j : ℕ) :
    tailSum r g k j = tailSum r g k (j + 1) + colCount r g k j := by
  rw [tailSum, tailSum, colCount, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem tailSum_eq_zero (h : IsPattern r g) (k : ℕ) {j : ℕ} (hj : r ≤ j) : tailSum r g k j = 0 :=
  sum_eq_zero fun i _ => by have := h.le k i; omega

theorem colCount_le_succ (h : IsPattern r g) {k : ℕ} (hk : k < r) (j : ℕ) :
    colCount r g k j ≤ colCount r g (k + 1) j :=
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le (h.le_succ k i hk)⟩

theorem colCount_succ_le (h : IsPattern r g) {k : ℕ} (hk : k < r) (j : ℕ) :
    colCount r g (k + 1) j ≤ colCount r g k j + 1 := by
  refine (card_le_card (t := insert 0 (image (· + 1) {i ∈ range r | j < g k i})) ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  intro i hi
  simp only [mem_filter, mem_range, mem_insert, mem_image] at hi ⊢
  rcases i with _ | i
  · exact Or.inl rfl
  · exact Or.inr ⟨i, ⟨by omega, hi.2.trans_le (h.succ_le k i hk)⟩, rfl⟩

/-- The difference of the entries `k` and `k + 1` of `v + wt T'`, where `T'` is the part of the
tableau in the columns after the first `j`. -/
def gap (r : ℕ) (v : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (k j : ℕ) : ℤ :=
  v k - v (k + 1) + 2 * tailSum r g (k + 1) j - tailSum r g k j - tailSum r g (k + 2) j

theorem gap_eq (r : ℕ) (v : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (k j : ℕ) :
    gap r v g k j = gap r v g k (j + 1) +
      (2 * colCount r g (k + 1) j - colCount r g k j - colCount r g (k + 2) j) := by
  simp only [gap, tailSum_eq r g _ j]
  push_cast
  ring

theorem gap_of_le (h : IsPattern r g) (v : ℕ → ℕ) (k : ℕ) {j : ℕ} (hj : r ≤ j) :
    gap r v g k j = v k - v (k + 1) := by
  simp [gap, tailSum_eq_zero h _ hj]

/-- If the difference `gap` becomes nonpositive in column `j`, then it is zero there, and the
column `j` has no entry `k + 1`. -/
theorem gap_eq_zero (h : IsPattern r g) {v : ℕ → ℕ} {k j : ℕ} (hk : k + 1 < r)
    (h1 : 0 < gap r v g k (j + 1)) (h0 : gap r v g k j ≤ 0) :
    gap r v g k j = 0 ∧ ∀ i, j < g (k + 1) i → j < g k i := by
  have e := gap_eq r v g k j
  have a := colCount_le_succ h (k := k) (by omega) j
  have b : colCount r g (k + 2) j ≤ _ := colCount_succ_le h (k := k + 1) hk j
  refine ⟨by omega, fun i hi => ?_⟩
  have hs : {i ∈ range r | j < g k i} ⊆ {i ∈ range r | j < g (k + 1) i} := fun i hi => by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le (h.le_succ k i (by omega))⟩
  have he := eq_of_subset_of_card_le hs (by change colCount r g (k + 1) j ≤ colCount r g k j; omega)
  have hir : i < r := by
    by_contra hir
    rw [h.zero (k + 1) i (by omega)] at hi
    omega
  have hm : i ∈ {i ∈ range r | j < g (k + 1) i} := mem_filter.2 ⟨mem_range.2 hir, hi⟩
  rw [← he] at hm
  exact (mem_filter.1 hm).2

/-! ### The reflection -/

/-- The upper bound for `g (k + 1) i` that is given by the rows `k` and `k + 2`. -/
def upper (g : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => g (k + 2) 0
  | i + 1 => min (g (k + 2) (i + 1)) (g k i)

/-- The lower bound for `g (k + 1) i` that is given by the rows `k` and `k + 2`. -/
def lower (g : ℕ → ℕ → ℕ) (k i : ℕ) : ℕ := max (g (k + 2) (i + 1)) (g k i)

/-- The Bender–Knuth involution for the entries `k + 1` and `k + 2`, applied to the first `j`
columns. -/
def reflect (k j : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Function.update g (k + 1) fun i =>
    min (upper g k i) j + min (lower g k i) j - min (g (k + 1) i) j + (g (k + 1) i - j)

theorem reflect_apply_of_ne {k j l : ℕ} (hl : l ≠ k + 1) : reflect k j g l = g l :=
  Function.update_of_ne hl _ _

theorem reflect_apply_self (k j i : ℕ) : reflect k j g (k + 1) i =
    min (upper g k i) j + min (lower g k i) j - min (g (k + 1) i) j + (g (k + 1) i - j) := by
  simp [reflect]

theorem upper_reflect (k j : ℕ) : upper (reflect k j g) k = upper g k := by
  ext i
  cases i <;> simp [upper, reflect_apply_of_ne]

theorem lower_reflect (k j : ℕ) : lower (reflect k j g) k = lower g k := by
  ext i
  simp [lower, reflect_apply_of_ne]

theorem IsPattern.le_upper (h : IsPattern r g) {k : ℕ} (hk : k + 1 < r) (i : ℕ) :
    g (k + 1) i ≤ upper g k i := by
  cases i with
  | zero => exact h.le_succ (k + 1) 0 hk
  | succ i => exact le_min (h.le_succ (k + 1) _ hk) (h.succ_le k i (by omega))

theorem IsPattern.lower_le (h : IsPattern r g) {k : ℕ} (hk : k + 1 < r) (i : ℕ) :
    lower g k i ≤ g (k + 1) i :=
  max_le (h.succ_le (k + 1) i hk) (h.le_succ k i (by omega))

theorem lt_lower {k j : ℕ} (hj : ∀ i, j < g (k + 1) i → j < g k i) (i : ℕ)
    (hi : j < g (k + 1) i) : j < lower g k i :=
  lt_max_of_lt_right (hj i hi)

theorem reflect_bounds (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r)
    (hj : ∀ i, j < g (k + 1) i → j < g k i) (i : ℕ) :
    lower g k i ≤ reflect k j g (k + 1) i ∧ reflect k j g (k + 1) i ≤ upper g k i ∧
      (reflect k j g (k + 1) i - j = g (k + 1) i - j) := by
  have h1 := h.le_upper hk i
  have h2 := h.lower_le hk i
  have h3 := lt_lower hj i
  rw [reflect_apply_self]
  omega

theorem isPattern_reflect (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r)
    (hj : ∀ i, j < g (k + 1) i → j < g k i) : IsPattern r (reflect k j g) := by
  have hb := reflect_bounds h hk hj
  refine ⟨fun i => ?_, fun l i hl => ?_, fun l i hl => ?_, fun l i hl => ?_, fun l i hl => ?_⟩
  · rw [reflect_apply_of_ne (by omega), h.top]
  · by_cases e : l = k + 1
    · subst e
      have h2 := (hb i).2.1
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [upper, h.zero k i (by omega)] at h2
      omega
    · rw [reflect_apply_of_ne e, h.zero l i hl]
  · rw [reflect_apply_of_ne (by omega), h.out l i hl]
  · by_cases e : l = k + 1
    · subst e
      rw [reflect_apply_of_ne (l := k + 1 + 1) (by omega)]
      refine (hb i).2.1.trans ?_
      cases i
      · exact le_rfl
      · exact min_le_left _ _
    · by_cases e' : l = k
      · subst e'
        rw [reflect_apply_of_ne e]
        exact (le_max_right _ _).trans (hb i).1
      · rw [reflect_apply_of_ne e, reflect_apply_of_ne (by omega)]
        exact h.le_succ l i hl
  · by_cases e : l = k + 1
    · subst e
      rw [reflect_apply_of_ne (l := k + 1 + 1) (by omega)]
      exact (le_max_left _ _).trans (hb i).1
    · by_cases e' : l = k
      · subst e'
        rw [reflect_apply_of_ne e]
        exact (hb (i + 1)).2.1.trans (min_le_right _ _)
      · rw [reflect_apply_of_ne e, reflect_apply_of_ne (by omega)]
        exact h.succ_le l i hl

/-- The Bender–Knuth involution is an involution. -/
theorem reflect_reflect (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r)
    (hj : ∀ i, j < g (k + 1) i → j < g k i) : reflect k j (reflect k j g) = g := by
  ext l i
  by_cases e : l = k + 1
  · subst e
    have h1 := h.le_upper hk i
    have h2 := h.lower_le hk i
    have h3 := lt_lower hj i
    rw [reflect_apply_self, upper_reflect, lower_reflect, reflect_apply_self]
    omega
  · rw [reflect_apply_of_ne e, reflect_apply_of_ne e]

theorem tailSum_reflect_of_ne {k j l : ℕ} (hl : l ≠ k + 1) (j' : ℕ) :
    tailSum r (reflect k j g) l j' = tailSum r g l j' := by
  rw [tailSum, reflect_apply_of_ne hl, tailSum]

/-- The Bender–Knuth involution in the first `j` columns does not change the other columns. -/
theorem tailSum_reflect_of_le (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r)
    (hj : ∀ i, j < g (k + 1) i → j < g k i) (l : ℕ) {j' : ℕ} (hj' : j ≤ j') :
    tailSum r (reflect k j g) l j' = tailSum r g l j' := by
  by_cases e : l = k + 1
  · subst e
    refine sum_congr rfl fun i _ => ?_
    have := (reflect_bounds h hk hj i).2.2
    omega
  · exact tailSum_reflect_of_ne e j'

theorem gap_reflect (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r)
    (hj : ∀ i, j < g (k + 1) i → j < g k i) (v : ℕ → ℕ) (l : ℕ) {j' : ℕ} (hj' : j ≤ j') :
    gap r v (reflect k j g) l j' = gap r v g l j' := by
  simp only [gap, tailSum_reflect_of_le h hk hj _ hj']

theorem sum_upper_add_lower (g : ℕ → ℕ → ℕ) (k j n : ℕ) :
    ∑ i ∈ range n, (min (upper g k i) j + min (lower g k i) j) + min (upper g k n) j =
      ∑ i ∈ range n, (min (g (k + 2) i) j + min (g k i) j) + min (g (k + 2) n) j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have : min (upper g k (n + 1)) j + min (lower g k n) j =
        min (g (k + 2) (n + 1)) j + min (g k n) j := by
      simp only [upper, lower]
      omega
    omega

theorem tailSum_zero_eq (r : ℕ) (g : ℕ → ℕ → ℕ) (k j : ℕ) :
    tailSum r g k 0 = ∑ i ∈ range r, min (g k i) j + tailSum r g k j := by
  rw [tailSum, tailSum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by omega

theorem tailSum_reflect_add (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r) :
    tailSum r (reflect k j g) (k + 1) 0 + tailSum r g (k + 1) 0 + tailSum r g k j +
      tailSum r g (k + 2) j =
      tailSum r g k 0 + tailSum r g (k + 2) 0 + 2 * tailSum r g (k + 1) j := by
  have h1 := sum_upper_add_lower g k j r
  have hz : g (k + 2) r = 0 := h.zero _ _ (by omega)
  have hu : upper g k r = 0 := by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp [upper, hz]
  rw [hz, hu, sum_add_distrib (f := fun i => min (g (k + 2) i) j)] at h1
  have h2 : tailSum r (reflect k j g) (k + 1) 0 + tailSum r g (k + 1) 0 =
      ∑ i ∈ range r, (min (upper g k i) j + min (lower g k i) j) + 2 * tailSum r g (k + 1) j := by
    rw [tailSum, tailSum, tailSum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h1 := h.le_upper hk i
    have h2 := h.lower_le hk i
    rw [reflect_apply_self]
    omega
  have h3 := tailSum_zero_eq r g k j
  have h4 := tailSum_zero_eq r g (k + 2) j
  omega

/-! ### Weights -/

/-- The number of entries `k + 1` in the tableau. -/
def weight (r : ℕ) (g : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := tailSum r g (k + 1) 0 - tailSum r g k 0

theorem tailSum_le_succ (h : IsPattern r g) {k : ℕ} (hk : k < r) :
    tailSum r g k 0 ≤ tailSum r g (k + 1) 0 :=
  sum_le_sum fun i _ => h.le_succ k i hk

theorem weight_cast (h : IsPattern r g) {k : ℕ} (hk : k < r) :
    (weight r g k : ℤ) = tailSum r g (k + 1) 0 - tailSum r g k 0 :=
  Nat.cast_sub (tailSum_le_succ h hk)

theorem weight_reflect_of_ne {k j l : ℕ} (h1 : l ≠ k) (h2 : l ≠ k + 1) :
    weight r (reflect k j g) l = weight r g l := by
  rw [weight, weight, tailSum_reflect_of_ne (by omega), tailSum_reflect_of_ne (by omega)]

/-- If `gap` is zero after the first `j` columns, then the Bender–Knuth involution in the first `j`
columns exchanges the entries `k` and `k + 1` of `v + wt T`. -/
theorem reflect_swap (h : IsPattern r g) {k j : ℕ} (hk : k + 1 < r)
    (hj : ∀ i, j < g (k + 1) i → j < g k i) {v : ℕ → ℕ} (h0 : gap r v g k j = 0) :
    v k + weight r (reflect k j g) k = v (k + 1) + weight r g (k + 1) ∧
      v (k + 1) + weight r (reflect k j g) (k + 1) = v k + weight r g k := by
  have h' := isPattern_reflect h hk hj
  have a1 := weight_cast h' (k := k) (by omega)
  have a2 := weight_cast h' (k := k + 1) hk
  have a3 := weight_cast h (k := k) (by omega)
  have a4 := weight_cast h (k := k + 1) hk
  have a5 := tailSum_reflect_add h (j := j) hk
  rw [tailSum_reflect_of_ne (l := k) (by omega)] at a1
  rw [tailSum_reflect_of_ne (l := k + 1 + 1) (by omega)] at a2
  rw [gap] at h0
  rw [show k + 1 + 1 = k + 2 from rfl] at a2 a4
  omega

end SymRestr.Schur
