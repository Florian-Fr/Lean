module

public import TopComb.FaceNumbers.GVectorMatrixRows

/-!
# Unimodal sequences and the f-vectors that belong to g-vectors

A finite sequence `a_0, …, a_n` is **unimodal** if it increases weakly up to some index and then
decreases weakly (`TopComb.FaceNumbers.IsUnimodalUpTo n a`). Let `g_0, …, g_⌊d/2⌋` be nonnegative
with `g_0 > 0`, and let `f_(k-1) = ∑ j, g_j * m_(j,k)`, `0 ≤ k ≤ d`, be the numbers
`TopComb.FaceNumbers.faceNumbersOfG d g k`.

* `TopComb.FaceNumbers.exists_peak_gfEntry`: **the rows of the matrix `M_d` are unimodal**, with a
  maximum in a column between `d / 2 + 1` and `3 * (d - 1) / 4 + 1`.
* `TopComb.FaceNumbers.faceNumbersOfG_lt_succ`, `faceNumbersOfG_le_succ`, `faceNumbersOfG_succ_lt`:
  **the theorem of Björner** in numerical form,
  `f_(-1) < f_0 < ⋯ < f_(⌊d/2⌋-1) ≤ f_⌊d/2⌋` and `f_⌊3(d-1)/4⌋ > ⋯ > f_(d-1)`.
* `TopComb.FaceNumbers.exists_peak_faceNumbersOfG`: for `d / 2 ≤ p ≤ 3 * (d - 1) / 4` there is an
  `r` such that for all large `x` the numbers `g_j = binom x j` for `j ≤ r`, `g_j = 0` for `j > r`,
  lead to a sequence `f` with a strict maximum at `f_p`.
* `TopComb.FaceNumbers.isUnimodalUpTo_faceNumbersOfG`: for `d ≤ 10` the sequence `f` is unimodal.

## References

* A. Björner, *The unimodality conjecture for convex polytopes*, Bull. Amer. Math. Soc. 4 (1981),
  187–188.
* A. Björner, *Partial unimodality for f-vectors of simplicial polytopes and spheres*, in:
  Jerusalem Combinatorics '93, Contemp. Math. 178 (1994), 45–54.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 271–272 and Exercise 8.30.
-/

@[expose] public section

open Finset

namespace TopComb.FaceNumbers

variable {d j k n : ℕ}

/-! ### Unimodal sequences -/

/-- The sequence `a 0, …, a n` is **unimodal**: it increases weakly up to some index `p` and
decreases weakly from there on. -/
def IsUnimodalUpTo {α : Type*} [Preorder α] (n : ℕ) (a : ℕ → α) : Prop :=
  ∃ p ≤ n, MonotoneOn a (Set.Iic p) ∧ AntitoneOn a (Set.Icc p n)

/-- A sequence with a proper valley is not unimodal. -/
theorem not_isUnimodalUpTo {α : Type*} [Preorder α] {a : ℕ → α} {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (hk : k ≤ n) (h1 : a j < a i) (h2 : a j < a k) : ¬IsUnimodalUpTo n a := by
  rintro ⟨p, hp, hm, ha⟩
  rcases le_total j p with h | h
  · exact (h1.trans_le (hm (Set.mem_Iic.2 (hij.trans h)) (Set.mem_Iic.2 h) hij)).false
  · exact (h2.trans_le (ha ⟨h, hjk.trans hk⟩ ⟨h.trans hjk, hk⟩ hjk)).false

theorem IsUnimodalUpTo.congr {α : Type*} [Preorder α] {a b : ℕ → α} (h : IsUnimodalUpTo n a)
    (hab : ∀ i ≤ n, a i = b i) : IsUnimodalUpTo n b := by
  obtain ⟨p, hp, hm, ha⟩ := h
  exact ⟨p, hp, hm.congr fun i hi => hab i (le_trans hi hp), ha.congr fun i hi => hab i hi.2⟩

theorem isUnimodalUpTo_natCast {a : ℕ → ℕ} :
    IsUnimodalUpTo n (fun i => (a i : ℤ)) ↔ IsUnimodalUpTo n a := by
  simp only [IsUnimodalUpTo, MonotoneOn, AntitoneOn, Nat.cast_le]

theorem monotoneOn_Iic_of_le_succ {α : Type*} [Preorder α] {a : ℕ → α} {p : ℕ}
    (h : ∀ k < p, a k ≤ a (k + 1)) : MonotoneOn a (Set.Iic p) := by
  intro i _ j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj' : j + 1 ≤ p := hj
    exact (ih (Set.mem_Iic.2 (by omega))).trans (h j hj')

theorem antitoneOn_Icc_of_succ_le {α : Type*} [Preorder α] {a : ℕ → α} {p : ℕ}
    (h : ∀ k, p ≤ k → k < n → a (k + 1) ≤ a k) : AntitoneOn a (Set.Icc p n) := by
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (h j (hi.1.trans hij) hj.2).trans (ih ⟨hi.1.trans hij, (Nat.le_succ j).trans hj.2⟩)

/-- A sequence that increases up to the index `m` and decreases from the index `M` on, and that
continues to decrease between these indices once it decreases, is unimodal with a maximum between
`m` and `M`. -/
theorem exists_peak {α : Type*} [LinearOrder α] {a : ℕ → α} {m M : ℕ} (hmM : m ≤ M)
    (hup : ∀ k < m, a k ≤ a (k + 1))
    (hmid : ∀ k, m ≤ k → k + 1 < M → a (k + 1) ≤ a k → a (k + 2) ≤ a (k + 1))
    (hdown : ∀ k, M ≤ k → k < n → a (k + 1) ≤ a k) :
    ∃ p, m ≤ p ∧ p ≤ M ∧ MonotoneOn a (Set.Iic p) ∧ AntitoneOn a (Set.Icc p n) := by
  classical
  have hex : ∃ p, m ≤ p ∧ (p = M ∨ a (p + 1) ≤ a p) := ⟨M, hmM, Or.inl rfl⟩
  obtain ⟨hp1, hp2⟩ := Nat.find_spec hex
  have hp3 : Nat.find hex ≤ M := Nat.find_min' hex ⟨hmM, Or.inl rfl⟩
  refine ⟨Nat.find hex, hp1, hp3, monotoneOn_Iic_of_le_succ fun k hk => ?_,
    antitoneOn_Icc_of_succ_le fun k hk hkn => ?_⟩
  · by_cases hkm : k < m
    · exact hup k hkm
    · have h := Nat.find_min hex hk
      push Not at h
      exact (h (by omega)).2.le
  · induction k, hk using Nat.le_induction with
    | base => exact hp2.elim (fun h => hdown _ h.ge hkn) id
    | succ k hk ih =>
      by_cases hkM : k + 1 < M
      · exact hmid k (hp1.trans hk) hkM (ih (by omega))
      · exact hdown _ (by omega) hkn

/-! ### The rows of the matrix -/

/-- **The rows of `M_d` are unimodal** (G. M. Ziegler, *Lectures on Polytopes*, p. 271): for `d ≥ 3`
the row `j` increases weakly up to a column `p` and then decreases weakly, where
`d / 2 + 1 ≤ p ≤ 3 * (d - 1) / 4 + 1`. -/
theorem exists_peak_gfEntry (hd : 3 ≤ d) (hj : 2 * j ≤ d) :
    ∃ p, d / 2 + 1 ≤ p ∧ p ≤ 3 * (d - 1) / 4 + 1 ∧
      MonotoneOn (gfEntry d j) (Set.Iic p) ∧ AntitoneOn (gfEntry d j) (Set.Icc p d) :=
  exists_peak (by omega) (fun _ hk => gfEntry_le_succ (by omega) hj (by omega))
    (fun _ hk hkM h => gfEntry_succ_le_of_le hj (by omega) (by omega) h)
    fun _ hk hkd => gfEntry_succ_le hj hk hkd

/-! ### The theorem of Björner -/

theorem faceNumbersOfG_succ_sub (d : ℕ) (g : ℕ → ℤ) (k : ℕ) :
    faceNumbersOfG d g (k + 1) - faceNumbersOfG d g k =
      g 0 * (gfEntry d 0 (k + 1) - gfEntry d 0 k) +
        ∑ j ∈ range (d / 2), g (j + 1) * (gfEntry d (j + 1) (k + 1) - gfEntry d (j + 1) k) := by
  rw [faceNumbersOfG, faceNumbersOfG, ← sum_sub_distrib, sum_range_succ', add_comm]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

/-- `f_(k-1) < f_k` for `2 * k < d`. -/
theorem faceNumbersOfG_lt_succ {g : ℕ → ℤ} (h0 : 0 < g 0) (hg : ∀ j, 0 ≤ g j) (hk : 2 * k < d) :
    faceNumbersOfG d g k < faceNumbersOfG d g (k + 1) := by
  have h1 := faceNumbersOfG_succ_sub d g k
  have h2 := mul_pos h0 (sub_pos.2 (gfEntry_zero_lt_succ hk))
  have h3 : 0 ≤ ∑ j ∈ range (d / 2),
      g (j + 1) * (gfEntry d (j + 1) (k + 1) - gfEntry d (j + 1) k) :=
    sum_nonneg fun j hj => mul_nonneg (hg _) (sub_nonneg.2 (gfEntry_le_succ (by omega)
      (by have := mem_range.1 hj; omega) hk.le))
  omega

/-- `f_(k-1) ≤ f_k` for `2 * k ≤ d`. -/
theorem faceNumbersOfG_le_succ {g : ℕ → ℤ} (hg : ∀ j, 0 ≤ g j) (hd : 1 ≤ d) (hk : 2 * k ≤ d) :
    faceNumbersOfG d g k ≤ faceNumbersOfG d g (k + 1) :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (gfEntry_le_succ hd
    (by have := mem_range.1 hj; omega) hk) (hg j)

/-- `f_(k-1) > f_k` for `3 * (d - 1) / 4 < k < d`, `d ≥ 3`. -/
theorem faceNumbersOfG_succ_lt {g : ℕ → ℤ} (h0 : 0 < g 0) (hg : ∀ j, 0 ≤ g j) (hd : 3 ≤ d)
    (hk : 3 * (d - 1) / 4 < k) (hkd : k < d) :
    faceNumbersOfG d g (k + 1) < faceNumbersOfG d g k := by
  have h1 := faceNumbersOfG_succ_sub d g k
  have h2 := mul_neg_of_pos_of_neg h0 (sub_neg.2 (gfEntry_zero_succ_lt (by omega) hkd))
  have h3 : ∑ j ∈ range (d / 2),
      g (j + 1) * (gfEntry d (j + 1) (k + 1) - gfEntry d (j + 1) k) ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hg _) (sub_nonpos.2
      (gfEntry_succ_le (by have := mem_range.1 hj; omega) hk hkd))
  omega

/-- **Unimodality up to dimension ten** (G. M. Ziegler, *Lectures on Polytopes*, p. 272). For
`d ≤ 10` and nonnegative `g_0, …, g_⌊d/2⌋`, `g_0 > 0`, the sequence `f_(-1), f_0, …, f_(d-1)` is
unimodal. For `d ≠ 9` this follows from the preceding inequalities. For `d = 9` the matrix gives in
addition that `f_4 ≥ f_5` implies `f_5 ≥ f_6`. -/
theorem isUnimodalUpTo_faceNumbersOfG {g : ℕ → ℤ} (h0 : 0 < g 0) (hg : ∀ j, 0 ≤ g j)
    (hd : 1 ≤ d) (hd' : d ≤ 10) : IsUnimodalUpTo d (faceNumbersOfG d g) := by
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · refine ⟨d / 2 + 1, by omega, monotoneOn_Iic_of_le_succ fun k hk =>
      faceNumbersOfG_le_succ hg hd (by omega), antitoneOn_Icc_of_succ_le fun k hk hkd => ?_⟩
    exact absurd hkd (by omega)
  · have hmid : ∀ k, d / 2 + 1 ≤ k → k + 1 < 3 * (d - 1) / 4 + 1 →
        faceNumbersOfG d g (k + 1) ≤ faceNumbersOfG d g k →
          faceNumbersOfG d g (k + 2) ≤ faceNumbersOfG d g (k + 1) := by
      intro k hk hkM h
      obtain rfl : d = 9 := by omega
      obtain rfl : k = 5 := by omega
      have e5 : faceNumbersOfG 9 g 5 =
          252 * g 0 + 126 * g 1 + 56 * g 2 + 21 * g 3 + 6 * g 4 := by
        simp [faceNumbersOfG, sum_range_succ, gfEntry, Nat.choose]; ring
      have e6 : faceNumbersOfG 9 g 6 =
          210 * g 0 + 126 * g 1 + 70 * g 2 + 35 * g 3 + 14 * g 4 := by
        simp [faceNumbersOfG, sum_range_succ, gfEntry, Nat.choose]; ring
      have e7 : faceNumbersOfG 9 g 7 =
          120 * g 0 + 84 * g 1 + 56 * g 2 + 34 * g 3 + 16 * g 4 := by
        simp [faceNumbersOfG, sum_range_succ, gfEntry, Nat.choose]; ring
      have g1 := hg 1
      have g2 := hg 2
      have g3 := hg 3
      have g4 := hg 4
      change faceNumbersOfG 9 g 6 ≤ faceNumbersOfG 9 g 5 at h
      change faceNumbersOfG 9 g 7 ≤ faceNumbersOfG 9 g 6
      omega
    obtain ⟨p, -, hp, h1, h2⟩ := exists_peak (n := d) (a := faceNumbersOfG d g)
      (m := d / 2 + 1) (M := 3 * (d - 1) / 4 + 1) (by omega)
      (fun k hk => faceNumbersOfG_le_succ hg hd (by omega)) hmid
      (fun k hk hkd => (faceNumbersOfG_succ_lt h0 hg hd3 hk hkd).le)
    exact ⟨p, by omega, h1, h2⟩

/-! ### Every admissible position of the maximum occurs -/

/-- The numbers `g_j = binom x j` for `j ≤ r`, and `g_j = 0` for `j > r`. -/
def truncChoose (x r j : ℕ) : ℕ := if j ≤ r then x.choose j else 0

/-- For large `x` the number `binom x (r + 1)` exceeds any given multiple of `binom x j`,
`j ≤ r`. -/
theorem exists_forall_mul_choose_lt (r B : ℕ) :
    ∃ X, ∀ x : ℕ, X ≤ x → ∀ j ≤ r, B * x.choose j < x.choose (r + 1) := by
  refine ⟨2 * r + (r + 1) * (B + 1), fun x hx j hj => ?_⟩
  have h0 : 0 < x.choose r := Nat.choose_pos (by omega)
  have h1 : x.choose j ≤ x.choose r := by
    have hmono : MonotoneOn (fun i => x.choose i) (Set.Iic r) :=
      monotoneOn_Iic_of_le_succ fun k hk => Nat.choose_le_succ_of_lt_half_left (by omega)
    exact hmono (Set.mem_Iic.2 hj) (Set.mem_Iic.2 le_rfl) hj
  have h2 := Nat.choose_succ_right_eq x r
  have h3 : (r + 1) * (B + 1) ≤ x - r := by omega
  have h4 : x.choose r * ((r + 1) * (B + 1)) ≤ x.choose (r + 1) * (r + 1) := by
    rw [h2]
    exact Nat.mul_le_mul_left _ h3
  have h5 : x.choose r * (B + 1) ≤ x.choose (r + 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
    calc x.choose r * (B + 1) * (r + 1) = x.choose r * ((r + 1) * (B + 1)) := by ring
      _ ≤ _ := h4
  calc B * x.choose j ≤ B * x.choose r := Nat.mul_le_mul_left _ h1
    _ < x.choose r * (B + 1) := by rw [mul_comm, mul_add, mul_one]; omega
    _ ≤ _ := h5

theorem faceNumbersOfG_truncChoose_succ_sub {x r : ℕ} (hr : 2 * r ≤ d) (k : ℕ) :
    faceNumbersOfG d (fun j => truncChoose x r j) (k + 1) -
        faceNumbersOfG d (fun j => truncChoose x r j) k =
      ∑ j ∈ range (r + 1), (x.choose j : ℤ) * (gfEntry d j (k + 1) - gfEntry d j k) := by
  rw [faceNumbersOfG, faceNumbersOfG, ← sum_sub_distrib,
    ← sum_subset (range_mono (by omega : r + 1 ≤ d / 2 + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [truncChoose, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hj))]
    ring
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [truncChoose, ite_eq_right (by omega)]
    simp

/-- **Every position between `d / 2` and `3 * (d - 1) / 4` occurs** (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 8.39). For `d / 2 ≤ p ≤ 3 * (d - 1) / 4` there is an `r ≤ d / 2` such that for
all sufficiently large `x` the numbers `g_j = binom x j`, `j ≤ r`, continued by `0`, lead to a
sequence `f_(-1), …, f_(d-1)` that increases strictly up to `f_p` and then decreases strictly. The
row `r` is the first row of the matrix that increases strictly from the column `p` to the column
`p + 1`. -/
theorem exists_peak_faceNumbersOfG {p : ℕ} (hd : 1 ≤ d) (hp : d / 2 ≤ p)
    (hp' : p ≤ 3 * (d - 1) / 4) :
    ∃ r ≤ d / 2, ∃ X, ∀ x : ℕ, X ≤ x →
      (∀ k ≤ p, faceNumbersOfG d (fun j => truncChoose x r j) k <
        faceNumbersOfG d (fun j => truncChoose x r j) (k + 1)) ∧
      ∀ k, p < k → k < d → faceNumbersOfG d (fun j => truncChoose x r j) (k + 1) <
        faceNumbersOfG d (fun j => truncChoose x r j) k := by
  classical
  have hpd : p < d := by omega
  have hex : ∃ r, r ≤ d / 2 ∧ gfEntry d r p < gfEntry d r (p + 1) :=
    ⟨d / 2, le_rfl, gfEntry_half_lt hp hp' hpd⟩
  obtain ⟨r, ⟨hr, hrow⟩, hmin⟩ : ∃ r, (r ≤ d / 2 ∧ gfEntry d r p < gfEntry d r (p + 1)) ∧
      ∀ i < r, gfEntry d i (p + 1) ≤ gfEntry d i p :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_lt.1 fun h =>
      Nat.find_min hex hi ⟨by have := (Nat.find_spec hex).1; omega, h⟩⟩
  -- the row `r` increases strictly between the columns `d / 2` and `p + 1`
  have hup : ∀ k, d / 2 ≤ k → k ≤ p → gfEntry d r k < gfEntry d r (k + 1) := fun k hk hkp =>
    gfEntry_lt_succ_of_le (by omega) (by omega) hkp hpd hrow
  -- the rows up to `r` decrease weakly from the column `p + 1` on
  have hdown : ∀ i ≤ r, ∀ k, p < k → k < d → gfEntry d i (k + 1) ≤ gfEntry d i k := by
    intro i hi k hk
    induction k, Nat.succ_le_of_lt hk using Nat.le_induction with
    | base =>
      intro hkd
      rcases hi.lt_or_eq with hi' | rfl
      · exact gfEntry_succ_le_of_le (by omega) (by omega) hkd (hmin i hi')
      · by_contra h
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact h (gfEntry_zero_succ_lt (by omega) hkd).le
        · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          exact absurd (gfEntry_pred_lt_of_lt (by omega) hkd (not_le.1 h))
            (not_lt.2 (hmin i (Nat.lt_succ_self i)))
    | succ k hk' ih =>
      intro hkd
      exact gfEntry_succ_le_of_le (by omega) (by omega) hkd (ih (by omega) (by omega))
  -- a bound for the steps in the rows before `r`
  let c : ℕ → ℕ → ℤ := fun k j => gfEntry d j (k + 1) - gfEntry d j k
  let B : ℕ := ∑ k ∈ range (p + 1), ∑ j ∈ range r, (c k j).natAbs
  have hB : ∀ k ≤ p, ∑ j ∈ range r, (c k j).natAbs ≤ B := fun k hk =>
    single_le_sum (f := fun k => ∑ j ∈ range r, (c k j).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_of_le hk))
  obtain ⟨X, hX⟩ : ∃ X, ∀ x : ℕ, X ≤ x → ∀ j < r, B * x.choose j < x.choose r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact ⟨0, fun _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
    · obtain ⟨X, hX⟩ := exists_forall_mul_choose_lt (r - 1) B
      rw [Nat.sub_add_cancel hr0] at hX
      exact ⟨X, fun x hx j hj => hX x hx j (by omega)⟩
  refine ⟨r, hr, max X r, fun x hx => ⟨fun k hk => ?_, fun k hk hkd => ?_⟩⟩
  · by_cases hk2 : k < d / 2
    · refine faceNumbersOfG_lt_succ ?_ (fun _ => Int.natCast_nonneg _) (by omega)
      simp [truncChoose]
    · have h1 := faceNumbersOfG_truncChoose_succ_sub (x := x) (by omega : 2 * r ≤ d) k
      rw [sum_range_succ] at h1
      have h2 : (x.choose r : ℤ) ≤ x.choose r * (gfEntry d r (k + 1) - gfEntry d r k) :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) (by have := hup k (by omega) hk; omega)
      have hxr : 0 < x.choose r := Nat.choose_pos ((le_max_right _ _).trans hx)
      have h3 : ∑ j ∈ range r, (c k j).natAbs * x.choose j < x.choose r := by
        rcases Nat.eq_zero_or_pos B with hB0 | hB0
        · have h4 := hB k hk
          rw [hB0, Nat.le_zero, sum_eq_zero_iff] at h4
          rw [sum_eq_zero fun j hj => by rw [h4 j hj, zero_mul]]
          exact hxr
        · refine lt_of_mul_lt_mul_left (a := B) ?_ hB0.le
          calc B * ∑ j ∈ range r, (c k j).natAbs * x.choose j
              = ∑ j ∈ range r, (c k j).natAbs * (B * x.choose j) := by
                rw [mul_sum]
                exact sum_congr rfl fun j _ => by ring
            _ ≤ ∑ j ∈ range r, (c k j).natAbs * (x.choose r - 1) :=
                sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt
                  (hX x ((le_max_left _ _).trans hx) j (mem_range.1 hj)))
            _ ≤ B * (x.choose r - 1) := by
                rw [← sum_mul]
                exact Nat.mul_le_mul_right _ (hB k hk)
            _ < B * x.choose r := Nat.mul_lt_mul_of_pos_left (by omega) hB0
      have h4 : -((∑ j ∈ range r, (c k j).natAbs * x.choose j : ℕ) : ℤ) ≤
          ∑ j ∈ range r, (x.choose j : ℤ) * (gfEntry d j (k + 1) - gfEntry d j k) := by
        push_cast
        rw [← sum_neg_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [mul_comm (x.choose j : ℤ), ← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Int.natCast_nonneg _)
      omega
  · have h1 := faceNumbersOfG_truncChoose_succ_sub (x := x) (by omega : 2 * r ≤ d) k
    rw [sum_range_succ'] at h1
    have h2 := gfEntry_zero_succ_lt (by omega : d < 2 * k) hkd
    have h3 : ∑ j ∈ range r, (x.choose (j + 1) : ℤ) *
        (gfEntry d (j + 1) (k + 1) - gfEntry d (j + 1) k) ≤ 0 :=
      sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
        (sub_nonpos.2 (hdown _ (mem_range.1 hj) k hk hkd))
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    omega

end TopComb.FaceNumbers
