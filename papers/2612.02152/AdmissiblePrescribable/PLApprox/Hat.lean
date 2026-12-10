module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# The Freudenthal hat function (PLApproxInput, step 1)

The Freudenthal–Kuhn triangulation of `ℝⁿ` has vertex set `ℤⁿ`. Its hat function at the origin is
`hat w = max 0 (1 - (max w̃ - min w̃))`, where `w̃ = (0, w₁, …, wₙ)`. This file proves the identity
that makes `hat` a partition of unity which is affine on each simplex.

Let `t ∈ [0,1]ⁿ` be ordered by a permutation `π`, i.e. `1 ≥ t_{π 0} ≥ ⋯ ≥ t_{π(n-1)} ≥ 0`
(`Ordered π t`). The vertices of the Kuhn simplex of `t` are the prefix indicators
`pre π j = 1_{π {0, …, j-1}}` for `j = 0, …, n`. Then:
* `hat_sub_pre`: `hat (t - pre π j) = μ j := tt j - tt (j+1)`, where `tt 0 = 1`,
  `tt k = t_{π(k-1)}` and `tt (n+1) = 0`;
* `hat_sub_eq_zero`: `hat (t - c) = 0` for every other integer vector `c`;
* `sum_μ`, `sum_μ_pre`: `∑ⱼ μ j = 1` and `∑ⱼ μ j • pre π j = t`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace Kuhn

variable {n : ℕ}

/-- `w` with an extra zero coordinate. -/
def ext0 (w : Fin n → ℝ) : Option (Fin n) → ℝ := fun o => o.elim 0 w

/-- The spread `max w̃ - min w̃` of `w̃ = (0, w)`. -/
def spread (w : Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun p : Option (Fin n) × Option (Fin n) => ext0 w p.1 - ext0 w p.2

/-- The Freudenthal hat function at the origin. -/
def hat (w : Fin n → ℝ) : ℝ := max 0 (1 - spread w)

@[simp] theorem ext0_none (w : Fin n → ℝ) : ext0 w none = 0 := rfl

@[simp] theorem ext0_some (w : Fin n → ℝ) (i : Fin n) : ext0 w (some i) = w i := rfl

theorem le_spread (w : Fin n → ℝ) (o o' : Option (Fin n)) : ext0 w o - ext0 w o' ≤ spread w :=
  le_sup' (fun p : Option (Fin n) × Option (Fin n) => ext0 w p.1 - ext0 w p.2) (mem_univ (o, o'))

theorem spread_le {w : Fin n → ℝ} {c : ℝ} (h : ∀ o o', ext0 w o - ext0 w o' ≤ c) :
    spread w ≤ c :=
  sup'_le _ _ fun p _ => h p.1 p.2

theorem continuous_ext0 (o : Option (Fin n)) : Continuous fun w : Fin n → ℝ => ext0 w o := by
  cases o with
  | none => exact continuous_const
  | some i => exact continuous_apply i

theorem continuous_spread : Continuous (spread (n := n)) :=
  Continuous.finset_sup'_apply univ_nonempty fun p _ =>
    (continuous_ext0 p.1).sub (continuous_ext0 p.2)

theorem continuous_hat : Continuous (hat (n := n)) :=
  continuous_const.max (continuous_const.sub continuous_spread)

theorem hat_nonneg (w : Fin n → ℝ) : 0 ≤ hat w := le_max_left _ _

theorem hat_le_one (w : Fin n → ℝ) : hat w ≤ 1 := by
  have h := le_spread w none none
  simp only [ext0_none, sub_self] at h
  exact max_le zero_le_one (by linarith)

/-- If `hat w > 0`, all coordinates of `w` lie in `(-1, 1)`. -/
theorem abs_lt_one_of_hat_pos {w : Fin n → ℝ} (h : 0 < hat w) (i : Fin n) : |w i| < 1 := by
  have hs : spread w < 1 := by
    by_contra hs
    have : hat w = 0 := max_eq_left (by linarith)
    linarith
  have h1 := le_spread w (some i) none
  have h2 := le_spread w none (some i)
  simp only [ext0_none, ext0_some, sub_zero, zero_sub] at h1 h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### Ordered vectors and the Kuhn simplex -/

/-- `t` is ordered by `π`: all values in `[0, 1]`, decreasing along `π`. -/
def Ordered (π : Equiv.Perm (Fin n)) (t : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ Antitone (t ∘ π)

theorem exists_ordered {t : Fin n → ℝ} (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : ∃ π, Ordered π t :=
  ⟨Tuple.sortDesc t, h, Tuple.antitone_sortDesc t⟩

/-- `tt 0 = 1`, `tt k = t (π (k - 1))` for `1 ≤ k ≤ n`, and `tt k = 0` for `k > n`. -/
def tt (π : Equiv.Perm (Fin n)) (t : Fin n → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if h : k < n then t (π ⟨k, h⟩) else 0

/-- The barycentric weight of the `j`-th vertex. -/
def μ (π : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (j : ℕ) : ℝ := tt π t j - tt π t (j + 1)

/-- The `j`-th vertex of the Kuhn simplex: the indicator of `π {0, …, j-1}`. -/
def pre (π : Equiv.Perm (Fin n)) (j : ℕ) : Fin n → ℤ :=
  fun i => if ((π.symm i : Fin n) : ℕ) < j then 1 else 0

variable {π : Equiv.Perm (Fin n)} {t : Fin n → ℝ}

@[simp] theorem tt_zero : tt π t 0 = 1 := rfl

theorem tt_of_lt {k : ℕ} (hk : n < k) : tt π t k = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact dite_eq_right (by omega)

theorem tt_succ (l : Fin n) : tt π t ((l : ℕ) + 1) = t (π l) :=
  dite_eq_left l.2

theorem tt_succ_symm (i : Fin n) : tt π t (((π.symm i : Fin n) : ℕ) + 1) = t i := by
  rw [tt_succ, Equiv.apply_symm_apply]

theorem tt_nonneg (h : Ordered π t) (k : ℕ) : 0 ≤ tt π t k := by
  rcases k with _ | k
  · exact zero_le_one
  · simp only [tt]
    split_ifs
    · exact (h.1 _).1
    · exact le_rfl

theorem tt_le_one (h : Ordered π t) (k : ℕ) : tt π t k ≤ 1 := by
  rcases k with _ | k
  · exact le_rfl
  · simp only [tt]
    split_ifs
    · exact (h.1 _).2
    · exact zero_le_one

theorem tt_succ_le (h : Ordered π t) (k : ℕ) : tt π t (k + 1) ≤ tt π t k := by
  rcases Nat.lt_or_ge n (k + 1) with hk | hk
  · rw [tt_of_lt hk]
    exact tt_nonneg h k
  rcases k with _ | k
  · exact tt_le_one h 1
  · have e1 := tt_succ (π := π) (t := t) ⟨k + 1, by omega⟩
    have e2 := tt_succ (π := π) (t := t) ⟨k, by omega⟩
    simp only at e1 e2
    rw [e1, e2]
    exact h.2 (Fin.mk_le_mk.2 (Nat.le_succ k))

theorem tt_antitone (h : Ordered π t) : Antitone (tt π t) :=
  antitone_nat_of_succ_le (tt_succ_le h)

theorem μ_nonneg (h : Ordered π t) (j : ℕ) : 0 ≤ μ π t j :=
  sub_nonneg.2 (tt_succ_le h j)

/-! ### The hat function at the vertices -/

/-- **The hat function at the `j`-th vertex** is the weight `μ j`. -/
theorem hat_sub_pre (h : Ordered π t) {j : ℕ} (hj : j ≤ n) :
    hat (t - fun i => (pre π j i : ℝ)) = μ π t j := by
  set w : Fin n → ℝ := t - fun i => (pre π j i : ℝ)
  have hw : ∀ i, w i = t i - if ((π.symm i : Fin n) : ℕ) < j then 1 else 0 := by
    intro i
    simp only [w, Pi.sub_apply, pre]
    split_ifs <;> simp
  have hup : ∀ o, ext0 w o ≤ tt π t (j + 1) := by
    rintro (_ | i)
    · exact tt_nonneg h _
    · rw [ext0_some, hw]
      split_ifs with hl
      · linarith [(h.1 i).2, tt_nonneg h (j + 1)]
      · rw [sub_zero, ← tt_succ_symm (π := π) (t := t) i]
        exact tt_antitone h (by omega)
  have hlo : ∀ o, tt π t j - 1 ≤ ext0 w o := by
    rintro (_ | i)
    · simp only [ext0_none]
      linarith [tt_le_one h j]
    · rw [ext0_some, hw]
      split_ifs with hl
      · rw [← tt_succ_symm (π := π) (t := t) i]
        linarith [tt_antitone h (show ((π.symm i : Fin n) : ℕ) + 1 ≤ j by omega)]
      · linarith [(h.1 i).1, tt_le_one h j]
  -- the maximum and the minimum are attained
  obtain ⟨oM, hoM⟩ : ∃ o, ext0 w o = tt π t (j + 1) := by
    rcases Nat.lt_or_ge j n with hjn | hjn
    · refine ⟨some (π ⟨j, hjn⟩), ?_⟩
      rw [ext0_some, hw, Equiv.symm_apply_apply, ite_eq_right (lt_irrefl _), sub_zero]
      exact (tt_succ (π := π) (t := t) ⟨j, hjn⟩).symm
    · exact ⟨none, (tt_of_lt (by omega)).symm⟩
  obtain ⟨om, hom⟩ : ∃ o, ext0 w o = tt π t j - 1 := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · exact ⟨none, by simp [hj0]⟩
    · refine ⟨some (π ⟨j - 1, by omega⟩), ?_⟩
      rw [ext0_some, hw, Equiv.symm_apply_apply, ite_eq_left (by simp; omega)]
      have := tt_succ (π := π) (t := t) ⟨j - 1, by omega⟩
      simp only at this
      rw [Nat.sub_add_cancel hj0] at this
      rw [this]
  have hs : spread w = tt π t (j + 1) - (tt π t j - 1) := by
    refine le_antisymm (spread_le fun o o' => by linarith [hup o, hlo o']) ?_
    have := le_spread w oM om
    rw [hoM, hom] at this
    exact this
  unfold hat
  rw [hs, μ, max_eq_right (by linarith [tt_succ_le h j])]
  ring

/-- A finset of `Fin n` that is closed downwards is an initial segment. -/
theorem mem_iff_lt_card_of_downClosed {A : Finset (Fin n)}
    (hA : ∀ l ∈ A, ∀ l' ≤ l, l' ∈ A) (l : Fin n) : l ∈ A ↔ (l : ℕ) < #A := by
  constructor
  · intro hl
    have : Iic l ⊆ A := fun l' hl' => hA l hl l' (mem_Iic.1 hl')
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hl
    by_contra hlA
    have : A ⊆ Iio l := fun a ha => mem_Iio.2 (lt_of_not_ge fun hla => hlA (hA a ha l hla))
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- **The hat function vanishes at every other lattice point.** -/
theorem hat_sub_eq_zero (h : Ordered π t) (c : Fin n → ℤ) (hc : ∀ j ≤ n, c ≠ pre π j) :
    hat (t - fun i => (c i : ℝ)) = 0 := by
  set w : Fin n → ℝ := t - fun i => (c i : ℝ)
  suffices hs : 1 ≤ spread w by
    unfold hat
    exact max_eq_left (by linarith)
  -- an entry `≥ 2` or `≤ -1`
  by_cases h2 : ∃ i, 2 ≤ c i
  · obtain ⟨i, hi⟩ := h2
    have := le_spread w none (some i)
    simp only [ext0_none, ext0_some, w, Pi.sub_apply, zero_sub] at this
    have : (2 : ℝ) ≤ c i := by exact_mod_cast hi
    linarith [(h.1 i).2]
  by_cases h1 : ∃ i, c i ≤ -1
  · obtain ⟨i, hi⟩ := h1
    have := le_spread w (some i) none
    simp only [ext0_none, ext0_some, w, Pi.sub_apply, sub_zero] at this
    have : (c i : ℝ) ≤ -1 := by exact_mod_cast hi
    linarith [(h.1 i).1]
  simp only [not_exists, not_le] at h2 h1
  have h01 : ∀ i, c i = 0 ∨ c i = 1 := fun i => by
    have := h2 i
    have := h1 i
    omega
  -- an inversion: `c i = 0`, `c k = 1` with `i` before `k` in the order `π`
  by_cases hinv : ∃ i k, c i = 0 ∧ c k = 1 ∧ π.symm i < π.symm k
  · obtain ⟨i, k, hi, hk, hik⟩ := hinv
    have := le_spread w (some i) (some k)
    simp only [ext0_some, w, Pi.sub_apply, hi, hk, Int.cast_zero, Int.cast_one] at this
    have hti : t k ≤ t i := by
      have := h.2 hik.le
      simpa using this
    linarith
  · exfalso
    simp only [not_exists, not_and] at hinv
    let A : Finset (Fin n) := univ.filter fun l => c (π l) = 1
    have hA : ∀ l ∈ A, ∀ l' ≤ l, l' ∈ A := by
      intro l hl l' hl'
      simp only [A, mem_filter, mem_univ, true_and] at hl ⊢
      rcases h01 (π l') with h0 | h1'
      · rcases hl'.lt_or_eq with hlt | heq
        · exact absurd (by simpa using hlt) (hinv (π l') (π l) h0 hl)
        · rw [heq]; exact hl
      · exact h1'
    refine hc #A (card_le_univ A |>.trans (by simp)) (funext fun i => ?_)
    have key := mem_iff_lt_card_of_downClosed hA (π.symm i)
    simp only [A, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at key
    simp only [pre]
    rcases h01 i with h0 | h1'
    · rw [h0, ite_eq_right]
      intro hlt
      have := key.2 hlt
      rw [h0] at this
      exact absurd this (by norm_num)
    · rw [h1', ite_eq_left (key.1 h1')]

/-! ### Sums -/

theorem sum_μ : ∑ j ∈ range (n + 1), μ π t j = 1 := by
  simp only [μ]
  rw [Finset.sum_range_sub' (tt π t), tt_zero, tt_of_lt (π := π) (t := t) (k := n + 1) (by omega),
    sub_zero]

theorem sum_μ_pre (i : Fin n) :
    ∑ j ∈ range (n + 1), μ π t j * (pre π j i : ℝ) = t i := by
  set l : ℕ := ((π.symm i : Fin n) : ℕ)
  have hl : l < n := (π.symm i).2
  have e : ∀ j, μ π t j * (pre π j i : ℝ) = μ π t j - if j < l + 1 then μ π t j else 0 := by
    intro j
    simp only [pre]
    by_cases hj : l < j
    · rw [ite_eq_left hj, ite_eq_right (by omega)]; simp
    · rw [ite_eq_right hj, ite_eq_left (by omega)]; simp
  simp only [e, sum_sub_distrib]
  rw [← sum_filter, show (range (n + 1)).filter (· < l + 1) = range (l + 1) by
    ext j; simp only [mem_filter, mem_range]; omega]
  simp only [μ]
  rw [Finset.sum_range_sub' (tt π t), Finset.sum_range_sub' (tt π t),
    tt_of_lt (π := π) (t := t) (k := n + 1) (by omega), tt_succ_symm]
  ring

theorem pre_injective {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) (h : pre π j = pre π j') :
    j = j' := by
  by_contra hne
  wlog hlt : j < j' generalizing j j'
  · exact this hj' hj h.symm (Ne.symm hne) (by omega)
  have := congrFun h (π ⟨j, by omega⟩)
  simp only [pre, Equiv.symm_apply_apply, lt_irrefl, ite_false] at this
  rw [ite_eq_left (by simpa using hlt)] at this
  exact absurd this (by norm_num)

end Kuhn

end AdmissiblePrescribable

end
