module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From two colors to several colors

Let `v i`, `i ∈ L`, be finitely many real rows on a set `S`. Suppose that every finite set `U ⊆ S`
has signs `x` with `|∑_{s ∈ U} x s * v i s| ≤ D` for all `i`, that is, the hereditary two-color
discrepancy of the rows is at most `D`. Then every finite set `U` can be colored with `r` colors
so that each color class has the share `1 / r` of every row sum, up to `2 r D`.

* `TopComb.Discrepancy.exists_subset_abs_sum_sub_dyadic_le`: weights in `2⁻ⁿ ℤ ∩ [0, 1]` are rounded
  to `0` and `1`; the last binary digits are removed one after the other, with signs on the points
  where the digit is `1`;
* `TopComb.Discrepancy.exists_subset_abs_sum_sub_le`: a subset of `U` with the share `p ∈ [0, 1]` of
  every row sum, up to `2 D`;
* `TopComb.Discrepancy.exists_coloring_abs_sum_sub_le`: the coloring; one color is split off at a
  time, with the share `1 / r` of the remaining points.

The passage from two colors to several colors is due to B. Doerr. The statement is used in this form
in Appendix C of M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with
tolerance*, arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.Discrepancy

variable {S L A : Type*} {v : L → S → ℝ} {D : ℝ}

/-- **Rounding of dyadic weights.** If every finite set has signs with all signed row sums at most
`D`, then for weights `k s / 2 ^ n` with `k s ≤ 2 ^ n` there is a subset `T` of `U` whose row sums
differ from the weighted row sums over `U` by at most `(1 - 2⁻ⁿ) D`. -/
theorem exists_subset_abs_sum_sub_dyadic_le
    (h : ∀ U : Finset S, ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧
      ∀ i, |∑ s ∈ U, x s * v i s| ≤ D) (U : Finset S) (n : ℕ) :
    ∀ k : S → ℕ, (∀ s, k s ≤ 2 ^ n) → ∃ T ⊆ U, ∀ i,
      |∑ s ∈ T, v i s - ∑ s ∈ U, (k s : ℝ) / 2 ^ n * v i s| ≤ (1 - 1 / 2 ^ n) * D := by
  classical
  induction n with
  | zero =>
    intro k hk
    refine ⟨{s ∈ U | k s = 1}, filter_subset _ _, fun i => ?_⟩
    rw [sum_filter, ← sum_sub_distrib, sum_eq_zero, abs_zero]
    · simp
    · intro s _
      have := hk s
      rcases (by omega : k s = 0 ∨ k s = 1) with h | h <;> simp [h]
  | succ n ih =>
    intro k hk
    obtain ⟨x, hx, hxD⟩ := h {s ∈ U | k s % 2 = 1}
    -- the last digit is removed: `k s + x s` is even where `k s` is odd
    have hk' : ∀ s, ∃ m : ℕ, m ≤ 2 ^ n ∧
        (2 * m : ℝ) = k s + if k s % 2 = 1 then (x s : ℝ) else 0 := fun s => by
      have h1 := hk s
      rw [pow_succ] at h1
      by_cases h2 : k s % 2 = 1
      · rcases hx s with h3 | h3
        · refine ⟨k s / 2, by omega, ?_⟩
          have : (k s : ℝ) = 2 * (k s / 2 : ℕ) + 1 := by exact_mod_cast (by omega)
          rw [ite_eq_left h2, h3, this]
          push_cast
          ring
        · refine ⟨k s / 2 + 1, by omega, ?_⟩
          have : (k s : ℝ) = 2 * (k s / 2 : ℕ) + 1 := by exact_mod_cast (by omega)
          rw [ite_eq_left h2, h3, this, Nat.cast_add_one]
          push_cast
          ring
      · refine ⟨k s / 2, by omega, ?_⟩
        have : (k s : ℝ) = 2 * (k s / 2 : ℕ) := by exact_mod_cast (by omega)
        rw [ite_eq_right h2, ← this, add_zero]
    choose m hm hmk using hk'
    obtain ⟨T, hT, hTD⟩ := ih m hm
    refine ⟨T, hT, fun i => ?_⟩
    have h1 : ∑ s ∈ U, (m s : ℝ) / 2 ^ n * v i s = ∑ s ∈ U, (k s : ℝ) / 2 ^ (n + 1) * v i s +
        1 / 2 ^ (n + 1) * ∑ s ∈ U with k s % 2 = 1, x s * v i s := by
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      have h2 : (m s : ℝ) / 2 ^ n = (2 * m s) / 2 ^ (n + 1) := by
        rw [pow_succ]
        field_simp
      rw [h2, hmk]
      split_ifs <;> ring
    have h3 := hTD i
    rw [h1] at h3
    have h4 : |1 / 2 ^ (n + 1) * ∑ s ∈ U with k s % 2 = 1, (x s : ℝ) * v i s| ≤
        1 / 2 ^ (n + 1) * D := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hxD i) (by positivity)
    have h5 : (1 - 1 / 2 ^ (n + 1) : ℝ) * D = (1 - 1 / 2 ^ n) * D + 1 / 2 ^ (n + 1) * D := by
      rw [pow_succ]
      field_simp
      ring
    rw [h5]
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- If every finite set has signs with all signed row sums at most `D`, then for `0 ≤ p ≤ 1` every
finite set `U` has a subset with the share `p` of every row sum, up to `2 D`. -/
theorem exists_subset_abs_sum_sub_le [Finite L] (hD : 0 < D)
    (h : ∀ U : Finset S, ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧
      ∀ i, |∑ s ∈ U, x s * v i s| ≤ D) (U : Finset S) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ T ⊆ U, ∀ i, |∑ s ∈ T, v i s - p * ∑ s ∈ U, v i s| ≤ 2 * D := by
  cases nonempty_fintype L
  -- `n` so large that the rounding of `p` to `n` binary digits costs at most `D`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 ^ n : ℝ) * ∑ i, |∑ s ∈ U, v i s| ≤ D := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ) * ∑ i, |∑ s ∈ U, v i s|)
        Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (∑ i, |∑ s ∈ U, v i s|)
      simpa [one_div, inv_pow] using this
    exact ((h1.eventually (ge_mem_nhds hD))).exists
  have hk : ⌊p * 2 ^ n⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
    push_cast
    exact mul_le_of_le_one_left (by positivity) hp1)
  obtain ⟨T, hT, hTD⟩ := exists_subset_abs_sum_sub_dyadic_le h U n (fun _ => ⌊p * 2 ^ n⌋₊)
    fun _ => hk
  refine ⟨T, hT, fun i => ?_⟩
  have h1 := hTD i
  rw [← mul_sum] at h1
  have h2 : |(⌊p * 2 ^ n⌋₊ : ℝ) / 2 ^ n - p| ≤ 1 / 2 ^ n := by
    have h3 := Nat.floor_le (a := p * 2 ^ n) (by positivity)
    have h4 := Nat.lt_floor_add_one (p * 2 ^ n)
    have h5 : (⌊p * 2 ^ n⌋₊ : ℝ) / 2 ^ n - p = (⌊p * 2 ^ n⌋₊ - p * 2 ^ n) / 2 ^ n := by
      field_simp
    rw [h5, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have h3 : |((⌊p * 2 ^ n⌋₊ : ℝ) / 2 ^ n - p) * ∑ s ∈ U, v i s| ≤ D := by
    rw [abs_mul]
    refine le_trans ?_ hn
    exact mul_le_mul h2 (single_le_sum (f := fun i => |∑ s ∈ U, v i s|)
      (fun _ _ => abs_nonneg _) (mem_univ i)) (abs_nonneg _) (by positivity)
  have h4 : (1 - 1 / 2 ^ n : ℝ) * D ≤ D := by
    have : (0 : ℝ) ≤ 1 / 2 ^ n * D := by positivity
    linarith
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- The coloring with the letters of a nonempty finite set `B`. -/
private theorem exists_coloring_mem [Finite L] [DecidableEq A] (hD : 0 < D)
    (h : ∀ U : Finset S, ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧
      ∀ i, |∑ s ∈ U, x s * v i s| ≤ D) {B : Finset A} (hB : B.Nonempty) :
    ∀ U : Finset S, ∃ χ : S → A, (∀ s, χ s ∈ B) ∧ ∀ i, ∀ a ∈ B,
      |∑ s ∈ U with χ s = a, v i s - (1 / #B : ℝ) * ∑ s ∈ U, v i s| ≤ 2 * #B * D := by
  classical
  induction hB using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine fun U => ⟨fun _ => a, fun _ => mem_singleton_self a, fun i b hb => ?_⟩
    obtain rfl := mem_singleton.1 hb
    simp [hD.le]
  | cons a B ha hB ih =>
    intro U
    have hr : (1 : ℝ) ≤ #B := by exact_mod_cast hB.card_pos
    have hcard : ((#(cons a B ha) : ℕ) : ℝ) = #B + 1 := by rw [card_cons]; push_cast; rfl
    rw [hcard]
    obtain ⟨T, hT, hTD⟩ := exists_subset_abs_sum_sub_le hD h U (p := 1 / (#B + 1))
      (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    obtain ⟨χ, hχ, hχD⟩ := ih (U \ T)
    refine ⟨fun s => if s ∈ T then a else χ s, fun s => ?_, fun i b hb => ?_⟩
    · dsimp only
      split_ifs
      · exact mem_cons_self a B
      · exact mem_cons_of_mem (hχ s)
    · have h1 := hTD i
      rcases mem_cons.1 hb with rfl | hb
      · have h2 : ({s ∈ U | (if s ∈ T then b else χ s) = b} : Finset S) = T := by
          ext s
          rw [mem_filter]
          constructor
          · rintro ⟨-, h3⟩
            by_contra h4
            rw [ite_eq_right h4] at h3
            exact ha (h3 ▸ hχ s)
          · exact fun h3 => ⟨hT h3, ite_eq_left h3⟩
        rw [h2]
        refine h1.trans ?_
        nlinarith
      · have hab : a ≠ b := fun h3 => ha (h3 ▸ hb)
        have h2 : ({s ∈ U | (if s ∈ T then a else χ s) = b} : Finset S) =
            {s ∈ U \ T | χ s = b} := by
          ext s
          rw [mem_filter, mem_filter, mem_sdiff]
          by_cases h3 : s ∈ T <;> simp [h3, hab]
        have h3 := hχD i b hb
        have h4 : ∑ s ∈ U \ T, v i s = ∑ s ∈ U, v i s - ∑ s ∈ T, v i s := by
          rw [← sum_sdiff hT]
          ring
        rw [h2]
        rw [h4] at h3
        -- the share of the remaining points differs by the error of the first letter over `#B`
        have h5 : |(1 / #B : ℝ) * (∑ s ∈ T, v i s - 1 / (#B + 1) * ∑ s ∈ U, v i s)| ≤ 2 * D := by
          rw [abs_mul, abs_of_pos (by positivity)]
          refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h1
          exact (div_le_one (by positivity)).2 hr
        have h6 : (1 / #B : ℝ) * (∑ s ∈ U, v i s - ∑ s ∈ T, v i s) =
            1 / (#B + 1) * ∑ s ∈ U, v i s -
              1 / #B * (∑ s ∈ T, v i s - 1 / (#B + 1) * ∑ s ∈ U, v i s) := by
          field_simp
          ring
        rw [h6] at h3
        rw [abs_le] at h3 h5 ⊢
        constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- **From two colors to several colors** (B. Doerr; used in Appendix C of arXiv:2612.30206). If
every finite set has signs with all signed row sums at most `D`, then every finite set `U` has a
coloring with the letters of `A` such that each color class has the share `1 / |A|` of every row
sum, up to `2 |A| D`. -/
theorem exists_coloring_abs_sum_sub_le [Finite L] [Fintype A] [Nonempty A] [DecidableEq A]
    (hD : 0 < D) (h : ∀ U : Finset S, ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧
      ∀ i, |∑ s ∈ U, x s * v i s| ≤ D) (U : Finset S) :
    ∃ χ : S → A, ∀ i a,
      |∑ s ∈ U with χ s = a, v i s - (1 / Fintype.card A : ℝ) * ∑ s ∈ U, v i s| ≤
        2 * Fintype.card A * D := by
  obtain ⟨χ, -, hχ⟩ := exists_coloring_mem (A := A) hD h univ_nonempty U
  exact ⟨χ, fun i a => hχ i a (mem_univ a)⟩

/-- The form of `exists_coloring_abs_sum_sub_le` with a constant that depends only on the number
`r` of colors. -/
theorem exists_const_coloring_abs_sum_sub_le (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, 0 < C ∧
    ∀ (S L A : Type*) [Finite L] [Fintype A] [DecidableEq A] (v : L → S → ℝ) (D : ℝ),
      Fintype.card A = r → 0 < D →
      (∀ U : Finset S, ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧
        ∀ i, |∑ s ∈ U, x s * v i s| ≤ D) →
      ∀ U : Finset S, ∃ χ : S → A, ∀ i a,
        |∑ s ∈ U with χ s = a, v i s - (1 / r : ℝ) * ∑ s ∈ U, v i s| ≤ C * D := by
  refine ⟨2 * r, by positivity, fun S L A _ _ _ v D hA hD h U => ?_⟩
  have : Nonempty A := Fintype.card_pos_iff.1 (hA ▸ hr)
  subst hA
  exact exists_coloring_abs_sum_sub_le hD h U

end TopComb.Discrepancy
