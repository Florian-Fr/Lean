module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Configuration

/-!
# Expansion of finite projective planes

In a projective plane of order `q` with `n = q² + q + 1` lines almost all lines meet a given large
set `A` of points: at most `q (n - |A|) / (|A| + q)` lines are disjoint from `A`, and this number is
at most `n^(3/2) / |A|`. These are results of N. Alon. The proof here counts the pairs and triples
of points of `A` and lines through them, and applies the inequality of Cauchy and Schwarz; no
eigenvalues are needed.

* `TopComb.sum_card_filter_mem_line`, `TopComb.sum_card_filter_mem_line_sq`: the first and the
  second moment of the number of points of `A` on a line;
* `TopComb.card_filter_forall_notMem_mul_le`: the bound `q (n - |A|) / (|A| + q)`;
* `TopComb.card_filter_forall_notMem_le_div`: the bound `n^(3/2) / |A|`.

## References

* N. Alon, *Expanders, sorting in rounds and superconcentrators of limited depth*, Proc. 17th ACM
  Symposium on Theory of Computing (1985), 98–102.
* M. Tancer, *Non-representability of finite projective planes by convex sets*, arXiv:0908.4038,
  Theorem 2.2.
-/

@[expose] public section

open Finset Configuration

namespace TopComb

variable {𝓟 𝓛 : Type*} [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛] [Fintype 𝓟] [Fintype 𝓛]

open scoped Classical in
/-- The number of lines through two given points of a projective plane of order `q` is `q + 1` if
the points are equal, and `1` otherwise. -/
theorem card_filter_mem_and_mem (p p' : 𝓟) :
    #{l : 𝓛 | p ∈ l ∧ p' ∈ l} = if p = p' then ProjectivePlane.order 𝓟 𝓛 + 1 else 1 := by
  split_ifs with h
  · subst h
    rw [← ProjectivePlane.lineCount_eq 𝓛 p, lineCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp
  · obtain ⟨h1, h2⟩ := HasLines.mkLine_ax (L := 𝓛) h
    refine card_eq_one.2 ⟨HasLines.mkLine h, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hl => (Nondegenerate.eq_or_eq hl.1 hl.2 h1 h2).resolve_left h,
      fun hl => hl ▸ ⟨h1, h2⟩⟩

open scoped Classical in
/-- The number of incidences of the points of `A` is `(q + 1) |A|`. -/
theorem sum_card_filter_mem_line (A : Finset 𝓟) :
    ∑ l : 𝓛, #{p ∈ A | p ∈ l} = (ProjectivePlane.order 𝓟 𝓛 + 1) * #A := by
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  simpa using card_filter_mem_and_mem (𝓛 := 𝓛) p p

open scoped Classical in
/-- The sum of the squares of the numbers `|l ∩ A|` over all lines `l` is `|A| (|A| + q)`. -/
theorem sum_card_filter_mem_line_sq (A : Finset 𝓟) :
    ∑ l : 𝓛, #{p ∈ A | p ∈ l} ^ 2 = #A * (#A + ProjectivePlane.order 𝓟 𝓛) := by
  have h1 (l : 𝓛) : #{p ∈ A | p ∈ l} ^ 2 =
      ∑ p ∈ A, ∑ p' ∈ A, if p ∈ l ∧ p' ∈ l then 1 else 0 := by
    rw [sq, card_filter, sum_mul_sum]
    simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ p ∈ A, ∑ l : 𝓛, ∑ p' ∈ A, (if p ∈ l ∧ p' ∈ l then 1 else 0) =
      #A + ProjectivePlane.order 𝓟 𝓛 := fun p hp => by
    rw [sum_comm]
    simp only [← card_filter, card_filter_mem_and_mem]
    rw [← add_sum_erase A _ hp, ite_eq_left rfl, sum_congr rfl fun p' hp' =>
      ite_eq_right (ne_of_mem_erase hp').symm, sum_const, card_erase_of_mem hp, smul_eq_mul]
    have := card_pos.2 ⟨p, hp⟩
    omega
  rw [sum_congr rfl h2, sum_const, smul_eq_mul]

open scoped Classical in
/-- **Expansion of projective planes, exact form**: at most `q (n - |A|) / (|A| + q)` lines of a
projective plane of order `q` with `n` points are disjoint from the set `A` of points. -/
theorem card_filter_forall_notMem_mul_le (A : Finset 𝓟) :
    (#{l : 𝓛 | ∀ p ∈ A, p ∉ l} : ℝ) * (#A + ProjectivePlane.order 𝓟 𝓛) ≤
      ProjectivePlane.order 𝓟 𝓛 * (Fintype.card 𝓟 - #A) := by
  set q := ProjectivePlane.order 𝓟 𝓛
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [mul_comm, ProjectivePlane.card_points_eq_card_lines 𝓟 𝓛, q]
  have hn : (Fintype.card 𝓟 : ℝ) = q ^ 2 + q + 1 := by
    exact_mod_cast ProjectivePlane.card_points 𝓟 𝓛
  have hn' : (Fintype.card 𝓛 : ℝ) = q ^ 2 + q + 1 := by
    exact_mod_cast ProjectivePlane.card_lines 𝓟 𝓛
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hsplit : (#{l : 𝓛 | ∀ p ∈ A, p ∉ l} : ℝ) + #{l : 𝓛 | ¬ ∀ p ∈ A, p ∉ l} =
      Fintype.card 𝓛 := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) (p := fun l : 𝓛 => ∀ p ∈ A, p ∉ l)
  set B : Finset 𝓛 := {l : 𝓛 | ¬ ∀ p ∈ A, p ∉ l}
  have h0 : ∀ l ∉ B, #{p ∈ A | p ∈ l} = 0 := fun l hl => by
    simp only [B, mem_filter, mem_univ, true_and, not_not] at hl
    exact card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp => hl p hp)
  have h1 : ∑ l ∈ B, #{p ∈ A | p ∈ l} = (q + 1) * #A := by
    rw [← sum_card_filter_mem_line A]
    exact sum_subset (subset_univ B) fun l _ hl => h0 l hl
  have h2 : ∑ l ∈ B, #{p ∈ A | p ∈ l} ^ 2 ≤ #A * (#A + q) := by
    rw [← sum_card_filter_mem_line_sq A]
    exact sum_le_sum_of_subset (subset_univ B)
  have h3 : ((q + 1) * #A) ^ 2 ≤ #B * (#A * (#A + q)) := by
    rw [← h1]
    exact sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ h2)
  have h4 : ((q + 1) * (#A : ℝ)) ^ 2 ≤ #B * (#A * (#A + q)) := by exact_mod_cast h3
  have h5 : (q + 1 : ℝ) ^ 2 * #A ≤ #B * (#A + q) := by
    refine le_of_mul_le_mul_left ?_ ha
    linarith
  rw [hn'] at hsplit
  rw [hn, eq_sub_of_add_eq hsplit]
  linarith

open scoped Classical in
/-- **Expansion of projective planes** (N. Alon; arXiv:0908.4038, Theorem 2.2): if `A` is a nonempty
set of points of a finite projective plane with `n` points, then at most `n^(3/2) / |A|` lines are
disjoint from `A`. -/
theorem card_filter_forall_notMem_le_div {A : Finset 𝓟} (hA : A.Nonempty) :
    (#{l : 𝓛 | ∀ p ∈ A, p ∉ l} : ℝ) ≤ (Fintype.card 𝓟 : ℝ) ^ (3 / 2 : ℝ) / #A := by
  have h := card_filter_forall_notMem_mul_le (𝓛 := 𝓛) A
  set q := ProjectivePlane.order 𝓟 𝓛
  set n := Fintype.card 𝓟
  set m : ℝ := ((#{l : 𝓛 | ∀ p ∈ A, p ∉ l} : ℕ) : ℝ)
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn : (n : ℝ) = q ^ 2 + q + 1 := by exact_mod_cast ProjectivePlane.card_points 𝓟 𝓛
  have e : (n : ℝ) ^ (3 / 2 : ℝ) = √n * n := by
    have : (n : ℝ) ≠ 0 := by rw [hn]; positivity
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one this, ← Real.sqrt_eq_rpow]
  have h2 : (q : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by rw [hn]; linarith)
  rw [le_div_iff₀ ha, e]
  have h3 : (q : ℝ) * n ≤ √n * n := by gcongr
  nlinarith [mul_nonneg hm hq, mul_nonneg hq ha.le]

end TopComb
