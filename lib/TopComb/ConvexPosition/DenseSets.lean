module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import TopComb.ConvexPosition.DistanceRatios
import TopComb.Incidences.ErdosSzekeres

/-!
# Convex independent subsets of dense sets

A set of `n` points in the plane is `c`-dense if the ratio of its largest and its smallest distance
is at most `c √n`. Every `c`-dense set of `n` points contains at least `c₁ n^(1/3)` convex
independent points, where `c₁ > 0` depends only on `c`.

Let the smallest distance be `1` and let the points lie in a square of side `D`. For a number `t`
consider the strips between the translates of the parabola `y = (x + t)² / D` by the multiples of
`g² / D` in the vertical direction, and divide them into cells by vertical lines at distance `g`.
Points from cells of one strip, no two of which are the same or adjacent, are convex independent,
since every point is separated from the others by the tangent direction of the parabola. If `g³` is
a small multiple of `D`, then for a suitable `t` at least half as many cells as points contain a
point. This follows by averaging over `t`, since for two points at horizontal distance `r` the
fraction of the numbers `t` for which they lie in one strip is of the order `g² / (D r)`. As there
are only about `D² / g²` strips, one of them has at least about `n g² / D²` nonempty cells.

## Main results

* `TopComb.ConvexPosition.IsDenseSet`: `c`-dense sets.
* `TopComb.ConvexPosition.IsDenseSet.exists_convexIndependent`: **Valtr's theorem on dense sets**.

## References

* P. Valtr, *Convex independent sets and 7-holes in restricted planar point sets*, Discrete Comput.
  Geom. 7 (1992), 135–152.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A finite set `X` of points in the plane is **`c`-dense** if the ratio of the largest and the
smallest distance of its points is at most `c √n`, where `n` is the number of points. -/
def IsDenseSet (c : ℝ) (X : Finset ℝ²) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, z ≠ w → dist x y ≤ c * √(#X) * dist z w

theorem IsDenseSet.mono {c d : ℝ} {X : Finset ℝ²} (h : IsDenseSet c X) (hcd : c ≤ d) :
    IsDenseSet d X :=
  fun x hx y hy z hz w hw hzw => (h x hx y hy z hz w hw hzw).trans (by gcongr)

/-- A sum of inverse numbers, if the number of the terms is at most quadratic. -/
theorem sum_inv_le_of_card_le_sq {ι : Type*} (S : Finset ι) (f : ι → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ x ∈ S, 0 < f x) (h : ∀ ρ, (#{x ∈ S | f x ≤ ρ} : ℝ) ≤ (A * ρ) ^ 2) :
    ∑ x ∈ S, (f x)⁻¹ ≤ 2 * A * √(#S) := by
  classical
  induction S using Finset.induction_on_max_value f with
  | empty => simp
  | insert a s ha hmax ih =>
    have h1 := ih (fun x hx => hf x (mem_insert_of_mem hx)) fun ρ => by
      refine le_trans ?_ (h ρ)
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_insert _ _))
    have h2 := h (f a)
    rw [filter_true_of_mem fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      exacts [le_rfl, hmax x hx], card_insert_of_notMem ha] at h2
    have h3 := hf a (mem_insert_self _ _)
    rw [sum_insert ha, card_insert_of_notMem ha]
    push_cast at h2 ⊢
    set n : ℝ := ((#s : ℕ) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have h4 : √(n + 1) ≤ A * f a := Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
    have h5 : 0 < √(n + 1) := Real.sqrt_pos.2 (by linarith)
    have h6 : √n ≤ √(n + 1) := Real.sqrt_le_sqrt (by linarith)
    have h7 : (f a)⁻¹ ≤ A / √(n + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h3 h5]
      linarith
    have h8 : 1 / √(n + 1) ≤ 2 * (√(n + 1) - √n) := by
      rw [div_le_iff₀ h5]
      nlinarith [Real.sq_sqrt hn0, Real.sq_sqrt (by linarith : 0 ≤ n + 1), Real.sqrt_nonneg n,
        sq_nonneg (√(n + 1) - √n)]
    have h9 : A / √(n + 1) ≤ A * (2 * (√(n + 1) - √n)) := by
      rw [div_eq_mul_one_div]
      gcongr
    nlinarith

/-- The number of the values of a function and the number of the pairs with the same value. -/
private theorem card_le_card_image_add {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) :
    #S ≤ #(S.image f) + ∑ x ∈ S, #{y ∈ S | y ≠ x ∧ f x = f y} := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, sum_insert ha, image_insert]
    have h1 : ∑ x ∈ s, #{y ∈ s | y ≠ x ∧ f x = f y} ≤
        ∑ x ∈ s, #{y ∈ insert a s | y ≠ x ∧ f x = f y} :=
      sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (subset_insert _ _))
    by_cases h : f a ∈ s.image f
    · rw [insert_eq_of_mem h]
      obtain ⟨y, hy, hya⟩ := mem_image.1 h
      have h2 : 0 < #{y ∈ insert a s | y ≠ a ∧ f a = f y} :=
        card_pos.2 ⟨y, mem_filter.2 ⟨mem_insert_of_mem hy, fun h0 => ha (h0 ▸ hy), hya.symm⟩⟩
      omega
    · rw [card_insert_of_notMem h]
      omega

/-- The number of terms of an arithmetic progression in an interval. -/
private theorem card_progression_le (M : ℕ) (a b w : ℝ) (hb : b ≠ 0) (hw : 0 ≤ w) :
    (#{i ∈ range M | |a + b * (i : ℕ)| < w} : ℝ) ≤ 2 * w / |b| + 1 := by
  set S := {i ∈ range M | |a + b * (i : ℕ)| < w} with hS
  have hb' : 0 < |b| := abs_pos.2 hb
  obtain h0 | hne := S.eq_empty_or_nonempty
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  have h1 := (mem_filter.1 (S.min'_mem hne)).2
  have h2 := (mem_filter.1 (S.max'_mem hne)).2
  have hle : S.min' hne ≤ S.max' hne := S.min'_le_max' hne
  have h3 : #S ≤ S.max' hne - S.min' hne + 1 := by
    have h4 := card_le_card (show S ⊆ Icc (S.min' hne) (S.max' hne) from
      fun i hi => mem_Icc.2 ⟨S.min'_le i hi, S.le_max' i hi⟩)
    rw [Nat.card_Icc] at h4
    omega
  have h4 : (#S : ℝ) ≤ ((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ) + 1 := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast h3
  have h5 : |b| * (((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ)) ≤ 2 * w := by
    have h6 : (0 : ℝ) ≤ ((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ) :=
      sub_nonneg.2 (by exact_mod_cast hle)
    rw [← abs_of_nonneg h6, ← abs_mul]
    have h7 : b * (((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ)) =
        (a + b * (S.max' hne : ℕ)) - (a + b * (S.min' hne : ℕ)) := by ring
    rw [h7]
    exact (abs_sub _ _).trans (by linarith)
  have h6 : ((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ) ≤ 2 * w / |b| := by
    rw [le_div_iff₀ hb']
    linarith
  linarith

/-- The vertical position of a point in relation to the parabola `y = (x + t)² / D`. -/
private def height (D t : ℝ) (x : ℝ²) : ℝ := x 1 - (x 0 + t) ^ 2 / D

/-- The cell of a point: the numbers of its column and of its strip. -/
private def cell (D g t : ℝ) (x : ℝ²) : ℤ × ℤ := (⌊x 0 / g⌋, ⌊height D t x / (g ^ 2 / D)⌋)

private theorem abs_sub_lt_of_floor_eq {a b w : ℝ} (hw : 0 < w) (h : ⌊a / w⌋ = ⌊b / w⌋) :
    |a - b| < w := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rwa [← sub_div, abs_div, abs_of_pos hw, div_lt_one hw] at h1

/-- The points that can lie in one cell with `x`, at horizontal distance at most `ρ`. -/
private theorem card_near_le {X : Finset ℝ²} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    {x : ℝ²} (hx : x ∈ X) (ρ : ℝ) :
    (#{y ∈ X | (y ≠ x ∧ |x 1 - y 1| ≤ 4 * |x 0 - y 0| + 1 / 2) ∧ |x 0 - y 0| ≤ ρ} : ℝ) ≤
      (50 * ρ) ^ 2 := by
  set S := {y ∈ X | (y ≠ x ∧ |x 1 - y 1| ≤ 4 * |x 0 - y 0| + 1 / 2) ∧ |x 0 - y 0| ≤ ρ} with hS
  obtain h0 | ⟨y, hy⟩ := S.eq_empty_or_nonempty
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  have hsq (y z : ℝ²) : dist y z ^ 2 = |y 0 - z 0| ^ 2 + |y 1 - z 1| ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq]
  have hρ : 1 / 10 ≤ ρ := by
    obtain ⟨hyX, ⟨hyx, h1⟩, h2⟩ := mem_filter.1 hy
    have h3 := hX x hx y hyX hyx.symm
    have h4 := hsq x y
    by_contra! h5
    have h6 := abs_nonneg (x 0 - y 0)
    have h7 := abs_nonneg (x 1 - y 1)
    nlinarith
  have hdist : ∀ y ∈ S, dist x y ≤ 10 * ρ := by
    intro y hy
    obtain ⟨-, ⟨-, h1⟩, h2⟩ := mem_filter.1 hy
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [hsq]
    have h6 := abs_nonneg (x 0 - y 0)
    have h7 := abs_nonneg (x 1 - y 1)
    have h8 : |x 1 - y 1| ≤ 9 * ρ := by linarith
    nlinarith
  have h1 := card_le_one_add_div_pow (X := S) (δ := 1) (D := 20 * ρ) one_pos (by linarith)
    (fun y hy z hz => hX y (mem_filter.1 hy).1 z (mem_filter.1 hz).1) fun y hy z hz =>
      (dist_triangle_left y z x).trans (by linarith [hdist y hy, hdist z hz])
  rw [finrank_euclideanSpace_fin] at h1
  refine h1.trans ?_
  gcongr
  linarith

/-- **Averaging.** For some `t` the points lie in at least half as many cells. -/
private theorem exists_card_le_card_cells {X : Finset ℝ²} {D g : ℝ} (hne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) (h0 : ∀ x ∈ X, ∀ i, 0 ≤ x i ∧ x i ≤ D)
    (hD : 1 ≤ D) (hg : 0 < g) (hgD : 20000 * g ^ 3 = D) :
    ∃ t, 0 ≤ t ∧ t ≤ D ∧ #X ≤ 2 * #(X.image (cell D g t)) := by
  classical
  have hD0 : 0 < D := by linarith
  have hw : 0 < g ^ 2 / D := by positivity
  have hw2 : g ^ 2 / D ≤ 1 / 2 := by
    have h1 : 1 / 100 ≤ g := by
      by_contra! h1
      have h2 : g ^ 3 < (1 / 100) ^ 3 := by gcongr
      norm_num at h2
      linarith
    rw [div_le_iff₀ hD0, ← hgD]
    nlinarith [sq_nonneg g, mul_le_mul_of_nonneg_left h1 (sq_nonneg g)]
  set n := #X with hn
  have hn0 : 0 < n := card_pos.2 hne
  set M := 4 * n with hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let t : ℕ → ℝ := fun i => i * (D / M)
  have ht (i : ℕ) (hi : i ∈ range M) : 0 ≤ t i ∧ t i ≤ D := by
    refine ⟨by positivity, ?_⟩
    have h1 : (i : ℝ) ≤ M := by exact_mod_cast (mem_range.1 hi).le
    calc t i ≤ M * (D / M) := by
          change (i : ℝ) * (D / M) ≤ _
          gcongr
      _ = D := by field_simp
  by_contra! hc
  -- the number of the pairs in one cell, for all `t`
  have hpairs (x : ℝ²) (hx : x ∈ X) :
      (∑ y ∈ X with y ≠ x, (#{i ∈ range M | cell D g (t i) x = cell D g (t i) y} : ℝ)) ≤ M / 2 := by
    set S := {y ∈ X | (y ≠ x ∧ |x 1 - y 1| ≤ 4 * |x 0 - y 0| + 1 / 2) ∧ |x 0 - y 0| ≤ g} with hS
    have hpos : ∀ y ∈ S, 0 < |x 0 - y 0| := by
      intro y hy
      by_contra! h1
      have h2 := card_near_le hX hx 0
      rw [mul_zero, zero_pow two_ne_zero] at h2
      have h3 : 0 < #{y ∈ X | (y ≠ x ∧ |x 1 - y 1| ≤ 4 * |x 0 - y 0| + 1 / 2) ∧
          |x 0 - y 0| ≤ 0} :=
        card_pos.2 ⟨y, mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.1, h1⟩⟩
      have h4 : (0 : ℝ) < #{y ∈ X | (y ≠ x ∧ |x 1 - y 1| ≤ 4 * |x 0 - y 0| + 1 / 2) ∧
          |x 0 - y 0| ≤ 0} := by exact_mod_cast h3
      linarith
    have hheight (s : ℝ) (y : ℝ²) : height D s x - height D s y =
        (x 1 - y 1) - (x 0 - y 0) * (x 0 + y 0 + 2 * s) / D := by
      unfold height
      field_simp
      ring
    -- only the points of `S` can lie in one cell with `x`
    have h1 : ∑ y ∈ X with y ≠ x, (#{i ∈ range M | cell D g (t i) x = cell D g (t i) y} : ℝ) =
        ∑ y ∈ S, (#{i ∈ range M | cell D g (t i) x = cell D g (t i) y} : ℝ) := by
      refine (sum_subset (fun y hy => ?_) fun y hy hyS => ?_).symm
      · obtain ⟨hyX, ⟨hyx, -⟩, -⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨hyX, hyx⟩
      · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro i hi hcell
        obtain ⟨hyX, hyx⟩ := mem_filter.1 hy
        refine hyS (mem_filter.2 ⟨hyX, ⟨hyx, ?_⟩, ?_⟩)
        · have h2 := abs_sub_lt_of_floor_eq hw (Prod.ext_iff.1 hcell).2
          rw [hheight] at h2
          have h3 : |(x 0 - y 0) * (x 0 + y 0 + 2 * t i) / D| ≤ 4 * |x 0 - y 0| := by
            have h4 : 0 ≤ x 0 + y 0 + 2 * t i := by
              linarith [(h0 x hx 0).1, (h0 y hyX 0).1, (ht i hi).1]
            rw [abs_div, abs_mul, abs_of_nonneg h4, abs_of_pos hD0, div_le_iff₀ hD0]
            have h5 : x 0 + y 0 + 2 * t i ≤ 4 * D := by
              linarith [(h0 x hx 0).2, (h0 y hyX 0).2, (ht i hi).2]
            nlinarith [abs_nonneg (x 0 - y 0)]
          have h4 := abs_sub_abs_le_abs_sub (x 1 - y 1)
            ((x 0 - y 0) * (x 0 + y 0 + 2 * t i) / D)
          linarith
        · exact (abs_sub_lt_of_floor_eq hg (Prod.ext_iff.1 hcell).1).le
    rw [h1]
    have h2 : ∀ y ∈ S, (#{i ∈ range M | cell D g (t i) x = cell D g (t i) y} : ℝ) ≤
        g ^ 2 * M / D * |x 0 - y 0|⁻¹ + 1 := by
      intro y hy
      have hy0 := hpos y hy
      have hb : -(2 * (x 0 - y 0) / M) ≠ 0 :=
        neg_ne_zero.2 (div_ne_zero (mul_ne_zero two_ne_zero (abs_pos.1 hy0)) hM0.ne')
      have h3 := card_progression_le M ((x 1 - y 1) - (x 0 - y 0) * (x 0 + y 0) / D)
        (-(2 * (x 0 - y 0) / M)) (g ^ 2 / D) hb hw.le
      have h4 : 2 * (g ^ 2 / D) / |-(2 * (x 0 - y 0) / M)| = g ^ 2 * M / D * |x 0 - y 0|⁻¹ := by
        rw [abs_neg, abs_div, abs_mul, abs_two, abs_of_pos hM0]
        field_simp
      rw [h4] at h3
      refine le_trans ?_ h3
      refine Nat.cast_le.2 (card_le_card fun i hi => ?_)
      obtain ⟨hi, hcell⟩ := mem_filter.1 hi
      refine mem_filter.2 ⟨hi, ?_⟩
      have h5 := abs_sub_lt_of_floor_eq hw (Prod.ext_iff.1 hcell).2
      rw [hheight] at h5
      convert h5 using 2
      simp only [t]
      field_simp
      ring
    have hcard : (#S : ℝ) ≤ (50 * g) ^ 2 := card_near_le hX hx g
    have h3 : ∑ y ∈ S, |x 0 - y 0|⁻¹ ≤ 2 * 50 * √(#S) := by
      refine sum_inv_le_of_card_le_sq S (fun y => |x 0 - y 0|) 50 (by norm_num) hpos fun ρ => ?_
      refine le_trans ?_ (card_near_le hX hx ρ)
      refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
      obtain ⟨hy, hyρ⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.1, hyρ⟩
    have h4 : √(#S) ≤ 50 * g := Real.sqrt_le_iff.2 ⟨by positivity, hcard⟩
    have h5 : (#S : ℝ) ≤ n := by exact_mod_cast card_le_card (filter_subset _ _)
    have h6 : (0 : ℝ) ≤ g ^ 2 * M / D := by positivity
    calc _ ≤ ∑ y ∈ S, (g ^ 2 * M / D * |x 0 - y 0|⁻¹ + 1) := sum_le_sum h2
      _ = g ^ 2 * M / D * ∑ y ∈ S, |x 0 - y 0|⁻¹ + #S := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ g ^ 2 * M / D * (2 * 50 * (50 * g)) + n := by
          gcongr
          exact h3.trans (by gcongr)
      _ = M / 2 := by
          rw [← hgD, hM]
          push_cast
          field_simp
          ring
  have h1 : ∀ i ∈ range M, (n : ℝ) / 2 <
      ∑ x ∈ X, (#{y ∈ X | y ≠ x ∧ cell D g (t i) x = cell D g (t i) y} : ℝ) := by
    intro i hi
    have h2 := hc (t i) (ht i hi).1 (ht i hi).2
    have h3 := card_le_card_image_add X (cell D g (t i))
    rw [div_lt_iff₀ two_pos]
    exact_mod_cast (by omega : n < (∑ x ∈ X, #{y ∈ X | y ≠ x ∧ cell D g (t i) x =
      cell D g (t i) y}) * 2)
  have h2 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) h1
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at h2
  have h3 : ∑ x ∈ X, ∑ i ∈ range M,
      (#{y ∈ X | y ≠ x ∧ cell D g (t i) x = cell D g (t i) y} : ℝ) ≤ ∑ _x ∈ X, (M : ℝ) / 2 := by
    refine sum_le_sum fun x hx => le_trans (le_of_eq ?_) (hpairs x hx)
    have h4 (i : ℕ) : (#{y ∈ X | y ≠ x ∧ cell D g (t i) x = cell D g (t i) y} : ℝ) =
        ∑ y ∈ X with y ≠ x, if cell D g (t i) x = cell D g (t i) y then 1 else 0 := by
      rw [← filter_filter, card_filter]
      push_cast
      rfl
    simp only [h4]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [card_filter]
    push_cast
    rfl
  rw [sum_const, nsmul_eq_mul] at h3
  linarith

/-- Dense sets with the smallest distance `1` in a square. -/
private theorem exists_supported_subset {X : Finset ℝ²} {D g : ℝ} (hne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) (h0 : ∀ x ∈ X, ∀ i, 0 ≤ x i ∧ x i ≤ D)
    (hD : 1 ≤ D) (hg : 0 < g) (hgD : 20000 * g ^ 3 = D) :
    ∃ Y ⊆ X, (∀ y ∈ Y, ∃ f : ℝ² →ₗ[ℝ] ℝ, ∀ x ∈ Y, x ≠ y → f y < f x) ∧
      #X * g ^ 2 / (28 * D ^ 2) ≤ #Y := by
  classical
  obtain ⟨t, ht0, htD, hcard⟩ := exists_card_le_card_cells hne hX h0 hD hg hgD
  have hD0 : 0 < D := by linarith
  have hw : 0 < g ^ 2 / D := by positivity
  have hgleD : g ≤ D := by
    by_contra! h1
    nlinarith [mul_pos hg hg, pow_pos hg 3]
  set Z := X.image (cell D g t) with hZ
  set w := g ^ 2 / D with hwdef
  -- the strips
  let T : Finset (ℤ × ℤ) := Icc 0 1 ×ˢ Icc ⌊-(4 * D) / w⌋ ⌊D / w⌋
  have hmaps : ∀ z ∈ Z, (z.1 % 2, z.2) ∈ T := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    refine mem_product.2 ⟨mem_Icc.2 (by dsimp only; omega), mem_Icc.2 ⟨?_, ?_⟩⟩
    · refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hw.le)
      have h1 : (x 0 + t) ^ 2 / D ≤ 4 * D := by
        rw [div_le_iff₀ hD0]
        nlinarith [(h0 x hx 0).1, (h0 x hx 0).2]
      unfold height
      linarith [(h0 x hx 1).1]
    · refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hw.le)
      have h1 : 0 ≤ (x 0 + t) ^ 2 / D := by positivity
      unfold height
      linarith [(h0 x hx 1).2]
  have hDw : D / w = D ^ 2 / g ^ 2 := by
    rw [hwdef]
    field_simp
  have hDg : 1 ≤ D ^ 2 / g ^ 2 := by
    rw [one_le_div (by positivity)]
    gcongr
  have hTcard : (#T : ℝ) ≤ 14 * (D ^ 2 / g ^ 2) := by
    have h1 : -(4 * D) / w = -(4 * (D / w)) := by ring
    have h2 : (#(Icc ⌊-(4 * D) / w⌋ ⌊D / w⌋) : ℝ) ≤ 7 * (D ^ 2 / g ^ 2) := by
      have h3 : (⌊-(4 * D) / w⌋ : ℤ) ≤ ⌊D / w⌋ + 1 := by
        have h4 : ⌊-(4 * D) / w⌋ ≤ ⌊D / w⌋ :=
          Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hw.le)
        omega
      have h4 : ((#(Icc ⌊-(4 * D) / w⌋ ⌊D / w⌋) : ℤ) : ℝ) =
          (⌊D / w⌋ : ℝ) + 1 - (⌊-(4 * D) / w⌋ : ℝ) := by
        rw [Int.card_Icc_of_le _ _ h3]
        push_cast
        rfl
      rw [Int.cast_natCast] at h4
      rw [h4]
      have h5 := Int.floor_le (D / w)
      have h6 := Int.sub_one_lt_floor (-(4 * D) / w)
      rw [h1] at h6 ⊢
      rw [hDw] at h5 h6 ⊢
      linarith
    simp only [T, card_product, Int.card_Icc]
    rw [Int.card_Icc] at h2
    push_cast at h2 ⊢
    linarith
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hmaps _ (mem_image_of_mem _ hx)⟩
  obtain ⟨⟨p, j⟩, -, hpj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (M := ℝ) hmaps hTne
    (b := #X * g ^ 2 / (28 * D ^ 2)) (by
      rw [nsmul_eq_mul]
      have h1 : (#X : ℝ) ≤ 2 * #Z := by exact_mod_cast hcard
      calc (#T : ℝ) * ((#X : ℝ) * g ^ 2 / (28 * D ^ 2))
          ≤ 14 * (D ^ 2 / g ^ 2) * ((#X : ℝ) * g ^ 2 / (28 * D ^ 2)) := by gcongr
        _ = (#X : ℝ) / 2 := by
            field_simp
            ring
        _ ≤ (#Z : ℝ) := by linarith)
  set F := {z ∈ Z | (z.1 % 2, z.2) = (p, j)} with hF
  -- one point in every cell
  have hpick : ∀ z ∈ F, ∃ x ∈ X, cell D g t x = z := fun z hz => mem_image.1 (mem_filter.1 hz).1
  choose! pick hpickX hpick using hpick
  have hinj : Set.InjOn pick F := fun z hz z' hz' h1 => by
    rw [← hpick z hz, ← hpick z' hz', h1]
  refine ⟨F.image pick, image_subset_iff.2 hpickX, fun y hy => ?_, ?_⟩
  · refine ⟨(EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).toLinearMap -
      (2 * (y 0 + t) / D) • (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).toLinearMap, fun x hx hxy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hx
    have h1 := hpick z hz
    have h2 := hpick z' hz'
    have h3 := Prod.ext_iff.1 (mem_filter.1 hz).2
    have h4 := Prod.ext_iff.1 (mem_filter.1 hz').2
    dsimp only at h3 h4
    have h5 : z ≠ z' := fun h => hxy (by rw [h])
    have h6 : z.1 ≠ z'.1 := fun h => h5 (Prod.ext h (h3.2.trans h4.2.symm))
    set x := pick z'
    set y := pick z
    -- the points are at least `g` apart in the horizontal direction
    have h7 : g ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      have a1 : (z.1 : ℝ) ≤ y 0 / g := by
        rw [← h1]
        exact Int.floor_le _
      have a2 : y 0 / g < z.1 + 1 := by
        rw [← h1]
        exact Int.lt_floor_add_one _
      have a3 : (z'.1 : ℝ) ≤ x 0 / g := by
        rw [← h2]
        exact Int.floor_le _
      have a4 : x 0 / g < z'.1 + 1 := by
        rw [← h2]
        exact Int.lt_floor_add_one _
      rw [le_div_iff₀ hg] at a1 a3
      rw [div_lt_iff₀ hg] at a2 a4
      rcases h6.lt_or_gt with h6 | h6
      · have a5 : (z.1 : ℝ) + 2 ≤ z'.1 := by exact_mod_cast (by omega : z.1 + 2 ≤ z'.1)
        have a6 : g ≤ x 0 - y 0 := by nlinarith
        gcongr
      · have a5 : (z'.1 : ℝ) + 2 ≤ z.1 := by exact_mod_cast (by omega : z'.1 + 2 ≤ z.1)
        have a6 : g ≤ y 0 - x 0 := by nlinarith
        rw [← neg_sub (y 0), neg_sq]
        gcongr
    have h8 : |height D t x - height D t y| < w := by
      refine abs_sub_lt_of_floor_eq hw ?_
      have a1 := (Prod.ext_iff.1 h1).2
      have a2 := (Prod.ext_iff.1 h2).2
      exact a2.trans (h4.2.trans (h3.2.symm.trans a1.symm))
    have h9 : height D t x - height D t y + (x 0 - y 0) ^ 2 / D =
        (x 1 - 2 * (y 0 + t) / D * x 0) - (y 1 - 2 * (y 0 + t) / D * y 0) := by
      unfold height
      field_simp
      ring
    have h10 : w ≤ (x 0 - y 0) ^ 2 / D := div_le_div_of_nonneg_right h7 hD0.le
    have h11 := (abs_lt.1 h8).1
    change y 1 - 2 * (y 0 + t) / D * y 0 < x 1 - 2 * (y 0 + t) / D * x 0
    linarith
  · rwa [card_image_of_injOn hinj]

/-- **Convex independent subsets of dense sets** (P. Valtr, *Convex independent sets and 7-holes in
restricted planar point sets*, 1992). For every `c > 0` there is `c₁ > 0` such that every `c`-dense
set of `n` points in the plane contains at least `c₁ n^(1/3)` convex independent points.
J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1. -/
theorem IsDenseSet.exists_convexIndependent {c : ℝ} (hc : 0 < c) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ X : Finset ℝ², IsDenseSet c X →
      ∃ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → ℝ²) ∧ c₁ * (#X : ℝ) ^ (1 / 3 : ℝ) ≤ #Y := by
  classical
  refine ⟨min 1 ((c / 20000) ^ (2 / 3 : ℝ) / (28 * c ^ 2)), by positivity, fun X hX => ?_⟩
  rcases Nat.lt_or_ge 1 #X with hn | hn
  swap
  · refine ⟨X, Subset.rfl, convexIndependent_of_forall_exists_lt fun y hy => ⟨0, fun x hx hxy =>
      (hxy (card_le_one.1 hn x hx y hy)).elim⟩, ?_⟩
    have h1 : (#X : ℝ) ^ (1 / 3 : ℝ) = #X := by
      interval_cases #X <;> simp
    rw [h1]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _)
  have hne : X.Nonempty := card_pos.1 (by omega)
  -- the smallest distance and the smallest coordinates
  obtain ⟨⟨z, z'⟩, hz, hmin⟩ := X.offDiag.exists_min_image (fun p => dist p.1 p.2) (by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hn
    exact ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩⟩)
  obtain ⟨hzX, hzX', hzz⟩ := mem_offDiag.1 hz
  obtain ⟨p, hp, hpmin⟩ := X.exists_min_image (fun x => x 0) hne
  obtain ⟨q, hq, hqmin⟩ := X.exists_min_image (fun x => x 1) hne
  dsimp only at hzX hzX' hzz hmin
  set δ := dist z z' with hδ
  have hδ0 : 0 < δ := dist_pos.2 hzz
  set n : ℝ := ((#X : ℕ) : ℝ) with hndef
  have hn0 : 0 < n := Nat.cast_pos.2 (by omega)
  set D := c * √n with hDdef
  have hD : 1 ≤ D := by
    have h1 := hX z hzX z' hzX' z hzX z' hzX' hzz
    by_contra! h2
    nlinarith
  have hD0 : 0 < D := by linarith
  have hdist : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D * δ := fun x hx y hy =>
    hX x hx y hy z hzX z' hzX' hzz
  have hcoord (x y : ℝ²) (i : Fin 2) : x i - y i ≤ dist x y := by
    have h1 := EuclideanSpace.norm_eq (x - y)
    rw [dist_eq_norm, h1]
    refine Real.le_sqrt_of_sq_le ?_
    have h2 := single_le_sum (f := fun j => ‖(x - y) j‖ ^ 2) (fun j _ => by positivity)
      (mem_univ i)
    simpa using h2
  -- the normalized set
  let a : ℝ² := !₂[p 0, q 1]
  let φ : ℝ² → ℝ² := fun x => δ⁻¹ • (x - a)
  have hφd (x y : ℝ²) : dist (φ x) (φ y) = dist x y / δ := by
    simp only [φ]
    rw [dist_smul₀, dist_sub_right, norm_inv, Real.norm_of_nonneg hδ0.le, inv_mul_eq_div]
  have hφ : Function.Injective φ := fun x y h => by
    have h1 := hφd x y
    rw [h, dist_self, eq_comm, div_eq_zero_iff] at h1
    exact dist_eq_zero.1 (h1.resolve_right hδ0.ne')
  set g := (D / 20000) ^ (1 / 3 : ℝ) with hgdef
  have hg : 0 < g := by positivity
  have hg3 : 20000 * g ^ 3 = D := by
    rw [hgdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  obtain ⟨Y, hYX, hY, hYcard⟩ := exists_supported_subset (X := X.image φ) (D := D) (g := g)
    (hne.image _) (by
      simp only [mem_image, forall_exists_index, and_imp]
      rintro _ x hx rfl _ y hy rfl hxy
      rw [hφd, one_le_div hδ0]
      exact hmin (x, y) (mem_offDiag.2 ⟨hx, hy, fun h => hxy (congrArg φ h)⟩))
    (by
      simp only [mem_image, forall_exists_index, and_imp]
      rintro _ x hx rfl i
      have h1 : φ x i = (x i - a i) / δ := by
        simp [φ, inv_mul_eq_div]
      rw [h1, div_le_iff₀ hδ0]
      fin_cases i
      · exact ⟨div_nonneg (sub_nonneg.2 (hpmin x hx)) hδ0.le,
          (hcoord x p 0).trans (hdist x hx p hp)⟩
      · exact ⟨div_nonneg (sub_nonneg.2 (hqmin x hx)) hδ0.le,
          (hcoord x q 1).trans (hdist x hx q hq)⟩) hD hg hg3
  obtain ⟨Z, hZX, hZY⟩ := subset_image_iff.1 hYX
  refine ⟨Z, hZX, convexIndependent_of_forall_exists_lt fun y hy => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hY (φ y) (hZY ▸ mem_image_of_mem φ hy)
    refine ⟨f, fun x hx hxy => ?_⟩
    have h1 := hf (φ x) (hZY ▸ mem_image_of_mem φ hx) fun h => hxy (hφ h)
    simp only [φ, map_smul, map_sub, smul_eq_mul] at h1
    have h2 := lt_of_mul_lt_mul_left h1 (by positivity)
    linarith
  · rw [← hZY, card_image_of_injective _ hφ, card_image_of_injective _ hφ] at hYcard
    refine le_trans ?_ hYcard
    have h1 : g ^ 2 = (c / 20000) ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) := by
      rw [hgdef, hDdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn0.le]
      norm_num
    have h2 : D ^ 2 = c ^ 2 * n := by
      rw [hDdef, mul_pow, Real.sq_sqrt hn0.le]
    calc _ ≤ (c / 20000) ^ (2 / 3 : ℝ) / (28 * c ^ 2) * n ^ (1 / 3 : ℝ) := by
          gcongr
          exact min_le_right _ _
      _ = n * g ^ 2 / (28 * D ^ 2) := by
          rw [h1, h2]
          field_simp

end TopComb.ConvexPosition
