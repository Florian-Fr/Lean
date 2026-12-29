module

public import TopComb.BlockPartitions.Finite
public import TopComb.FairDivision.Surjectivity
public import Mathlib.Topology.Order.Lattice

/-!
# Block partitions for functions of blocks that change by at most one

Let `s` be a nonnegative function of the blocks of a finite sequence that is zero for empty blocks
and changes by at most one if an element is added to a block or removed from it. The function need
not be monotone. For every `k ≥ 1` there is a partition of the sequence into `k` blocks for which
the values of `s` differ by at most two (`exists_isBlockPartition_forall_abs_sub_le_two`). This is
Theorem 4.2 of I. Bárány, V. S. Grinberg, *Block Partitions of Sequences*, arXiv:1308.2452. An
example is the norm of the sum of the elements, for vectors of norm at most one
(`exists_abs_norm_blockSum_sub_le_two`).

## Proof

The function `s` extends to a nonnegative function of the intervals `[x, y)` with real end points
`0 ≤ x ≤ y ≤ n` that is zero for `x = y` and nonexpanding for the `ℓ_1` distance of the pairs of end
points (`exists_nonexpanding_extension`). The partitions of `[0, n)` into `k` intervals are
parametrized by a simplex. The values on the `k` intervals define a map to `ℝ^k` for which
coordinate `i` is zero if interval `i` is empty, and the surjectivity of maps of the simplex that
preserve the faces (`FairDivision.simplex_surjective`, Lemma 4.3 of the paper) gives a partition for
which all values are equal (`exists_forall_eq_of_eq_zero`). Then the cut points are rounded to
integers.
-/

@[expose] public section

open Finset

namespace TopComb.BlockPartitions

/-- Conditions (i) and (iii) in Section 4 of arXiv:1308.2452 for a function `s` of the blocks of a
sequence of `n` elements. The value of the block of the elements `m` with `i ≤ m < j` is `s i j`. It
is zero for empty blocks, nonnegative, and changes by at most one if an element is added at one of
the ends. -/
structure IsNonexpandingSize (n : ℕ) (s : ℕ → ℕ → ℝ) : Prop where
  self : ∀ i ≤ n, s i i = 0
  nonneg : ∀ i j, i ≤ j → j ≤ n → 0 ≤ s i j
  abs_right : ∀ i j, i ≤ j → j < n → |s i (j + 1) - s i j| ≤ 1
  abs_left : ∀ i j, i < j → j ≤ n → |s i j - s (i + 1) j| ≤ 1

/-- Conditions (i) and (ii) imply conditions (i) and (iii). -/
theorem IsMonotoneSize.isNonexpandingSize {n : ℕ} {s : ℕ → ℕ → ℝ} (hs : IsMonotoneSize n s) :
    IsNonexpandingSize n s where
  self := hs.self
  nonneg := hs.nonneg
  abs_right i j hij hj := by
    have h1 := hs.le_right i j hij hj
    have h2 := hs.right_le i j hij hj
    exact abs_le.2 ⟨by linarith, by linarith⟩
  abs_left i j hij hj := by
    have h1 := hs.le_left i j hij hj
    have h2 := hs.left_le i j hij hj
    exact abs_le.2 ⟨by linarith, by linarith⟩

namespace IsNonexpandingSize

variable {n : ℕ} {s : ℕ → ℕ → ℝ}

theorem abs_sub_right_le (hs : IsNonexpandingSize n s) {i j j' : ℕ} (hij : i ≤ j) (hj : j ≤ j')
    (hn : j' ≤ n) : |s i j' - s i j| ≤ j' - j := by
  induction j', hj using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have h1 := ih (by omega)
    have h2 := hs.abs_right i l (by omega) (by omega)
    rw [abs_le] at *
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_sub_left_le (hs : IsNonexpandingSize n s) {i i' j : ℕ} (hi : i ≤ i') (hij : i' ≤ j)
    (hn : j ≤ n) : |s i j - s i' j| ≤ i' - i := by
  induction i', hi using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have h1 := ih (by omega)
    have h2 := hs.abs_left l j (by omega) hn
    rw [abs_le] at *
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The function `s` is nonexpanding for the `ℓ_1` distance of the pairs of end points. -/
theorem abs_sub_le (hs : IsNonexpandingSize n s) {i j i' j' : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    (hij' : i' ≤ j') (hj' : j' ≤ n) :
    |s i j - s i' j'| ≤ |(i : ℝ) - i'| + |(j : ℝ) - j'| := by
  -- compare both blocks with the block from the smaller left end to the larger right end
  wlog hjj : j ≤ j' generalizing i j i' j'
  · have := this hij' hj' hij hj (by omega)
    rwa [abs_sub_comm (s i j), abs_sub_comm (i : ℝ), abs_sub_comm (j : ℝ)]
  have hjr : (j : ℝ) ≤ j' := by exact_mod_cast hjj
  have h1 := hs.abs_sub_right_le hij hjj hj'
  have h2 : |s i j' - s i' j'| ≤ |(i : ℝ) - i'| := by
    rcases le_total i i' with h | h
    · have hr : (i : ℝ) ≤ i' := by exact_mod_cast h
      rw [abs_sub_comm (i : ℝ), abs_of_nonneg (sub_nonneg.2 hr)]
      exact hs.abs_sub_left_le h hij' hj'
    · have hr : (i' : ℝ) ≤ i := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr)]
      exact hs.abs_sub_left_le h (hij.trans hjj) hj'
  rw [abs_sub_comm (j : ℝ), abs_of_nonneg (sub_nonneg.2 hjr)]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The function `s` extends to the intervals with real end points: there is a function `S` of pairs
of real numbers that is nonnegative and zero on the diagonal, agrees with `s`, and is nonexpanding
for the `ℓ_1` distance. -/
theorem exists_nonexpanding_extension (hs : IsNonexpandingSize n s) :
    ∃ S : ℝ → ℝ → ℝ, (∀ x, S x x = 0) ∧ (∀ x y, x ≤ y → 0 ≤ S x y) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ n → S i j = s i j) ∧
      ∀ x y x' y', |S x y - S x' y'| ≤ |x - x'| + |y - y'| := by
  let P : Finset (ℕ × ℕ) := {p ∈ range (n + 1) ×ˢ range (n + 1) | p.1 ≤ p.2}
  have hP : ∀ {p}, p ∈ P ↔ p.1 ≤ p.2 ∧ p.2 ≤ n := fun {p} => by
    simp only [P, mem_filter, mem_product, mem_range]
    omega
  have hne : P.Nonempty := ⟨(0, 0), hP.2 (by simp)⟩
  let F : ℝ → ℝ → ℕ × ℕ → ℝ := fun x y p => s p.1 p.2 + (|x - p.1| + |y - p.2|)
  let S : ℝ → ℝ → ℝ := fun x y => min (y - x) (P.inf' hne (F x y))
  have hle : ∀ x y x' y', S x y ≤ S x' y' + (|x - x'| + |y - y'|) := by
    intro x y x' y'
    rw [← min_add_add_right]
    refine le_min (min_le_of_left_le ?_) (min_le_of_right_le ?_)
    · linarith [neg_abs_le (x - x'), le_abs_self (y - y')]
    · obtain ⟨p, hp, hpe⟩ := exists_mem_eq_inf' hne (F x' y')
      rw [hpe]
      refine (inf'_le _ hp).trans ?_
      have h1 := _root_.abs_sub_le x x' p.1
      have h2 := _root_.abs_sub_le y y' p.2
      simp only [F]
      linarith
  have hF : ∀ x y, ∀ p ∈ P, 0 ≤ F x y p := fun x y p hp =>
    add_nonneg (hs.nonneg _ _ (hP.1 hp).1 (hP.1 hp).2) (by positivity)
  refine ⟨S, fun x => ?_, fun x y hxy => ?_, fun i j hij hj => ?_, fun x y x' y' => ?_⟩
  · simp only [S, sub_self]
    exact min_eq_left (le_inf' _ _ (hF x x))
  · exact le_min (sub_nonneg.2 hxy) (le_inf' _ _ (hF x y))
  · have hmem : (i, j) ∈ P := hP.2 ⟨hij, hj⟩
    have h1 : P.inf' hne (F i j) = s i j := by
      refine le_antisymm ((inf'_le _ hmem).trans_eq (by simp [F])) (le_inf' _ _ fun p hp => ?_)
      have := hs.abs_sub_le hij hj (hP.1 hp).1 (hP.1 hp).2
      simp only [F]
      linarith [le_abs_self (s i j - s p.1 p.2)]
    have h2 := (abs_le.1 (hs.abs_sub_right_le le_rfl hij hj)).2
    rw [hs.self i (hij.trans hj), sub_zero] at h2
    simp only [S, h1]
    exact min_eq_right h2
  · refine abs_sub_le_iff.2 ⟨by linarith [hle x y x' y'], ?_⟩
    have := hle x' y' x y
    rw [abs_sub_comm x', abs_sub_comm y'] at this
    linarith

end IsNonexpandingSize

/-- A continuous map from the simplex to the nonnegative vectors such that coordinate `i` of the
image is zero if coordinate `i` of the point is zero takes a value with equal coordinates. -/
theorem exists_forall_eq_of_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] {F : (ι → ℝ) → ι → ℝ}
    (hF : ContinuousOn F (simplex ι)) (hnn : ∀ x ∈ simplex ι, ∀ i, 0 ≤ F x i)
    (h0 : ∀ x ∈ simplex ι, ∀ i, x i = 0 → F x i = 0) :
    ∃ x ∈ simplex ι, ∃ t, ∀ i, F x i = t := by
  by_cases hz : ∃ x ∈ simplex ι, ∑ i, F x i = 0
  · obtain ⟨x, hx, hsum⟩ := hz
    exact ⟨x, hx, 0, fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => hnn x hx i).1 hsum i (mem_univ i)⟩
  push Not at hz
  have hcoord : ∀ i, ContinuousOn (fun x => F x i) (simplex ι) := fun i =>
    (continuous_apply i).comp_continuousOn hF
  obtain ⟨x, hx, hxe⟩ := FairDivision.simplex_surjective
    (f := fun x i => F x i / ∑ j, F x j)
    (continuousOn_pi.2 fun i => (hcoord i).div (continuousOn_finsetSum _ fun j _ => hcoord j) hz)
    (fun x hx => ⟨fun i => div_nonneg (hnn x hx i) (sum_nonneg fun j _ => hnn x hx j), by
      rw [← sum_div]
      exact div_self (hz x hx)⟩)
    (fun x hx i hi => by simp [h0 x hx i hi]) (FairDivision.barycenter_mem (ι := ι))
  refine ⟨x, hx, (Fintype.card ι : ℝ)⁻¹ * ∑ j, F x j, fun i => ?_⟩
  exact (div_eq_iff (hz x hx)).1 (congrFun hxe i)

/-- For a function `s` as in Theorem 4.2 of arXiv:1308.2452 there are a partition into `k` blocks
and a number `t` such that all values of `s` on the blocks have distance at most one from `t`. -/
theorem exists_isBlockPartition_forall_abs_sub_le {n k : ℕ} (hk : 0 < k) {s : ℕ → ℕ → ℝ}
    (hs : IsNonexpandingSize n s) : ∃ c, IsBlockPartition n k c ∧
      ∃ t : ℝ, ∀ i < k, |s (c i) (c (i + 1)) - t| ≤ 1 := by
  obtain ⟨S, hS0, hSnn, hSs, hSl⟩ := hs.exists_nonexpanding_extension
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- the cut points of the partition of `[0, n)` with interval lengths `n x_0, …, n x_{k-1}`
  let X : (Fin k → ℝ) → ℕ → ℝ := fun x i => n * ∑ j ∈ univ.filter fun j : Fin k => j.1 < i, x j
  have hXs : ∀ x (i : Fin k), X x (i + 1) = X x i + n * x i := fun x i => by
    have h : (univ.filter fun j : Fin k => j.1 < i.1 + 1) =
        insert i (univ.filter fun j : Fin k => j.1 < i.1) := by
      ext j
      simp only [mem_filter_univ, mem_insert, Fin.ext_iff]
      omega
    simp only [X]
    rw [h, sum_insert (by simp)]
    ring
  have hX0 : ∀ x, X x 0 = 0 := fun x => by simp [X]
  have hXk : ∀ x ∈ simplex (Fin k), X x k = n := fun x hx => by
    simp only [X, Fin.is_lt, filter_true]
    rw [hx.2, mul_one]
  have hXcont : ∀ i, Continuous fun x => X x i := fun i => by
    simp only [X]
    fun_prop
  have hScont : Continuous fun p : ℝ × ℝ => S p.1 p.2 := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
    have h1 : |p.1 - q.1| ≤ dist p q := le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h2 : |p.2 - q.2| ≤ dist p q := le_max_right (dist p.1 q.1) (dist p.2 q.2)
    rw [Real.dist_eq]
    push_cast
    linarith [hSl p.1 p.2 q.1 q.2]
  obtain ⟨x, hx, t, ht⟩ := exists_forall_eq_of_eq_zero (ι := Fin k)
    (F := fun x i => S (X x i) (X x (i + 1)))
    (continuous_pi fun i : Fin k => hScont.comp ((hXcont i).prodMk (hXcont (i + 1)))).continuousOn
    (fun x hx i => hSnn _ _ (by
      rw [hXs]
      exact le_add_of_nonneg_right (mul_nonneg n.cast_nonneg (hx.1 i))))
    (fun x _ i hi => by simp only [hXs, hi, mul_zero, add_zero, hS0])
  -- round the cut points to integers
  let c : ℕ → ℕ := fun i => ⌊X x i + 1 / 2⌋₊
  have hXnn : ∀ i, 0 ≤ X x i := fun i => mul_nonneg n.cast_nonneg (sum_nonneg fun j _ => hx.1 j)
  have hcX : ∀ i, |(c i : ℝ) - X x i| ≤ 1 / 2 := fun i => by
    have h1 := Nat.floor_le (by linarith [hXnn i] : 0 ≤ X x i + 1 / 2)
    have h2 := Nat.lt_floor_add_one (X x i + 1 / 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc : IsBlockPartition n k c := by
    refine ⟨?_, ?_, fun i hi => Nat.floor_mono ?_⟩
    · simp only [c, hX0, zero_add]
      norm_num
    · simp only [c, hXk x hx]
      exact (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
    · have := hXs x ⟨i, hi⟩
      have := mul_nonneg n.cast_nonneg (hx.1 ⟨i, hi⟩)
      simp only at *
      linarith
  refine ⟨c, hc, t, fun i hi => ?_⟩
  rw [← ht ⟨i, hi⟩, ← hSs _ _ (hc.le_succ i hi) (hc.le hi)]
  exact (hSl _ _ _ _).trans (by linarith [hcX i, hcX (i + 1)])

/-- Theorem 4.2 of arXiv:1308.2452. Let `s` be a function of the blocks of a sequence of `n`
elements that is zero for empty blocks, nonnegative, and changes by at most one if an element is
added or removed. Then for every `k ≥ 1` there is a partition into `k` blocks for which the values
of `s` differ by at most two. -/
theorem exists_isBlockPartition_forall_abs_sub_le_two {n k : ℕ} (hk : 0 < k) {s : ℕ → ℕ → ℝ}
    (hs : IsNonexpandingSize n s) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, |s (c i) (c (i + 1)) - s (c j) (c (j + 1))| ≤ 2 := by
  obtain ⟨c, hc, t, ht⟩ := exists_isBlockPartition_forall_abs_sub_le hk hs
  refine ⟨c, hc, fun i hi j hj => ?_⟩
  have h1 := abs_le.1 (ht i hi)
  have h2 := abs_le.1 (ht j hj)
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Vectors `a 0, …, a (n - 1)` of norm at most one in an arbitrary normed space have, for `k ≥ 1`,
a partition into `k` blocks such that the norms of the sums of the blocks differ by at most two. -/
theorem exists_abs_norm_blockSum_sub_le_two {E : Type*} [SeminormedAddCommGroup E] {n k : ℕ}
    (hk : 0 < k) {a : ℕ → E} (ha : ∀ m < n, ‖a m‖ ≤ 1) : ∃ c, IsBlockPartition n k c ∧
      ∀ i < k, ∀ j < k, |‖blockSum a c i‖ - ‖blockSum a c j‖| ≤ 2 := by
  have hs : IsNonexpandingSize n fun p q => ‖∑ m ∈ Ico p q, a m‖ :=
    { self := by simp
      nonneg := fun i j _ _ => norm_nonneg _
      abs_right := fun i j hij hj => (abs_norm_sub_norm_le _ _).trans (by
        simpa [sum_Ico_succ_top hij] using ha j hj)
      abs_left := fun i j hij hj => (abs_norm_sub_norm_le _ _).trans (by
        simpa [sum_eq_sum_Ico_succ_bot hij] using ha i (by omega)) }
  exact exists_isBlockPartition_forall_abs_sub_le_two hk hs

end TopComb.BlockPartitions
