module

public import TopComb.BorsukUlam
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Approximate consensus halving by a finite search

F. W. Simmons and F. E. Su, *Consensus-halving via theorems of Borsuk–Ulam and Tucker*, Math. Social
Sci. 45 (2003), 15–25, find approximate consensus halvings with Tucker's lemma: a division of an
object by `n` cuts with a sign for each of the `n + 1` pieces is a point of the crosspolytope, and
the vertices of a fine symmetric triangulation are labeled by a participant who finds one of the two
portions too large. Here the vertices are the integer points `z ∈ ℤ^{n+1}` with `∑ |z i| = M`
(`crossGrid`): the pieces have the lengths `|z i| / M`, and the signs of the `z i` assign them to
the two portions.

* `exists_complementary_crossGrid`, **Tucker's lemma on the grid**: if the points of the grid have
  antipodal labels `±1, …, ±n`, then there are points `z`, `w` with opposite labels and with
  `|z i - w i| ≤ 1` for all `i`.
* `exists_crossGrid_forall_abs_le`: hence, if every participant's excess of the first portion over
  the second one is odd in `z` and changes by at most `2 ε` between such neighbors, then some grid
  point is a consensus halving up to `ε`. The valuations need not be additive.
* `exists_approx_halving`: for `n` functions on `[0, 1]` that vary by at most `ε / (n + 1)` on
  intervals of length `(n + 1) / M`, there is a halving up to `ε` with `n` cuts at multiples of
  `1 / M`.

The proof of the first statement is not constructive. It uses the Borsuk–Ulam theorem for a map
that interpolates the labels.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.FairDivision

open TopComb.Examples

variable {n : ℕ}

/-- The integer points of the crosspolytope of radius `M` in `ℝ^{n+1}`. -/
def crossGrid (n M : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(M : ℤ)) M).filter fun z => ∑ i, |z i| = M

theorem mem_crossGrid {M : ℕ} {z : Fin (n + 1) → ℤ} : z ∈ crossGrid n M ↔ ∑ i, |z i| = M := by
  simp only [crossGrid, mem_filter, Fintype.mem_piFinset, mem_Icc, and_iff_right_iff_imp]
  intro h i
  rw [← abs_le, ← h]
  exact single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem neg_mem_crossGrid {M : ℕ} {z : Fin (n + 1) → ℤ} (h : z ∈ crossGrid n M) :
    -z ∈ crossGrid n M := by
  rw [mem_crossGrid] at h ⊢
  simpa using h

/-- Every point of the crosspolytope of radius `M` has a grid point at distance less than one in
every coordinate. -/
theorem exists_crossGrid_near {M : ℕ} {y : Fin (n + 1) → ℝ} (hy : ∑ i, |y i| = M) :
    ∃ z ∈ crossGrid n M, ∀ i, |y i - z i| < 1 := by
  classical
  let f (i) : ℤ := ⌊|y i|⌋
  have hf0 (i) : 0 ≤ f i := Int.floor_nonneg.2 (abs_nonneg _)
  let P : Finset (Fin (n + 1)) := univ.filter fun i => 0 < Int.fract |y i|
  -- the number of the coordinates that are rounded up
  have hsum : ((M : ℤ) - ∑ i, f i : ℝ) = ∑ i, Int.fract |y i| := by
    push_cast
    rw [← hy, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => rfl
  have h0 : 0 ≤ (M : ℤ) - ∑ i, f i := by
    have : (0 : ℝ) ≤ ((M : ℤ) - ∑ i, f i : ℝ) := by
      rw [hsum]; exact sum_nonneg fun i _ => Int.fract_nonneg _
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
  have hmP : m ≤ P.card := by
    have h1 : (m : ℝ) ≤ P.card := by
      have h2 : (m : ℝ) = ((M : ℤ) - ∑ i, f i : ℝ) := by exact_mod_cast hm.symm
      rw [h2, hsum, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · simpa using (Int.fract_lt_one _).le
      · exact not_lt.1 h
    exact_mod_cast h1
  obtain ⟨S, hSP, hS⟩ := exists_subset_card_eq hmP
  let a (i) : ℤ := f i + if i ∈ S then 1 else 0
  have ha0 (i) : 0 ≤ a i := add_nonneg (hf0 i) (by split_ifs <;> norm_num)
  have hya (i) : |(|y i|) - (a i : ℝ)| < 1 := by
    have h1 : |y i| = f i + Int.fract |y i| := (Int.floor_add_fract _).symm
    have h2 := Int.fract_nonneg |y i|
    have h3 := Int.fract_lt_one |y i|
    rw [abs_lt]
    simp only [a]
    split_ifs with h
    · have h4 := (mem_filter.1 (hSP h)).2
      push_cast
      constructor <;> linarith
    · push_cast
      constructor <;> linarith
  refine ⟨fun i => if 0 ≤ y i then a i else -a i, mem_crossGrid.2 ?_, fun i => ?_⟩
  · have h1 : ∀ i, |if 0 ≤ y i then a i else -a i| = a i := fun i => by
      split_ifs
      · exact abs_of_nonneg (ha0 i)
      · rw [abs_neg]; exact abs_of_nonneg (ha0 i)
    rw [sum_congr rfl fun i _ => h1 i]
    simp only [a, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, hS]
    simp only [nsmul_eq_mul, mul_one]
    omega
  · have h1 := hya i
    beta_reduce
    split_ifs with h
    · rwa [abs_of_nonneg h] at h1
    · rw [abs_of_neg (not_le.1 h)] at h1
      rw [← abs_neg]
      convert h1 using 2
      push_cast
      ring

/-- **Tucker's lemma on the grid of the crosspolytope.** Let `M ≥ 1`, and let every integer point
`z` with `∑ i, |z i| = M` have a label `(j, s)` with `j < n` and a sign `s = ±1` such that `-z` has
the label `(j, -s)`. Then there are two such points with labels `(j, s)` and `(j, -s)` whose
coordinates differ by at most one. -/
theorem exists_complementary_crossGrid {M : ℕ} (hM : 0 < M)
    (lab : (Fin (n + 1) → ℤ) → Fin n × ℤˣ)
    (hlab : ∀ z ∈ crossGrid n M, lab (-z) = ((lab z).1, -(lab z).2)) :
    ∃ z ∈ crossGrid n M, ∃ w ∈ crossGrid n M, (∀ i, |z i - w i| ≤ 1) ∧
      (lab w).1 = (lab z).1 ∧ (lab w).2 = -(lab z).2 := by
  classical
  by_contra! hno
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  -- the radial projection of the sphere to the crosspolytope
  let N (x : Sphere n) : ℝ := ∑ i, |x.val i|
  have hcoord (i) : Continuous fun x : Sphere n => x.val i :=
    (PiLp.continuous_apply _ _ i).comp continuous_subtype_val
  have hN : Continuous N := continuous_finsetSum _ fun i _ => (hcoord i).abs
  have hN0 (x) : 0 < N x := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => abs_nonneg _) fun h => ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h.symm
    have h2 : x.val = 0 := PiLp.ext fun i => abs_eq_zero.1 (h1 i (mem_univ i))
    exact Metric.ne_of_mem_sphere x.property one_ne_zero h2
  let p (x : Sphere n) (i : Fin (n + 1)) : ℝ := M * x.val i / N x
  have hp : Continuous p :=
    continuous_pi fun i => (continuous_const.mul (hcoord i)).div hN fun x => (hN0 x).ne'
  have hpsum (x) : ∑ i, |p x i| = M := by
    simp only [p, abs_div, abs_mul, abs_of_pos hM0, abs_of_pos (hN0 x)]
    rw [← sum_div, ← mul_sum]
    exact mul_div_cancel_right₀ _ (hN0 x).ne'
  have hpneg (x) : p (-x) = -p x := by
    funext i
    simp [p, N, neg_div]
  -- weights of the grid points
  let φ (y : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℤ) : ℝ := max 0 (1 - ‖y - fun i => (z i : ℝ)‖)
  have hφ0 (y z) : 0 ≤ φ y z := le_max_left _ _
  have hφpos {y z} : 0 < φ y z ↔ ∀ i, |y i - z i| < 1 := by
    simp only [φ, lt_max_iff, lt_irrefl, false_or, sub_pos]
    rw [pi_norm_lt_iff zero_lt_one]
    rfl
  have hφneg (y z) : φ (-y) (-z) = φ y z := by
    simp only [φ]
    congr 2
    rw [← norm_neg]
    congr 1
    funext i
    simp
    ring
  let F (x : Sphere n) (j : Fin n) : ℝ :=
    ∑ z ∈ crossGrid n M, φ (p x) z * if (lab z).1 = j then (((lab z).2 : ℤ) : ℝ) else 0
  have hF : Continuous F := by
    refine continuous_pi fun j => continuous_finsetSum _ fun z _ => ?_
    exact (continuous_const.max (continuous_const.sub (hp.sub continuous_const).norm)).mul
      continuous_const
  have hodd (x) : F (-x) = -F x := by
    funext j
    simp only [F, Pi.neg_apply, hpneg]
    rw [← sum_neg_distrib]
    refine sum_nbij' (fun z => -z) (fun z => -z) (fun z hz => neg_mem_crossGrid hz)
      (fun z hz => neg_mem_crossGrid hz) (fun z _ => neg_neg z) (fun z _ => neg_neg z)
      fun z hz => ?_
    have h1 : φ (-p x) z = φ (p x) (-z) := by rw [← hφneg, neg_neg]
    rw [h1, hlab z hz]
    split_ifs <;> simp
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd le_rfl hF hodd
  obtain ⟨z₀, hz₀, hnear⟩ := exists_crossGrid_near (hpsum x)
  -- near `p x` all labels with the index of `z₀` have the sign of `z₀`
  have hsign (z) (hz : z ∈ crossGrid n M) (hpos : 0 < φ (p x) z) (hj : (lab z).1 = (lab z₀).1) :
      (lab z).2 = (lab z₀).2 := by
    have h1 : ∀ i, |z₀ i - z i| ≤ 1 := fun i => by
      have h2 := hnear i
      have h3 := hφpos.1 hpos i
      have h4 : |((z₀ i - z i : ℤ) : ℝ)| < 2 := by
        push_cast
        calc |(z₀ i : ℝ) - z i| = |((p x i) - z i) - (p x i - z₀ i)| := by congr 1; ring
          _ ≤ |p x i - z i| + |p x i - z₀ i| := abs_sub _ _
          _ < 2 := by linarith
      have h5 : |z₀ i - z i| < 2 := by exact_mod_cast h4
      omega
    have h2 := hno z₀ hz₀ z hz h1 hj
    rcases Int.units_eq_one_or (lab z).2 with h3 | h3 <;>
      rcases Int.units_eq_one_or (lab z₀).2 with h4 | h4 <;> simp_all
  have h1 : (((lab z₀).2 : ℤ) : ℝ) * F x (lab z₀).1 =
      ∑ z ∈ crossGrid n M, φ (p x) z * if (lab z).1 = (lab z₀).1 then 1 else 0 := by
    simp only [F]
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    split_ifs with h
    · rcases (hφ0 (p x) z).eq_or_lt with h2 | h2
      · simp [← h2]
      · rw [hsign z hz h2 h]
        have h3 : (((lab z₀).2 : ℤ) : ℝ) * ((lab z₀).2 : ℤ) = 1 := by
          exact_mod_cast Int.units_coe_mul_self _
        rw [mul_left_comm, h3]
    · simp
  rw [hx, Pi.zero_apply, mul_zero] at h1
  have h2 : 0 < φ (p x) z₀ * if (lab z₀).1 = (lab z₀).1 then (1 : ℝ) else 0 := by
    simpa using hφpos.2 hnear
  have h3 := single_le_sum (f := fun z => φ (p x) z * if (lab z).1 = (lab z₀).1 then (1 : ℝ) else 0)
    (fun z _ => mul_nonneg (hφ0 _ _) (by split_ifs <;> norm_num)) hz₀
  exact absurd h1 (h2.trans_le h3).ne

/-- **Approximate consensus halving on the grid.** Let `D z j` be the excess of the value of the
first portion over that of the second one for participant `j`, if the object is divided according to
`z`. If `D` is odd in `z` and changes by at most `2 ε` between grid points whose coordinates differ
by at most one, then for some grid point all excesses are at most `ε` in absolute value. -/
theorem exists_crossGrid_forall_abs_le {M : ℕ} (hM : 0 < M) (D : (Fin (n + 1) → ℤ) → Fin n → ℝ)
    (hD : ∀ z ∈ crossGrid n M, D (-z) = -D z) {ε : ℝ}
    (hε : ∀ z ∈ crossGrid n M, ∀ w ∈ crossGrid n M, (∀ i, |z i - w i| ≤ 1) →
      ∀ j, |D z j - D w j| ≤ 2 * ε) :
    ∃ z ∈ crossGrid n M, ∀ j, |D z j| ≤ ε := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨Pi.single 0 M, mem_crossGrid.2 (by simp [Fin.sum_univ_succ, Pi.single_apply]),
      fun j => hn.elim j⟩
  by_contra! hno
  choose! j hj using hno
  -- a common choice for `z` and `-z`
  let S (z) : Finset (Fin n) := univ.filter fun j => ε < |D z j|
  let J (z) : Fin n := if h : (S z).Nonempty then (S z).min' h else Classical.arbitrary _
  have hS (z) (hz : z ∈ crossGrid n M) : (S z).Nonempty := ⟨j z, mem_filter.2 ⟨mem_univ _, hj z hz⟩⟩
  have hJ (z) (hz : z ∈ crossGrid n M) : ε < |D z (J z)| := by
    have h : J z = (S z).min' (hS z hz) := dite_eq_left (hS z hz)
    rw [h]
    exact (mem_filter.1 ((S z).min'_mem _)).2
  have hJneg (z) (hz : z ∈ crossGrid n M) : J (-z) = J z := by
    have h : S (-z) = S z := by
      ext i
      simp [S, hD z hz]
    simp only [J, h]
  obtain ⟨z, hz, w, hw, hzw, h1, h2⟩ := exists_complementary_crossGrid hM
    (fun z => (J z, if 0 < D z (J z) then 1 else -1)) fun z hz => by
      have h0 : 0 ≤ ε := by
        have := hε z hz z hz (by simp) (J z)
        simp only [sub_self, abs_zero] at this
        linarith
      have h3 : D z (J z) ≠ 0 := fun h => by
        have := hJ z hz
        rw [h, abs_zero] at this
        exact absurd h0 (not_le.2 this)
      simp only [hJneg z hz, hD z hz, Pi.neg_apply, Left.neg_pos_iff]
      rcases lt_or_gt_of_ne h3 with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
  have h3 := hJ z hz
  have h4 := hJ w hw
  have h5 := hε z hz w hw hzw (J z)
  simp only at h1 h2
  rw [h1] at h4 h2
  rw [abs_le] at h5
  by_cases h6 : 0 < D z (J z) <;> by_cases h7 : 0 < D w (J z)
  · simp [h6, h7] at h2
  · rw [abs_of_pos h6] at h3
    rw [abs_of_nonpos (not_lt.1 h7)] at h4
    linarith [h5.2]
  · rw [abs_of_nonpos (not_lt.1 h6)] at h3
    rw [abs_of_pos h7] at h4
    linarith [h5.1]
  · simp [h6, h7] at h2

/-- The cut `∑_{q < p} |z q| / M` before piece `p`. -/
def gridCut (M : ℕ) (z : Fin (n + 1) → ℤ) (p : Fin (n + 2)) : ℝ :=
  ((Fin.partialSum fun q => |z q|) p : ℤ) / M

theorem gridCut_mem_Icc {M : ℕ} (hM : 0 < M) {z : Fin (n + 1) → ℤ} (hz : z ∈ crossGrid n M)
    (p : Fin (n + 2)) : gridCut M z p ∈ Set.Icc (0 : ℝ) 1 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hmono : Monotone (Fin.partialSum fun q => |z q|) :=
    Fin.monotone_iff_le_succ.2 fun i => by
      rw [Fin.partialSum_succ]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have h0 : 0 ≤ Fin.partialSum (fun q => |z q|) p := by
    simpa using hmono (Fin.zero_le p)
  have h1 : Fin.partialSum (fun q => |z q|) p ≤ M := by
    refine (hmono (Fin.le_last p)).trans_eq ?_
    rw [← mem_crossGrid.1 hz, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
      List.sum_ofFn]
  exact ⟨div_nonneg (by exact_mod_cast h0) hM0.le, (div_le_one hM0).2 (by exact_mod_cast h1)⟩

/-- **Approximate consensus halving with cuts at multiples of `1 / M`** (after F. W. Simmons and F.
E. Su (2003)). Let `f j` be functions on `[0, 1]`, for instance the cumulative functions of the
measures of `n` participants, that change by at most `ε / (n + 1)` on intervals of length at most
`(n + 1) / M`. Then some grid point `z` gives a division by the cuts `∑_{q < p} |z q| / M` such that
for every participant the increments of `f j` on the pieces with `z p > 0` and on those with
`z p < 0` have sums that differ by at most `ε`. The grid is finite, so such a division is found by a
search. -/
theorem exists_approx_halving {M : ℕ} (hM : 0 < M) (f : Fin n → ℝ → ℝ) {ε : ℝ}
    (hf : ∀ j, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ (n + 1) / M →
      |f j u - f j v| ≤ ε / (n + 1)) :
    ∃ z ∈ crossGrid n M, ∀ j, |∑ p : Fin (n + 1), ((SignType.sign (z p) : ℤ) : ℝ) *
      (f j (gridCut M z p.succ) - f j (gridCut M z p.castSucc))| ≤ ε := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  refine exists_crossGrid_forall_abs_le hM (fun z j => ∑ p : Fin (n + 1),
    ((SignType.sign (z p) : ℤ) : ℝ) *
      (f j (gridCut M z p.succ) - f j (gridCut M z p.castSucc))) (fun z _ => ?_) ?_
  · funext j
    have h1 : gridCut M (-z) = gridCut M z := by
      funext p
      simp [gridCut]
    simp only [h1, Pi.neg_apply]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Left.sign_neg]
    simp
  intro z hz w hw hzw j
  -- the cuts of neighbors are close
  have hcut (p : Fin (n + 2)) : |gridCut M z p - gridCut M w p| ≤ (n + 1) / M := by
    have h1 : ∀ p : Fin (n + 2), |Fin.partialSum (fun q => |z q|) p -
        Fin.partialSum (fun q => |w q|) p| ≤ p.val := by
      intro p
      induction p using Fin.induction with
      | zero => simp
      | succ i ih =>
        rw [Fin.partialSum_succ, Fin.partialSum_succ, add_sub_add_comm]
        refine (abs_add_le _ _).trans ?_
        have := (abs_abs_sub_abs_le (z i) (w i)).trans (hzw i)
        simp only [Fin.val_castSucc] at ih
        rw [Fin.val_succ]
        push_cast
        linarith
    unfold gridCut
    rw [← sub_div, abs_div, abs_of_pos hM0]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    have h2 := h1 p
    have h3 : (p.val : ℤ) ≤ n + 1 := by have := p.isLt; omega
    exact_mod_cast h2.trans h3
  have hz01 := gridCut_mem_Icc hM hz
  have hw01 := gridCut_mem_Icc hM hw
  -- a piece of length at most one unit has a small increment
  have hshort {z : Fin (n + 1) → ℤ} (hz : z ∈ crossGrid n M) (p : Fin (n + 1)) (h : |z p| ≤ 1) :
      |f j (gridCut M z p.succ) - f j (gridCut M z p.castSucc)| ≤ ε / (n + 1) := by
    refine hf j _ (gridCut_mem_Icc hM hz _) _ (gridCut_mem_Icc hM hz _) ?_
    unfold gridCut
    rw [Fin.partialSum_succ, ← sub_div, abs_div, abs_of_pos hM0]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    push_cast
    rw [add_sub_cancel_left, abs_abs]
    have h1 : |(z p : ℝ)| ≤ 1 := by exact_mod_cast h
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hterm (p : Fin (n + 1)) : |((SignType.sign (z p) : ℤ) : ℝ) *
      (f j (gridCut M z p.succ) - f j (gridCut M z p.castSucc)) - ((SignType.sign (w p) : ℤ) : ℝ) *
      (f j (gridCut M w p.succ) - f j (gridCut M w p.castSucc))| ≤ 2 * (ε / (n + 1)) := by
    have hs (a : ℤ) : |((SignType.sign a : ℤ) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy a 0 with h | h | h <;> simp [h]
    have hzwp := abs_le.1 (hzw p)
    by_cases heq : SignType.sign (z p) = SignType.sign (w p)
    · rw [heq, ← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans ?_
      have h1 := hf j _ (hz01 p.succ) _ (hw01 p.succ) (hcut _)
      have h2 := hf j _ (hz01 p.castSucc) _ (hw01 p.castSucc) (hcut _)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · -- the signs differ, so both pieces have at most one unit
      have h1 : |z p| ≤ 1 ∧ |w p| ≤ 1 := by
        rw [abs_le, abs_le]
        rcases lt_trichotomy (z p) 0 with h | h | h <;>
          rcases lt_trichotomy (w p) 0 with h' | h' | h' <;>
          first
          | (exfalso; apply heq; simp [h, h']; done)
          | omega
      have h2 := hshort hz p h1.1
      have h3 := hshort hw p h1.2
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h4 := mul_le_of_le_one_left (abs_nonneg
        (f j (gridCut M z p.succ) - f j (gridCut M z p.castSucc))) (hs (z p))
      have h5 := mul_le_of_le_one_left (abs_nonneg
        (f j (gridCut M w p.succ) - f j (gridCut M w p.castSucc))) (hs (w p))
      linarith
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => hterm p).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end TopComb.FairDivision
