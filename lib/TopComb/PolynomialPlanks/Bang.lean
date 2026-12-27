module

public import TopComb.PolynomialPlanks.Ball

@[expose] public section

/-!
# Bang's plank theorem for the ball

A plank of width `w` is a set `{x | |⟪v, x⟫ - c| ≤ w / 2}` with a unit vector `v`, that is, the
closed `w / 2`-neighbourhood of an affine hyperplane.

* `two_mul_le_sum_width_of_closedBall_subset`: if finitely many planks cover a ball of radius `R` in
  a finite-dimensional real inner product space, then the sum of their widths is at least the
  diameter `2 * R`.
* `two_mul_le_tsum_width_of_closedBall_subset`: the same statement for countable families.
* `two_le_sum_width_of_closedBall_subset`: the statement for finite families and the unit ball in
  `ℝ^d`.

This is a theorem of T. Bang, *A solution of the "plank problem"*, Proc. Amer. Math. Soc. 2 (1951),
990–993, in the case of a ball. The proof here follows the remark after Corollary 1.15 of
A. Glazyrin, R. Karasev and A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*,
Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382: a plank is replaced by
several parallel hyperplanes, and a point of the ball at distance at least `1 / n` from `n`
hyperplanes is found with polynomials. If the sum of the widths `w_k` is less than `2`, then for
large `n` it suffices to take `⌊n w_k / 2⌋ + 1` hyperplanes in the plank of width `w_k`.
-/

noncomputable section

open MvPolynomial

namespace TopComb.PolynomialPlanks

/-- A number in `[0, 2 a h]` has distance at most `h` from one of the numbers `(2j + 1) h`,
`j < a`. -/
private lemma exists_abs_sub_le (h : ℝ) :
    ∀ (a : ℕ) (t : ℝ), 1 ≤ a → 0 ≤ t → t ≤ 2 * a * h → ∃ j < a, |t - (2 * j + 1) * h| ≤ h := by
  intro a
  induction a with
  | zero => intro t ha; omega
  | succ a ih =>
    intro t _ ht0 ht
    push_cast at ht
    by_cases hta : 1 ≤ a ∧ t ≤ 2 * a * h
    · obtain ⟨j, hj, hjt⟩ := ih t hta.1 ht0 hta.2
      exact ⟨j, by omega, hjt⟩
    · refine ⟨a, by omega, abs_le.2 ⟨?_, by linarith⟩⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul]
        linarith
      · have : 2 * a * h < t := by
          by_contra! h'
          exact hta ⟨ha, h'⟩
        linarith

/-- The case of the unit ball in Euclidean coordinate space. -/
private lemma two_le_sum_width {ι κ : Type*} [Fintype ι] [Fintype κ] (v : κ → EuclideanSpace ℝ ι)
    (c w : κ → ℝ) (hv : ∀ k, ‖v k‖ = 1) (hw : ∀ k, 0 ≤ w k)
    (hcov : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → ∃ k, |inner ℝ (v k) x - c k| ≤ w k / 2) :
    2 ≤ ∑ k, w k := by
  by_contra! hlt
  -- The number `n` of hyperplanes.
  obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card κ : ℝ) / (1 - (∑ k, w k) / 2))
  have hpos : 0 < 1 - (∑ k, w k) / 2 := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  rw [div_lt_iff₀ hpos] at hn
  set a : κ → ℕ := fun k => ⌊n * w k / 2⌋₊ + 1 with ha
  have hak (k : κ) : (0 : ℝ) < a k := by simp only [ha]; positivity
  have hsum : ∑ k, a k ≤ n := by
    have h1 : ((∑ k, a k : ℕ) : ℝ) ≤ n * ((∑ k, w k) / 2) + Fintype.card κ := by
      rw [Nat.cast_sum]
      calc ∑ k, (a k : ℝ) ≤ ∑ k, (n * w k / 2 + 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [ha, Nat.cast_add, Nat.cast_one]
            gcongr
            exact Nat.floor_le (div_nonneg (mul_nonneg hn0.le (hw k)) two_pos.le)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
            simp [mul_div_assoc]
    have h2 : ((∑ k, a k : ℕ) : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  -- The half distance of the hyperplanes in the plank `k`.
  set h : κ → ℝ := fun k => w k / (2 * a k) with hh
  have hh0 (k : κ) : 0 ≤ h k := div_nonneg (hw k) (by have := hak k; positivity)
  have hhn (k : κ) : h k < 1 / n := by
    rw [hh, div_lt_div_iff₀ (by have := hak k; positivity) hn0]
    have : (n : ℝ) * w k / 2 < a k := by
      simp only [ha, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    linarith
  -- The position of the hyperplane `j` in the plank `k`, and the product of the affine functions.
  set b : κ → ℕ → ℝ := fun k j => c k - w k / 2 + (2 * j + 1) * h k with hb
  set L : κ → ℕ → MvPolynomial ι ℝ := fun k j => ∑ i, C (v k i) * X i - C (b k j) with hL
  have hLeval (k : κ) (j : ℕ) (x : EuclideanSpace ℝ ι) :
      eval (fun i => x i) (L k j) = inner ℝ (v k) x - b k j := by
    simp [hL, PiLp.inner_apply, mul_comm]
  have hLne (k : κ) (j : ℕ) : L k j ≠ 0 := by
    intro h0
    have h1 := hLeval k j ((b k j + 1) • v k)
    rw [h0, map_zero, inner_smul_right, real_inner_self_eq_norm_sq, hv k] at h1
    linarith
  have hLdeg (k : κ) (j : ℕ) : (L k j).totalDegree ≤ 1 := by
    refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ => ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  set P : MvPolynomial ι ℝ := ∏ k, ∏ j ∈ Finset.range (a k), L k j with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2
    fun j _ => hLne k j
  have hPdeg : P.totalDegree ≤ n := by
    refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_) hsum)
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => hLdeg k j).trans (by simp))
  obtain ⟨p, hp, hdist⟩ :=
    exists_forall_one_div_le_dist (by exact_mod_cast hn0 : 1 ≤ n) hPdeg hP0
  obtain ⟨k, hk⟩ := hcov p hp
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  have hwk : 2 * a k * h k = w k := by
    have := (hak k).ne'
    rw [hh]
    field_simp
  obtain ⟨j, hj, hjt⟩ := exists_abs_sub_le (h k) (a k) (inner ℝ (v k) p - c k + w k / 2)
    (by simp [ha]) (by linarith) (by linarith)
  -- The projection of `p` to the hyperplane `j` in the plank `k` is a zero of `P`.
  have hz : eval (fun i => (p - (inner ℝ (v k) p - b k j) • v k) i) P = 0 := by
    rw [hP, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 hj) ?_
    rw [hLeval, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv k]
    ring
  have h1 := hdist _ hz
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, hv k, mul_one, Real.norm_eq_abs] at h1
  have h2 : inner ℝ (v k) p - b k j = inner ℝ (v k) p - c k + w k / 2 - (2 * j + 1) * h k := by
    rw [hb]
    ring
  rw [h2] at h1
  linarith [hhn k]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bang's plank theorem for the ball**: if a ball of radius `R` in a finite-dimensional real
inner product space is covered by finitely many planks `{x | |⟪v k, x⟫ - c k| ≤ w k / 2}`, where the
`v k` are unit vectors, then the sum of the widths `w k` is at least the diameter `2 * R`. T. Bang,
*A solution of the "plank problem"*, Proc. Amer. Math. Soc. 2 (1951), 990–993, proved the theorem
for all convex bodies, with the minimal width in place of the diameter. -/
theorem two_mul_le_sum_width_of_closedBall_subset {κ : Type*} [Fintype κ] (z : E) {R : ℝ}
    (v : κ → E) (c w : κ → ℝ) (hv : ∀ k, ‖v k‖ = 1) (hw : ∀ k, 0 ≤ w k)
    (hcov : Metric.closedBall z R ⊆ ⋃ k, {x | |inner ℝ (v k) x - c k| ≤ w k / 2}) :
    2 * R ≤ ∑ k, w k := by
  rcases le_or_gt R 0 with hR | hR
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hw k]
  set e := (stdOrthonormalBasis ℝ E).repr
  have key := two_le_sum_width (fun k => e (v k)) (fun k => (c k - inner ℝ (v k) z) / R)
    (fun k => w k / R) (fun k => by simp [hv k]) (fun k => div_nonneg (hw k) hR.le) fun x hx => by
      have hmem : z + R • e.symm x ∈ Metric.closedBall z R := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map,
          Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right hR.le hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov hmem)
      refine ⟨k, ?_⟩
      rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hk
      have h1 : inner ℝ (e (v k)) x = inner ℝ (v k) (e.symm x) := by
        rw [← e.inner_map_map (v k) (e.symm x), e.apply_symm_apply]
      have h2 : inner ℝ (v k) (e.symm x) - (c k - inner ℝ (v k) z) / R =
          (inner ℝ (v k) z + R * inner ℝ (v k) (e.symm x) - c k) / R := by
        field_simp
        ring
      rw [h1, h2, abs_div, abs_of_pos hR, div_right_comm]
      exact div_le_div_of_nonneg_right hk hR.le
  rw [← Finset.sum_div, le_div_iff₀ hR] at key
  exact key

/-- **Bang's plank theorem for the ball, countable families**: if a ball of radius `R` in a
finite-dimensional real inner product space is covered by countably many planks
`{x | |⟪v k, x⟫ - c k| ≤ w k / 2}` with unit vectors `v k` and summable widths `w k`, then the sum
of the widths is at least `2 * R`. -/
theorem two_mul_le_tsum_width_of_closedBall_subset {κ : Type*} [Countable κ] (z : E) {R : ℝ}
    (v : κ → E) (c w : κ → ℝ) (hv : ∀ k, ‖v k‖ = 1) (hw : ∀ k, 0 ≤ w k) (hsum : Summable w)
    (hcov : Metric.closedBall z R ⊆ ⋃ k, {x | |inner ℝ (v k) x - c k| ≤ w k / 2}) :
    2 * R ≤ ∑' k, w k := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := Encodable.ofCountable κ
  have := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, s, hs, hsε⟩ := posSumOfEncodable hε κ
  -- Slightly wider open planks cover the ball, and finitely many of them suffice.
  obtain ⟨t, ht⟩ := (isCompact_closedBall z R).elim_finite_subcover
    (fun k => {x : E | |inner ℝ (v k) x - c k| < (w k + δ k) / 2})
    (fun k => isOpen_lt (by fun_prop) continuous_const)
    (hcov.trans (Set.iUnion_mono fun k x hx => by
      rw [Set.mem_ofPred_eq] at hx ⊢
      linarith [hδ k]))
  have h1 := two_mul_le_sum_width_of_closedBall_subset (κ := t) z (R := R) (fun k => v k)
    (fun k => c k) (fun k => w k + δ k) (fun k => hv k)
    (fun k => add_nonneg (hw k) (hδ k).le) fun x hx => by
      obtain ⟨k, hkt, hk⟩ := Set.mem_iUnion₂.1 (ht hx)
      rw [Set.mem_ofPred_eq] at hk
      exact Set.mem_iUnion.2 ⟨⟨k, hkt⟩, by rw [Set.mem_ofPred_eq]; exact hk.le⟩
  calc 2 * R ≤ ∑ k ∈ t, (w k + δ k) := h1.trans_eq (Finset.sum_coe_sort t fun k => w k + δ k)
    _ ≤ ∑' k, (w k + δ k) := (hsum.add hs.summable).sum_le_tsum _
        fun k _ => add_nonneg (hw k) (hδ k).le
    _ = ∑' k, w k + s := by rw [hsum.tsum_add hs.summable, hs.tsum_eq]
    _ ≤ ∑' k, w k + ε := by linarith

/-- **Bang's plank theorem for the unit ball in `ℝ^d`**: if finitely many planks
`{x | |⟪v k, x⟫ - c k| ≤ w k / 2}` with unit vectors `v k` cover the unit ball, then the sum of the
widths `w k` is at least `2`. -/
theorem two_le_sum_width_of_closedBall_subset {d : ℕ} {κ : Type*} [Fintype κ]
    (v : κ → EuclideanSpace ℝ (Fin d)) (c w : κ → ℝ) (hv : ∀ k, ‖v k‖ = 1) (hw : ∀ k, 0 ≤ w k)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ k, |inner ℝ (v k) x - c k| ≤ w k / 2) :
    2 ≤ ∑ k, w k :=
  two_le_sum_width v c w hv hw hcov

end TopComb.PolynomialPlanks
