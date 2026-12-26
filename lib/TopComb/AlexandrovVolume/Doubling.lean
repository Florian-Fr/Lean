module

public import TopComb.AlexandrovVolume.BishopGromov
public import TopComb.MetricConvergence.Precompactness
public import Mathlib.MeasureTheory.Measure.Doubling
import TopComb.AlexandrovSpaces.Conditions
import TopComb.QuasiIsometries.SeparatedNets

/-!
# Doubling and total boundedness

Consequences of the growth of the volume of balls in Alexandrov spaces of curvature at least `κ`.

* `IsAlexandrov.measure_closedBall_two_mul_le`: the **doubling property**. The ball of radius `2r`
  has at most `(2 cosh (√(-κ) r)) ^ n` times the `n`-dimensional volume of the concentric ball of
  radius `r`; the factor is `2 ^ n` if `κ ≥ 0`. So the volume is a locally uniformly doubling
  measure (`IsAlexandrov.isUnifLocDoublingMeasure`), and the theorems on Vitali families and on
  density points in Mathlib apply.
* `IsAlexandrov.card_mul_radialVolume_le`: if the `n`-dimensional volume of the balls is positive
  and finite, then the number of points with pairwise distances at least `ε` in a ball of radius `R`
  is bounded by a number that depends only on `κ`, `n`, `R` and `ε`.
* `IsAlexandrov.properSpace_of_measure_ball`: in this case bounded closed sets are compact, and
  `IsAlexandrov.dimH_eq_of_measure_ball`: the Hausdorff dimension is `n`.
* `uniformlyTotallyBounded_of_isAlexandrov`: the family of all Alexandrov spaces of curvature at
  least `κ` and diameter at most `D` in which the `n`-dimensional volume of balls is positive and
  finite is uniformly totally bounded.

In the last four results the hypothesis on the volume is about one ball; by
`IsAlexandrov.measure_ball_ne_top_iff` and `IsAlexandrov.measure_ball_eq_zero_iff` it then holds for
all balls. It is not a consequence of the curvature bound: in a space of infinite Hausdorff
dimension no `n` satisfies it.

These are the usual consequences of the inequality of Bishop and Gromov; compare D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 10.6.2.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces MeasureTheory Measure
  Metric TopComb.MetricConvergence
open scoped Topology ENNReal NNReal

namespace TopComb.AlexandrovVolume

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {κ : ℝ}

/-! ### The doubling property -/

/-- The formula for the hyperbolic sine of the double argument, for all curvatures. -/
private theorem curvatureSine_min_two_mul (κ r : ℝ) : curvatureSine (min κ 0) (2 * r) =
    2 * cosh (√(-κ) * r) * curvatureSine (min κ 0) r := by
  rcases le_or_gt 0 κ with hκ | hκ
  · rw [min_eq_right hκ, curvatureSine_zero_left, curvatureSine_zero_left,
      sqrt_eq_zero_of_nonpos (neg_nonpos.2 hκ), zero_mul, cosh_zero, mul_one]
  · rw [min_eq_left hκ.le, curvatureSine_of_neg hκ, curvatureSine_of_neg hκ,
      mul_left_comm (√(-κ)), sinh_two_mul]
    ring

section Doubling

variable (κ) [h : IsAlexandrov κ X]

include h

/-- **The doubling property of the volume**: in an Alexandrov space of curvature at least `κ` the
closed ball of radius `2r` has at most `(2 cosh (√(-κ) r)) ^ n` times the `n`-dimensional Hausdorff
measure of the closed ball of radius `r` with the same centre. For `κ ≥ 0` the factor is `2 ^ n`,
see `IsAlexandrov.measure_closedBall_two_mul_le_of_nonneg`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_closedBall_two_mul_le (n : ℕ) (p : X)
    {r : ℝ} (hr : 0 < r) : μHE[n] (closedBall p (2 * r)) ≤
      ENNReal.ofReal ((2 * cosh (√(-κ) * r)) ^ n) * μHE[n] (closedBall p r) := by
  have hμ : min κ 0 ≤ 0 := min_le_right _ _
  have : IsAlexandrov (min κ 0) X := h.anti_curvature (min_le_left _ _)
  have h0 : 0 < curvatureSine (min κ 0) r :=
    sn_pos hr (by rw [sqrt_eq_zero_of_nonpos hμ, zero_mul]; exact pi_pos)
  have h1 := this.measure_closedBall_le hμ n p hr (show r ≤ 2 * r by linarith)
  rwa [curvatureSine_min_two_mul, mul_div_cancel_right₀ _ h0.ne'] at h1

/-- The volume of an Alexandrov space is a **locally uniformly doubling measure**. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isUnifLocDoublingMeasure (n : ℕ) :
    IsUnifLocDoublingMeasure (μHE[n] : Measure X) := by
  refine ⟨⟨((2 * cosh (√(-κ) * 1)) ^ n).toNNReal, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr p
  refine (h.measure_closedBall_two_mul_le κ n p hr.1).trans (mul_le_mul_left ?_ _)
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)
  have : cosh (√(-κ) * r) ≤ cosh (√(-κ) * 1) := by
    rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hr.1.le),
      abs_of_nonneg (mul_nonneg (sqrt_nonneg _) zero_le_one)]
    exact mul_le_mul_of_nonneg_left hr.2.le (sqrt_nonneg _)
  linarith

omit h in
/-- In an Alexandrov space of nonnegative curvature the volume of balls grows by at most the factor
`2 ^ n` if the radius is doubled. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_closedBall_two_mul_le_of_nonneg
    [h : IsAlexandrov 0 X] (n : ℕ) (p : X) {r : ℝ} (hr : 0 < r) :
    μHE[n] (closedBall p (2 * r)) ≤ 2 ^ n * μHE[n] (closedBall p r) := by
  have := h.measure_closedBall_two_mul_le 0 n p hr
  rwa [neg_zero, sqrt_zero, zero_mul, cosh_zero, mul_one, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat] at this

end Doubling

/-! ### Separated sets -/

section Packing

variable (κ) [h : IsAlexandrov κ X] {n : ℕ} {p q : X} {r R ε : ℝ}

include h

/-- **The packing estimate.** Let the `n`-dimensional volume of one ball of an Alexandrov space of
curvature at least `κ` be positive and finite. If a ball of radius `R` contains `N` points with
pairwise distances at least `ε`, then `N` is at most the quotient of the volumes of the balls of
radii `2R + ε / 2` and `ε / 2` in the `n`-dimensional space of constant curvature `κ`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.card_mul_radialVolume_le (hn : n ≠ 0)
    (hr : 0 < r) (h0 : μHE[n] (ball q r) ≠ 0) (htop : μHE[n] (ball q r) ≠ ∞) (hR : 0 ≤ R)
    (hε : 0 < ε) (s : Finset X) (hs : ∀ x ∈ s, dist x p ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) :
    s.card * radialVolume κ n (ε / 2) ≤ radialVolume κ n (2 * R + ε / 2) := by
  have hε2 : 0 < ε / 2 := by positivity
  have hR' : 0 < R + ε / 2 := by positivity
  set V := μHE[n] (ball p (R + ε / 2)) with hV
  have hV0 : V ≠ 0 := fun h1 => h0 ((h.measure_ball_eq_zero_iff κ hr hR').2 h1)
  have hVtop : V ≠ ∞ := (h.measure_ball_ne_top_iff κ hr hR').1 htop
  -- the balls of radius `ε / 2` about the points are disjoint
  have hsum : ∑ x ∈ s, μHE[n] (ball x (ε / 2)) ≤ V := by
    rw [← measure_biUnion_finset (fun x hx y hy hxy => ?_) fun _ _ => measurableSet_ball]
    · refine measure_mono (iUnion₂_subset fun x hx y hy => ?_)
      rw [mem_ball] at *
      linarith [dist_triangle y x p, hs x hx]
    · exact ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hone {x : X} (hx : x ∈ s) : V * ENNReal.ofReal (radialVolume κ n (ε / 2)) ≤
      μHE[n] (ball x (ε / 2)) * ENNReal.ofReal (radialVolume κ n (2 * R + ε / 2)) := by
    refine le_trans (mul_le_mul_left (measure_mono fun y hy => ?_) _)
      (h.measure_ball_mul_le κ hn x hε2 (show ε / 2 ≤ 2 * R + ε / 2 by linarith))
    rw [mem_ball] at *
    linarith [dist_triangle_right y x p, hs x hx]
  have h1 := Finset.sum_le_sum fun x hx => hone (x := x) hx
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at h1
  have h2 : V * (s.card * ENNReal.ofReal (radialVolume κ n (ε / 2))) ≤
      V * ENNReal.ofReal (radialVolume κ n (2 * R + ε / 2)) := by
    calc _ = s.card * (V * ENNReal.ofReal (radialVolume κ n (ε / 2))) := by ring
      _ ≤ _ := h1.trans (mul_le_mul_left hsum _)
  have h3 := (ENNReal.mul_le_mul_iff_right hV0 hVtop).1 h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (radialVolume_nonneg (by positivity))).1 h3

/-- A ball of radius `R` has an `ε`-net with at most `V(2R + 5ε/2) / V(ε/2)` points, where `V` is
the volume of balls in the space of constant curvature. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_finset_net (hn : n ≠ 0) (hr : 0 < r)
    (h0 : μHE[n] (ball q r) ≠ 0) (htop : μHE[n] (ball q r) ≠ ∞) (hR : 0 ≤ R) (hε : 0 < ε) (p : X) :
    ∃ s : Finset X, s.card * radialVolume κ n (ε / 2) ≤
        radialVolume κ n (2 * (R + ε) + ε / 2) ∧
      ∀ x, dist x p ≤ R → ∃ y ∈ s, dist x y < ε := by
  obtain ⟨S, hS, hnet⟩ := QuasiIsometries.exists_pairwise_le_dist X hε
  set T := S ∩ closedBall p (R + ε)
  have hbound (s : Finset X) (hs : (s : Set X) ⊆ T) : s.card * radialVolume κ n (ε / 2) ≤
      radialVolume κ n (2 * (R + ε) + ε / 2) :=
    h.card_mul_radialVolume_le κ hn hr h0 htop (by positivity) hε s
      (fun x hx => mem_closedBall.1 (hs hx).2) fun x hx y hy hxy => hS (hs hx).1 (hs hy).1 hxy
  have hW := radialVolume_pos (κ := κ) (n := n) (half_pos hε)
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (radialVolume κ n (2 * (R + ε) + ε / 2) /
      radialVolume κ n (ε / 2))
    obtain ⟨s, hs, hsN⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have h1 := hbound s hs
    rw [div_lt_iff₀ hW, ← hsN] at hN
    linarith
  refine ⟨hfin.toFinset, hbound _ (by simp), fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hnet x
  refine ⟨y, ?_, hxy⟩
  rw [Finite.mem_toFinset]
  exact ⟨hy, mem_closedBall.2 (by linarith [dist_triangle_left y p x])⟩

/-- **Balls are totally bounded** in an Alexandrov space in which the `n`-dimensional volume of a
ball is positive and finite. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.totallyBounded_of_measure_ball (hn : n ≠ 0)
    (hr : 0 < r) (h0 : μHE[n] (ball q r) ≠ 0) (htop : μHE[n] (ball q r) ≠ ∞) {s : Set X}
    (hs : Bornology.IsBounded s) : TotallyBounded s := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall q
  refine totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨t, -, ht⟩ := h.exists_finset_net κ hn hr h0 htop (le_max_right R 0) hε q
  refine ⟨t, t.finite_toSet, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := ht x ((mem_closedBall.1 (hR hx)).trans (le_max_left _ _))
  exact mem_iUnion₂.2 ⟨y, hy, hxy⟩

/-- **Bounded closed sets are compact** in an Alexandrov space in which the `n`-dimensional volume
of a ball is positive and finite. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.properSpace_of_measure_ball (hn : n ≠ 0)
    (hr : 0 < r) (h0 : μHE[n] (ball q r) ≠ 0) (htop : μHE[n] (ball q r) ≠ ∞) : ProperSpace X := by
  have := h.completeSpace
  exact ⟨fun p R => isCompact_iff_totallyBounded_isComplete.2
    ⟨h.totallyBounded_of_measure_ball κ hn hr h0 htop isBounded_closedBall,
      isClosed_closedBall.isComplete⟩⟩

/-- If the `n`-dimensional volume of a ball is positive and finite, then the Hausdorff dimension of
the Alexandrov space is `n`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dimH_eq_of_measure_ball (hr : 0 < r)
    (h0 : μHE[n] (ball q r) ≠ 0) (htop : μHE[n] (ball q r) ≠ ∞) : dimH (univ : Set X) = n := by
  rw [← h.dimH_eq κ isOpen_ball ⟨q, mem_ball_self hr⟩]
  rw [euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul] at h0 htop
  have h1 := right_ne_zero_of_mul h0
  have h2 : μH[(n : ℝ≥0)] (ball q r) ≠ ∞ := fun h3 => by
    rw [NNReal.coe_natCast] at h3
    rw [h3, ENNReal.mul_top (left_ne_zero_of_mul h0)] at htop
    exact htop rfl
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top (d := n) (by rwa [NNReal.coe_natCast]) h2

end Packing

/-! ### Families of Alexandrov spaces -/

/-- **A precompact family.** The Alexandrov spaces of curvature at least `κ` and diameter at most
`D` in which the `n`-dimensional volume is positive and finite form a uniformly totally bounded
family. By `TopComb.MetricConvergence.uniformlyTotallyBounded_iff_isCompact_closure` their classes
have a compact closure in the Gromov–Hausdorff space. -/
theorem uniformlyTotallyBounded_of_isAlexandrov {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {κ D : ℝ} {n : ℕ} (hn : n ≠ 0)
    [h : ∀ i, IsAlexandrov κ (X i)] (hD : ∀ i, ∀ x y : X i, dist x y ≤ D)
    (h0 : ∀ i, μHE[n] (univ : Set (X i)) ≠ 0) (htop : ∀ i, μHE[n] (univ : Set (X i)) ≠ ∞) :
    UniformlyTotallyBounded X := by
  refine ⟨⟨D, hD⟩, fun ε hε => ?_⟩
  have hW := radialVolume_pos (κ := κ) (n := n) (half_pos hε)
  refine ⟨⌊radialVolume κ n (2 * (|D| + ε) + ε / 2) / radialVolume κ n (ε / 2)⌋₊, fun i => ?_⟩
  rcases isEmpty_or_nonempty (X i) with hi | ⟨⟨p⟩⟩
  · exact ⟨∅, by simp, fun x => isEmptyElim x⟩
  have hball : ball p (|D| + 1) = univ :=
    eq_univ_of_forall fun x => mem_ball.2 (by linarith [hD i x p, le_abs_self D])
  obtain ⟨s, hs, hnet⟩ := (h i).exists_finset_net κ hn (r := |D| + 1) (by positivity)
    (by rw [hball]; exact h0 i) (by rw [hball]; exact htop i) (abs_nonneg D) hε p
  refine ⟨s, Nat.le_floor ((le_div_iff₀ hW).2 hs), fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hnet x ((hD i x p).trans (le_abs_self D))
  exact ⟨y, hy, hxy.le⟩

end TopComb.AlexandrovVolume
