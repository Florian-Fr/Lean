module

public import TopComb.Strainers.NearPoints
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Distance coordinates are open maps near strained points

For points `a i`, indexed by a finite type `ι`, the **distance coordinates** of a point `x` are the
numbers `dist x (a i)`; here they form a map `distCoord a` to the Euclidean space `ℝ^ι`. If
`(a, b)` is a strainer for `p` with a small constant, then near `p` every coordinate can be changed
by a given small amount `t`, by a step of length `|t|`, such that the other coordinates remain
almost the same (`IsStrainer.eventually_exists_step`). Successive steps lead to a point with given
coordinates (`IsStrainer.eventually_exists_dist_eq`), at a distance that is linear in the change of
the coordinates. In particular `distCoord a` is an open map near `p`
(`IsStrainer.eventually_isOpen`).
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.8.15.)

The iteration is stated for functions on complete metric spaces in `exists_eq_zero_of_contracting`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovVolume
open scoped Topology

namespace TopComb.Strainers

/-! ### Zeros by successive approximation -/

/-- **Zeros by successive approximation.** Let `φ ≥ 0` be a continuous function on a complete metric
space such that for every `x` of the closed ball of radius `r` about `p` with `φ x ≤ φ p` there is a
point `x'` at distance at most `C * φ x` from `x` with `φ x' ≤ q * φ x`, where `q < 1`. If `C * φ p
/ (1 - q) ≤ r`, then `φ` has a zero at distance at most `C * φ p / (1 - q)` from `p`. -/
theorem exists_eq_zero_of_contracting {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) {p : X} {r C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq : q < 1) (hr : C * φ p / (1 - q) ≤ r)
    (h : ∀ x, dist p x ≤ r → φ x ≤ φ p → ∃ x', dist x x' ≤ C * φ x ∧ φ x' ≤ q * φ x) :
    ∃ x, φ x = 0 ∧ dist p x ≤ C * φ p / (1 - q) := by
  choose! g hg using h
  have hq' : 0 < 1 - q := by linarith
  have hφp : 0 ≤ C * φ p := mul_nonneg hC (h0 p)
  have hsum (n : ℕ) : C * φ p * ((1 - q ^ n) / (1 - q)) ≤ C * φ p / (1 - q) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hq'.le
    exact mul_le_of_le_one_right hφp (by linarith [pow_nonneg hq0 n])
  have hpow (n : ℕ) : q ^ n * φ p ≤ φ p :=
    mul_le_of_le_one_left (h0 p) (pow_le_one₀ hq0 hq.le)
  have key (n : ℕ) : dist p (g^[n] p) ≤ C * φ p * ((1 - q ^ n) / (1 - q)) ∧
      φ (g^[n] p) ≤ q ^ n * φ p := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := hg _ (ih.1.trans ((hsum n).trans hr)) (ih.2.trans (hpow n))
      rw [Function.iterate_succ_apply']
      constructor
      · calc dist p (g (g^[n] p)) ≤ dist p (g^[n] p) + dist (g^[n] p) (g (g^[n] p)) :=
              dist_triangle _ _ _
          _ ≤ C * φ p * ((1 - q ^ n) / (1 - q)) + C * (q ^ n * φ p) :=
              add_le_add ih.1 (h2.1.trans (mul_le_mul_of_nonneg_left ih.2 hC))
          _ = C * φ p * ((1 - q ^ (n + 1)) / (1 - q)) := by field_simp; ring
      · rw [pow_succ', mul_assoc]
        exact h2.2.trans (mul_le_mul_of_nonneg_left ih.2 hq0)
  have hstep (n : ℕ) : dist (g^[n] p) (g^[n + 1] p) ≤ C * φ p * q ^ n := by
    rw [Function.iterate_succ_apply']
    refine (hg _ ((key n).1.trans ((hsum n).trans hr)) ((key n).2.trans (hpow n))).1.trans ?_
    linarith [mul_le_mul_of_nonneg_left (key n).2 hC]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq hstep)
  refine ⟨x, le_antisymm ?_ (h0 x), ?_⟩
  · have h1 : Tendsto (fun n : ℕ => q ^ n * φ p) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (φ p)
    exact le_of_tendsto_of_tendsto' ((hφ.tendsto x).comp hx) h1 fun n => (key n).2
  · exact dist_le_of_le_geometric_of_tendsto₀ q _ hq hstep hx

/-! ### Distance coordinates -/

section Coordinates

variable {X ι : Type*} [MetricSpace X]

/-- The **distance coordinates** of a point with respect to the points `a i`. -/
noncomputable def distCoord (a : ι → X) (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => dist x (a i)

@[simp] theorem distCoord_apply (a : ι → X) (x : X) (i : ι) : distCoord a x i = dist x (a i) := rfl

theorem abs_apply_le_norm [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

theorem abs_dist_sub_dist_le [Fintype ι] (a : ι → X) (x y : X) (i : ι) :
    |dist x (a i) - dist y (a i)| ≤ dist (distCoord a x) (distCoord a y) := by
  rw [dist_eq_norm]
  exact abs_apply_le_norm (distCoord a x - distCoord a y) i

/-- A vector whose coordinates are at most `C` has norm at most `√m C`. -/
theorem norm_le_sqrt_card_mul [Fintype ι] {v : EuclideanSpace ℝ ι} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |v i| ≤ C) : ‖v‖ ≤ √(Fintype.card ι) * C := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hC, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = Fintype.card ι * C ^ 2 := by simp

/-- Distance coordinates are Lipschitz with the constant `√m`. -/
theorem dist_distCoord_le [Fintype ι] (a : ι → X) (x y : X) :
    dist (distCoord a x) (distCoord a y) ≤ √(Fintype.card ι) * dist x y := by
  rw [dist_eq_norm]
  exact norm_le_sqrt_card_mul dist_nonneg fun i => abs_dist_sub_le x y (a i)

theorem lipschitzWith_distCoord [Fintype ι] (a : ι → X) :
    LipschitzWith ⟨√(Fintype.card ι), Real.sqrt_nonneg _⟩ (distCoord a) :=
  LipschitzWith.of_dist_le_mul fun x y => dist_distCoord_le a x y

theorem continuous_distCoord [Fintype ι] (a : ι → X) : Continuous (distCoord a) :=
  (lipschitzWith_distCoord a).continuous

end Coordinates

/-! ### Steps along shortest paths -/

section Steps

variable {X ι : Type*} [MetricSpace X] {κ ε : ℝ} [H : IsAlexandrov κ X] {p : X} {a b : ι → X}

/-- **One step.** Let `(a, b)` be a strainer for `p` with constant `ε ≤ 1 / 20`. For every point `x`
near `p`, every index `i` and every small number `t` there is a point `x'` at distance `|t|` from
`x`, on a shortest path from `x` to `a i` (for `t ≤ 0`) or to `b i` (for `t ≥ 0`), such that the
`i`-th distance coordinate changes by `t` and the other coordinates do not change, up to `12 ε |t|`.
-/
theorem IsStrainer.eventually_exists_step [Finite ι] [DecidableEq ι] (h : IsStrainer κ ε p a b)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ (i : ι) (t : ℝ), |t| < r →
      ∃ x', dist x x' = |t| ∧ (t ≤ 0 ∧ dist x x' + dist x' (a i) = dist x (a i) ∨
          0 ≤ t ∧ dist x x' + dist x' (b i) = dist x (b i)) ∧
        ∀ j, |dist x' (a j) - dist x (a j) - if j = i then t else 0| ≤ 12 * ε * |t| := by
  have := H.isGeodesicSpace
  have hπ := two_le_pi
  have hp := h.pos_and_lt (by linarith)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 h.eventually_nhds
  have h1 := eventually_all.2 fun i =>
    eventually_abs_dist_sub_le (hp i).1.1 (hp i).1.2 (half_pos hε0)
  have h2 : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * r < dist p (a i) ∧ 2 * r < dist p (b i) := by
    intro i
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hp i).1.1), Ioo_mem_nhdsGT (half_pos (hp i).2.1)]
      with r h1 h2
    exact ⟨by linarith [h1.2], by linarith [h2.2]⟩
  filter_upwards [tendsto_two_mul_nhdsGT_zero.eventually h1, eventually_all.2 h2,
    Ioo_mem_nhdsGT hρ] with r H1 H2 hr
  intro x hx i t ht
  have hx' := Metric.mem_ball.1 hx
  have hS := hρ' (hx'.trans hr.2)
  have hball : x ∈ Metric.ball p (2 * r) := Metric.ball_subset_ball (by linarith [hr.1]) hx
  have hda : r < dist x (a i) := by linarith [(H2 i).1, dist_triangle_left p (a i) x]
  have hdb : r < dist x (b i) := by linarith [(H2 i).2, dist_triangle_left p (b i) x]
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨x, by simp, .inl ⟨le_rfl, by simp⟩, by simp⟩
  have ht0' := abs_pos.2 ht0
  -- the common part: a step towards a point `c` with angles close to `π / 2` to the pairs `j ≠ i`
  have cross {x' : X} (hx' : dist x x' = |t|) {j : ι}
      (k1 : π / 2 - 10 * ε < pointAngle κ x x' (a j))
      (k2 : π / 2 - 10 * ε < pointAngle κ x x' (b j)) :
      |dist x' (a j) - dist x (a j)| ≤ 12 * ε * |t| := by
    have hne : x ≠ x' := dist_pos.1 (by rw [hx']; exact ht0')
    have hx'b : x' ∈ Metric.ball p (2 * r) := by
      rw [Metric.mem_ball]
      have := dist_triangle_left x' p x
      linarith
    have k3 := H1 j x hball x' hx'b hne
    have k4 := pointAngle_add_add_le (κ := κ) x x' (a j) (b j)
    have k5 := hS.1 j
    have k6 : |cos (pointAngle κ x x' (a j))| ≤ 11 * ε := by
      rw [← sin_pi_div_two_sub]
      refine (abs_sin_le_abs).trans ?_
      rw [abs_le]; constructor <;> linarith
    rw [hx'] at k3
    calc |dist x' (a j) - dist x (a j)|
        = |(dist x' (a j) - dist x (a j) + |t| * cos (pointAngle κ x x' (a j))) -
            |t| * cos (pointAngle κ x x' (a j))| := by congr 1; ring
      _ ≤ ε / 2 * |t| + |t| * (11 * ε) := by
          refine (abs_sub _ _).trans (add_le_add k3 ?_)
          rw [abs_mul, abs_abs]
          exact mul_le_mul_of_nonneg_left k6 (abs_nonneg _)
      _ ≤ 12 * ε * |t| := by nlinarith
  rcases ht0.lt_or_gt with hneg | hpos
  · obtain ⟨x', k1, k2⟩ := exists_dist_eq_and_dist_eq_sub x (a i) (abs_nonneg t) (by linarith)
    have hne : x' ≠ x := (dist_pos.1 (by rw [k1]; exact ht0')).symm
    refine ⟨x', k1, .inl ⟨hneg.le, by rw [k1, k2]; ring⟩, fun j => ?_⟩
    split_ifs with hj
    · subst hj
      rw [k2, abs_of_neg hneg, show dist x (a j) - -t - dist x (a j) - t = 0 by ring, abs_zero]
      nlinarith
    · rw [sub_zero]
      have hc := hS.2 i j (Ne.symm hj)
      have hpj := hS.pos_and_lt (by linarith) j
      have hb : dist x x' + dist x' (a i) = dist x (a i) := by rw [k1, k2]; ring
      exact cross k1 (hc.1.trans_le (pointAngle_le_of_between hb (by simp) hne
        (dist_pos.1 hpj.1.1).symm)) (hc.2.trans_le (pointAngle_le_of_between hb (by simp) hne
        (dist_pos.1 hpj.2.1).symm))
  · obtain ⟨x', k1, k2⟩ := exists_dist_eq_and_dist_eq_sub x (b i) (abs_nonneg t) (by linarith)
    have hne : x' ≠ x := (dist_pos.1 (by rw [k1]; exact ht0')).symm
    have hb : dist x x' + dist x' (b i) = dist x (b i) := by rw [k1, k2]; ring
    refine ⟨x', k1, .inr ⟨hpos.le, hb⟩, fun j => ?_⟩
    split_ifs with hj
    · subst hj
      have hpj := hS.pos_and_lt (by linarith) j
      have k3 : π - ε < pointAngle κ x x' (a j) := by
        rw [pointAngle_comm]
        exact (hS.1 j).trans_le (pointAngle_le_of_between (by simp) hb
          (dist_pos.1 hpj.1.1).symm hne)
      have hx'b : x' ∈ Metric.ball p (2 * r) := by
        rw [Metric.mem_ball]
        have := dist_triangle_left x' p x
        linarith
      have k4 := abs_le.1 (H1 j x hball x' hx'b hne.symm)
      have k5 : cos (pointAngle κ x x' (a j)) ≤ -1 + ε ^ 2 / 2 := by
        have h6 := one_sub_sq_div_two_le_cos (x := ε)
        have h7 : cos (pointAngle κ x x' (a j)) ≤ cos (π - ε) :=
          cos_le_cos_of_nonneg_of_le_pi (by linarith) (compAngle_le_pi _ _ _ _) k3.le
        rw [cos_pi_sub] at h7
        linarith
      have k6 := abs_dist_sub_le x' x (a j)
      rw [dist_comm x' x] at k6
      rw [k1, abs_of_pos hpos] at k4
      rw [k1, abs_of_pos hpos] at k6
      rw [abs_of_pos hpos, abs_le]
      have k7 := mul_le_mul_of_nonneg_left k5 hpos.le
      have k8 := (abs_le.1 k6).2
      constructor
      · nlinarith [mul_pos hε0 hpos, mul_pos (pow_pos hε0 2) hpos]
      · nlinarith [mul_pos hε0 hpos]
    · rw [sub_zero]
      have hc := hS.2 i j (Ne.symm hj)
      have hpj := hS.pos_and_lt (by linarith) j
      exact cross k1 (hc.3.trans_le (pointAngle_le_of_between hb (by simp) hne
        (dist_pos.1 hpj.1.1).symm)) (hc.4.trans_le (pointAngle_le_of_between hb (by simp) hne
        (dist_pos.1 hpj.2.1).symm))

/-- **Points with prescribed distance coordinates.** Let `(a, b)` be a strainer of `m` pairs for `p`
with constant `ε ≤ 1 / (24 m)`. For every `x` near `p` and all numbers `y i` close to `dist x (a i)`
there is a point `z` with `dist z (a i) = y i` for all `i`, at distance at most `2 m ∑ |dist x (a i)
- y i|` from `x`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, proof of
Proposition 10.8.15.) -/
theorem IsStrainer.eventually_exists_dist_eq [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : 24 * Fintype.card ι * ε ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ y : ι → ℝ,
      2 * Fintype.card ι * ∑ i, |dist x (a i) - y i| < r →
        ∃ z, (∀ i, dist z (a i) = y i) ∧
          dist x z ≤ 2 * Fintype.card ι * ∑ i, |dist x (a i) - y i| := by
  classical
  have := H.completeSpace
  rcases isEmpty_or_nonempty ι with hι | hι
  · filter_upwards [self_mem_nhdsWithin] with r hr x hx y hy
    exact ⟨x, fun i => isEmptyElim i, by simp⟩
  have hm : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hε' : ε ≤ 1 / 24 := by nlinarith
  filter_upwards [tendsto_two_mul_nhdsGT_zero.eventually
    (h.eventually_exists_step hε0 (by linarith)),
    self_mem_nhdsWithin] with r H1 (hr : 0 < r) x hx y hy
  set φ : X → ℝ := fun z => ∑ i, |dist z (a i) - y i| with hφ
  have hφ0 (z : X) : 0 ≤ φ z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hφc : Continuous φ := by fun_prop
  have hq : 1 - (1 - 1 / (2 * m)) = 1 / (2 * m) := by ring
  have hq0 : (0 : ℝ) ≤ 1 - 1 / (2 * m) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hsum : 1 * φ x / (1 - (1 - 1 / (2 * m))) = 2 * m * φ x := by
    rw [hq]; field_simp
  obtain ⟨z, hz0, hz⟩ := exists_eq_zero_of_contracting (φ := φ) (p := x) (r := 2 * m * φ x) (C := 1)
    (q := 1 - 1 / (2 * m)) hφc hφ0 zero_le_one hq0 (by rw [sub_lt_self_iff]; positivity) hsum.le
    fun z hz hle => by
      -- change the coordinate with the largest error
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |dist z (a i) - y i|)
        Finset.univ_nonempty
      have h1 : |dist z (a i) - y i| ≤ φ z :=
        Finset.single_le_sum (f := fun i => |dist z (a i) - y i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      have h2 : φ z ≤ m * |dist z (a i) - y i| := by
        rw [hφ, hmdef, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun j hj => hi j hj
      set t := y i - dist z (a i) with ht
      have habs : |dist z (a i) - y i| = |t| := by rw [ht, abs_sub_comm]
      rw [habs] at h1 h2
      have hφx : φ x ≤ 2 * m * φ x := by nlinarith [hφ0 x]
      obtain ⟨z', k1, -, k2⟩ := H1 z (by
        rw [Metric.mem_ball] at hx ⊢
        linarith [dist_triangle_left z p x]) i t (by linarith)
      refine ⟨z', by rw [k1, one_mul]; exact h1, ?_⟩
      have h3 (j : ι) : |dist z' (a j) - y j| ≤
          |dist z (a j) - y j| + 12 * ε * |t| - if j = i then |t| else 0 := by
        have h4 := k2 j
        split_ifs at h4 ⊢ with hj
        · subst hj
          rw [habs, add_sub_cancel_left]
          convert h4 using 2
          rw [ht]; ring
        · rw [sub_zero] at h4 ⊢
          calc |dist z' (a j) - y j| = |(dist z (a j) - y j) + (dist z' (a j) - dist z (a j))| := by
                congr 1; ring
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      have h5 : φ z' ≤ φ z + m * (12 * ε * |t|) - |t| := by
        refine (Finset.sum_le_sum fun j _ => h3 j).trans_eq ?_
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
      have h6 : m * (12 * ε * |t|) ≤ |t| / 2 := by nlinarith [abs_nonneg t]
      have h7 : 1 / (2 * m) * φ z ≤ |t| / 2 := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
      linarith
  refine ⟨z, fun i => ?_, hz.trans_eq hsum⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 hz0 i (Finset.mem_univ i)
  exact sub_eq_zero.1 (abs_eq_zero.1 h1)

/-- **Distance coordinates are open near a strained point** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 10.8.15): if `(a, b)` is a strainer of `m` pairs for
`p` with constant `ε ≤ 1 / (24 m)`, then the map `x ↦ (dist x (a i))` to `ℝ^m` maps every open
subset of a small ball about `p` onto an open set. -/
theorem IsStrainer.eventually_isOpen [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : 24 * Fintype.card ι * ε ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ U ⊆ Metric.ball p r, IsOpen U → IsOpen (distCoord a '' U) := by
  filter_upwards [h.eventually_exists_dist_eq hε0 hε, self_mem_nhdsWithin] with r H1 (hr : 0 < r)
  intro U hUr hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x hx
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hc : 0 < 2 * m * m + 1 := by positivity
  refine ⟨min ρ r / (2 * m * m + 1), by positivity, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_comm, lt_div_iff₀ hc] at hy
  have h1 : ∑ i, |dist x (a i) - y i| ≤ m * dist (distCoord a x) y := by
    rw [← nsmul_eq_mul, dist_eq_norm]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => abs_apply_le_norm (distCoord a x - y) i
  have h2 : 2 * m * ∑ i, |dist x (a i) - y i| < min ρ r := by
    refine lt_of_le_of_lt ?_ hy
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * m by positivity)
    nlinarith [dist_nonneg (x := distCoord a x) (y := y)]
  obtain ⟨z, hz, hxz⟩ := H1 x (hUr hx) (fun i => y i) (h2.trans_le (min_le_right _ _))
  refine ⟨z, hρU ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm]
    exact hxz.trans_lt (h2.trans_le (min_le_left _ _))
  · ext i
    exact hz i

end Steps

end TopComb.Strainers
