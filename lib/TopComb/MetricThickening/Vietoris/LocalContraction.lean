module

public import TopComb.MetricThickening.Vietoris.Reweight
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Convex neighborhoods of a finitely supported probability measure

Let `μ = ∑ p_y δ_y` be a finitely supported probability measure with support `S` on a metric space.
Let `s > 0` be so small that the balls of radius `s` around the points of `S` are disjoint, and let
`h_y(x) = max(0, 1 - d(x, y) / s)` (`TopComb.LocalContraction.tent`). For `ε > 0` consider the set
of the measures `ν` with

`∫ d(x, S) dν(x) < ε` and `∫ h_y dν > (1 - ε) p_y` for all `y ∈ S`

(`TopComb.LocalContraction.nearSet`).

* This set is open (`isOpen_nearSet`), contains `μ`, is convex (`mix_mem_nearSet`), and lies in the
  ball of radius `C ε` around `μ` for a constant `C` that depends only on `μ` and `s`
  (`dist_le_of_mem_nearSet`).
* If `ε` is at most half of every mass `p_y`, then for every `ν` in this set and every `y ∈ S` the
  support of `ν` contains points with `h_y > 1/2` (`IsLocalScale.exists_half_lt_tent`).
* Let `w = min(1, 2 ∑ h_y)`. The measure `ν₁` arises from `ν` if the mass `(1 - w) ν` is moved to
  these points (`TopComb.LocalContraction.gather`): the mass `2 (1 - w) h_y ν + p_y (1 - w)² ν` is
  replaced by a multiple of the measure with density `max(0, h_y - 1/2)`. The support of `ν₁` lies
  in the support of `ν` and in the union of the balls (`exists_of_mem_support_gather`). The measure
  `ν₁` depends continuously on `ν` (`continuous_gather`). It lies in the same neighborhood of `μ`
  (`gather_mem_nearSet`), because no integral `∫ h_y` decreases and `∫ d(x, S)` does not increase.
  For `ν = μ` it is `μ` (`gather_self`).

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Topology Filter unitInterval Metric Set

namespace TopComb

namespace LocalContraction

open FiniteProbability

variable {X : Type*} [MetricSpace X] {μ : FiniteProbability X} {s ε : ℝ} {x y z : X}

/-! ### Tent functions -/

/-- The tent function `h_y(x) = max(0, 1 - d(x, y) / s)`. -/
def tent (s : ℝ) (y x : X) : ℝ := max 0 (1 - dist x y / s)

theorem tent_nonneg (s : ℝ) (y x : X) : 0 ≤ tent s y x := le_max_left _ _

theorem tent_le_one (hs : 0 < s) (y x : X) : tent s y x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hs.le))

@[simp] theorem tent_self (s : ℝ) (y : X) : tent s y y = 1 := by simp [tent]

theorem continuous_tent (s : ℝ) (y : X) : Continuous (tent s y) := by
  unfold tent
  fun_prop

theorem dist_lt_of_lt_tent (hs : 0 < s) {c : ℝ} (hc : 0 ≤ c) (h : c < tent s y x) :
    dist x y < (1 - c) * s := by
  rcases lt_max_iff.1 h with h | h
  · exact absurd h hc.not_gt
  · rw [← div_lt_iff₀ hs]
    linarith

theorem lt_tent_of_dist_lt (hs : 0 < s) {c : ℝ} (h : dist x y < (1 - c) * s) :
    c < tent s y x := by
  rw [← div_lt_iff₀ hs] at h
  exact lt_max_of_lt_right (by linarith)

/-- The conditions on the radius `s` and the bound `ε` for the neighborhood of `μ`: the points of
the support of `μ` have distances at least `2 s`, and `ε` is at most half of every mass of `μ`. -/
structure IsLocalScale (μ : FiniteProbability X) (s ε : ℝ) : Prop where
  pos : 0 < s
  two_mul_le_dist : ∀ y ∈ μ.weights.support, ∀ z ∈ μ.weights.support, y ≠ z → 2 * s ≤ dist y z
  bound_pos : 0 < ε
  bound_le : ∀ y ∈ μ.weights.support, ε ≤ μ.weights y / 2

theorem IsLocalScale.tent_eq_zero (h : IsLocalScale μ s ε) (hy : y ∈ μ.weights.support)
    (hz : z ∈ μ.weights.support) (hyz : z ≠ y) (hx : 0 < tent s y x) : tent s z x = 0 := by
  refine le_antisymm (not_lt.1 fun hzx => ?_) (tent_nonneg _ _ _)
  have h1 := dist_lt_of_lt_tent h.pos le_rfl hx
  have h2 := dist_lt_of_lt_tent h.pos le_rfl hzx
  linarith [h.two_mul_le_dist z hz y hy hyz, dist_triangle_left z y x]

/-- At a point where `h_y` is positive, `h_y` is the only summand of `∑ h_z c_z`. -/
theorem IsLocalScale.sum_tent_mul (h : IsLocalScale μ s ε) (hy : y ∈ μ.weights.support)
    (hx : 0 < tent s y x) (c : X → ℝ) :
    ∑ z ∈ μ.weights.support, tent s z x * c z = tent s y x * c y :=
  Finset.sum_eq_single_of_mem y hy fun z hz hzy => by rw [h.tent_eq_zero hy hz hzy hx, zero_mul]

theorem IsLocalScale.sum_tent (h : IsLocalScale μ s ε) (hy : y ∈ μ.weights.support)
    (hx : 0 < tent s y x) : ∑ z ∈ μ.weights.support, tent s z x = tent s y x := by
  simpa using h.sum_tent_mul hy hx fun _ => 1

/-! ### The neighborhood -/

/-- The set of the measures `ν` with `∫ d(x, S) dν(x) < ε` and `∫ h_y dν > (1 - ε) μ(y)` for all
points `y` of the support `S` of `μ`. -/
def nearSet (μ : FiniteProbability X) (s ε : ℝ) : Set (FiniteProbability X) :=
  {ν | linearExt (fun x => infDist x μ.weights.support) ν < ε ∧
    ∀ y ∈ μ.weights.support, (1 - ε) * μ.weights y < linearExt (tent s y) ν}

theorem isOpen_nearSet (hs : 0 < s) : IsOpen (nearSet μ s ε) := by
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  have h1 : Continuous fun ν : FiniteProbability X =>
      linearExt (fun x => infDist x μ.weights.support) ν :=
    continuous_linearExt_of_abs_le (x₀ := x₀) continuous_id
      ((continuous_infDist_pt _).comp continuous_snd) fun _ x => by
        rw [abs_of_nonneg infDist_nonneg]
        exact (infDist_le_dist_of_mem hx₀).trans (le_add_of_nonneg_left zero_le_one)
  have h2 (y : X) : Continuous fun ν : FiniteProbability X => linearExt (tent s y) ν :=
    continuous_linearExt_of_abs_le (x₀ := x₀) continuous_id
      ((continuous_tent s y).comp continuous_snd) fun _ x => by
        rw [abs_of_nonneg (tent_nonneg s y x)]
        exact (tent_le_one hs y x).trans (one_le_radialWeight x₀ x)
  have h3 : nearSet μ s ε = {ν | linearExt (fun x => infDist x μ.weights.support) ν < ε} ∩
      ⋂ y ∈ μ.weights.support, {ν | (1 - ε) * μ.weights y < linearExt (tent s y) ν} := by
    ext ν
    simp [nearSet]
  rw [h3]
  exact (isOpen_lt h1 continuous_const).inter
    (isOpen_biInter_finset fun y _ => isOpen_lt continuous_const (h2 y))

omit [MetricSpace X] in
theorem weights_pos (hy : y ∈ μ.weights.support) : 0 < μ.weights y :=
  lt_of_le_of_ne (μ.nonneg y) (Finsupp.mem_support_iff.1 hy).symm

omit [MetricSpace X] in
theorem sum_weights (μ : FiniteProbability X) : ∑ y ∈ μ.weights.support, μ.weights y = 1 := μ.total

theorem IsLocalScale.self_mem_nearSet (h : IsLocalScale μ s ε) : μ ∈ nearSet μ s ε := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [linearExt_congr (g := fun _ => 0) μ fun x hx => infDist_zero_of_mem hx, linearExt_const]
    exact h.bound_pos
  · have h1 : μ.weights y ≤ linearExt (tent s y) μ := by
      have := Finset.single_le_sum (f := fun x => μ.weights x * tent s y x)
        (fun x _ => mul_nonneg (μ.nonneg x) (tent_nonneg s y x)) hy
      rwa [tent_self, mul_one] at this
    nlinarith [weights_pos hy, h.bound_pos]

/-- The neighborhood is convex. -/
theorem mix_mem_nearSet {ν ν' : FiniteProbability X} (t : I) (h : ν ∈ nearSet μ s ε)
    (h' : ν' ∈ nearSet μ s ε) : mix t ν ν' ∈ nearSet μ s ε := by
  have key {a b c : ℝ} (ha : a < c) (hb : b < c) : (1 - (t : ℝ)) * a + t * b < c := by
    have := (convex_Iio c) ha hb (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    simpa using this
  refine ⟨?_, fun y hy => ?_⟩
  · rw [linearExt_mix]
    exact key h.1 h'.1
  · rw [linearExt_mix]
    have := key (neg_lt_neg (h.2 y hy)) (neg_lt_neg (h'.2 y hy))
    linarith

theorem exists_infDist_eq (μ : FiniteProbability X) (x : X) :
    ∃ y ∈ μ.weights.support, infDist x μ.weights.support = dist x y :=
  μ.weights.support.finite_toSet.isCompact.exists_infDist_eq_dist μ.support_nonempty x

/-- The neighborhood is small: a measure in it has distance at most `C ε` from `μ`, for a constant
`C` that depends only on `μ` and `s`. -/
theorem dist_le_of_mem_nearSet (μ : FiniteProbability X) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε, IsLocalScale μ s ε → ∀ ν ∈ nearSet μ s ε, dist ν μ ≤ C * ε := by
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  set S := μ.weights.support with hS
  set D := ∑ y ∈ S, dist y x₀
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => dist_nonneg
  refine ⟨2 * D + (D / s + 1), by positivity, fun ε h ν hν => ?_⟩
  refine dist_le_of_forall_linearExt_sub_le x₀ fun f hf h0 => ?_
  have hfD : ∀ y ∈ S, |f y| ≤ D := fun y hy => (hf.abs_le_dist_of_eq_zero h0 y).trans
    (Finset.single_le_sum (f := fun y => dist y x₀) (fun _ _ => dist_nonneg) hy)
  -- the function `f` is compared with the interpolation of its values on the support of `μ`
  have hpt (x : X) : f x ≤ ∑ y ∈ S, tent s y x * f y + (D / s + 1) * infDist x S := by
    obtain ⟨y, hy, hxy⟩ := exists_infDist_eq μ x
    rw [← hS] at hxy hy
    have hfx : f x ≤ f y + dist x y := by
      have := (le_abs_self _).trans (hf.dist_le_mul x y)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have hfy := (abs_le.1 (hfD y hy)).2
    rw [hxy]
    rcases lt_or_ge (dist x y) s with hlt | hge
    · have hpos : 0 < tent s y x := lt_tent_of_dist_lt hs (by simpa using hlt)
      have htent : tent s y x = 1 - dist x y / s :=
        max_eq_right (sub_nonneg.2 ((div_le_one hs).2 hlt.le))
      rw [h.sum_tent_mul hy hpos, htent]
      have h1 : f y * (dist x y / s) ≤ D * (dist x y / s) :=
        mul_le_mul_of_nonneg_right hfy (by positivity)
      have h2 : D / s * dist x y = D * (dist x y / s) := by ring
      linarith
    · have hzero : ∑ z ∈ S, tent s z x * f z = 0 := Finset.sum_eq_zero fun z hz => by
        have h1 : s ≤ dist x z := hge.trans (hxy ▸ infDist_le_dist_of_mem hz)
        have h2 : tent s z x = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hs).2 h1))
        rw [h2, zero_mul]
      have h1 : D * 1 ≤ D * (dist x y / s) :=
        mul_le_mul_of_nonneg_left ((one_le_div hs).2 hge) hD
      have h2 : D / s * dist x y = D * (dist x y / s) := by ring
      rw [hzero]
      linarith
  have hsum : ∑ y ∈ S, linearExt (tent s y) ν ≤ 1 := by
    rw [← linearExt_finsetSum]
    refine (linearExt_mono (g := fun _ => 1) ν fun x _ => ?_).trans_eq (linearExt_const _ _)
    by_cases hx : ∃ y ∈ S, 0 < tent s y x
    · obtain ⟨y, hy, hxy⟩ := hx
      rw [h.sum_tent hy hxy]
      exact tent_le_one hs y x
    · push Not at hx
      exact (Finset.sum_nonpos hx).trans zero_le_one
  have h1 : linearExt f ν ≤ ∑ y ∈ S, linearExt (tent s y) ν * f y + (D / s + 1) * ε := by
    refine (linearExt_mono ν fun x _ => hpt x).trans ?_
    rw [linearExt_add, linearExt_const_mul, linearExt_finsetSum]
    refine add_le_add (Finset.sum_le_sum fun y _ => ?_)
      (mul_le_mul_of_nonneg_left hν.1.le (by positivity))
    rw [show (fun x => tent s y x * f y) = fun x => f y * tent s y x from
      funext fun x => mul_comm _ _, linearExt_const_mul, mul_comm]
  have h2 : ∑ y ∈ S, linearExt (tent s y) ν * f y - linearExt f μ ≤ 2 * D * ε := by
    have h3 : linearExt f μ = ∑ y ∈ S, μ.weights y * f y := rfl
    rw [h3, ← Finset.sum_sub_distrib]
    calc ∑ y ∈ S, (linearExt (tent s y) ν * f y - μ.weights y * f y)
        ≤ ∑ y ∈ S, (linearExt (tent s y) ν - μ.weights y + 2 * ε * μ.weights y) * D := by
          refine Finset.sum_le_sum fun y hy => ?_
          have h4 := hν.2 y hy
          have h5 : 0 ≤ ε * μ.weights y := mul_nonneg h.bound_pos.le (μ.nonneg y)
          have h6 : |linearExt (tent s y) ν - μ.weights y| ≤
              linearExt (tent s y) ν - μ.weights y + 2 * ε * μ.weights y :=
            abs_le.2 ⟨by linarith, by linarith⟩
          rw [← sub_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul h6 (hfD y hy) (abs_nonneg _) ((abs_nonneg _).trans h6)
      _ = (∑ y ∈ S, linearExt (tent s y) ν - 1 + 2 * ε) * D := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_weights, mul_one]
      _ ≤ 2 * D * ε := by nlinarith
  linarith

/-- For a measure in the neighborhood of `μ` and every point `y` of the support of `μ`, the support
of the measure contains a point with `h_y > 1/2`. -/
theorem IsLocalScale.exists_half_lt_tent (h : IsLocalScale μ s ε) {ν : FiniteProbability X}
    (hν : ν ∈ nearSet μ s ε) (hy : y ∈ μ.weights.support) :
    ∃ x ∈ ν.weights.support, 1 / 2 < tent s y x := by
  classical
  by_contra hcon
  push Not at hcon
  set S := μ.weights.support
  -- on the support of `ν` the function `∑ h_z + h_y` is at most one
  have hle : ∑ z ∈ S, linearExt (tent s z) ν + linearExt (tent s y) ν ≤ 1 := by
    rw [← linearExt_finsetSum, ← linearExt_add]
    refine (linearExt_mono (g := fun _ => 1) ν fun x hx => ?_).trans_eq (linearExt_const _ _)
    have hyx := hcon x hx
    by_cases hx : ∃ z ∈ S, 0 < tent s z x
    · obtain ⟨z, hz, hxz⟩ := hx
      rw [h.sum_tent hz hxz]
      by_cases hzy : y = z
      · subst hzy
        linarith
      · rw [h.tent_eq_zero hz hy hzy hxz, add_zero]
        exact tent_le_one h.pos z x
    · push Not at hx
      linarith [Finset.sum_nonpos hx]
  have h1 : (1 - ε) * 1 ≤ ∑ z ∈ S, linearExt (tent s z) ν := by
    refine (congrArg _ (sum_weights μ).symm).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => (hν.2 z hz).le
  have h2 := hν.2 y hy
  have h3 := h.bound_le y hy
  nlinarith [h.bound_pos, μ.weights_le_one y]

/-! ### Moving the mass into the balls -/

/-- The function `w = min(1, 2 ∑ h_y)`. -/
def cutoff (μ : FiniteProbability X) (s : ℝ) (x : X) : ℝ :=
  min 1 (2 * ∑ y ∈ μ.weights.support, tent s y x)

theorem sum_tent_nonneg (μ : FiniteProbability X) (s : ℝ) (x : X) :
    0 ≤ ∑ y ∈ μ.weights.support, tent s y x := Finset.sum_nonneg fun y _ => tent_nonneg s y x

theorem cutoff_nonneg (μ : FiniteProbability X) (s : ℝ) (x : X) : 0 ≤ cutoff μ s x :=
  le_min zero_le_one (mul_nonneg zero_le_two (sum_tent_nonneg μ s x))

theorem cutoff_le_one (μ : FiniteProbability X) (s : ℝ) (x : X) : cutoff μ s x ≤ 1 :=
  min_le_left _ _

theorem continuous_cutoff (μ : FiniteProbability X) (s : ℝ) : Continuous (cutoff μ s) :=
  continuous_const.min
    (continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_tent s y))

theorem cutoff_eq_one (hy : y ∈ μ.weights.support) (hx : 1 / 2 ≤ tent s y x) :
    cutoff μ s x = 1 := by
  have : tent s y x ≤ ∑ y ∈ μ.weights.support, tent s y x :=
    Finset.single_le_sum (f := fun y => tent s y x) (fun y _ => tent_nonneg s y x) hy
  exact min_eq_left (by linarith)

/-- The index set for the parts of the measure: `none` for the part that stays in place, and the
points `y` of the support of `μ` for the parts that are moved close to `y`. -/
abbrev Part (μ : FiniteProbability X) : Type _ := Option μ.weights.support

/-- The amount of mass at `x` that goes to each part. The functions add up to one. -/
def share (μ : FiniteProbability X) (s : ℝ) : Part μ → X → ℝ
  | none, x => cutoff μ s x
  | some y, x => 2 * (1 - cutoff μ s x) * tent s y.1 x + μ.weights y * (1 - cutoff μ s x) ^ 2

/-- The densities of the parts with respect to `ν`, up to a factor. -/
def density (μ : FiniteProbability X) (s : ℝ) : Part μ → X → ℝ
  | none, x => cutoff μ s x
  | some y, x => max 0 (tent s y.1 x - 1 / 2)

theorem share_nonneg (μ : FiniteProbability X) (s : ℝ) (i : Part μ) (x : X) :
    0 ≤ share μ s i x := by
  have h1 := sub_nonneg.2 (cutoff_le_one μ s x)
  cases i with
  | none => exact cutoff_nonneg μ s x
  | some y =>
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two h1) (tent_nonneg s _ x))
      (mul_nonneg (μ.nonneg _) (sq_nonneg _))

theorem sum_share_some (μ : FiniteProbability X) (s : ℝ) (x : X) :
    ∑ y : μ.weights.support, share μ s (some y) x = 1 - cutoff μ s x := by
  simp only [share, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort _ fun y => tent s y x, Finset.sum_coe_sort _ fun y => μ.weights y,
    sum_weights]
  rcases min_cases (1 : ℝ) (2 * ∑ y ∈ μ.weights.support, tent s y x) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [show cutoff μ s x = 1 from h]
    ring
  · rw [mul_right_comm, ← show cutoff μ s x = _ from h]
    ring

theorem sum_share (μ : FiniteProbability X) (s : ℝ) (x : X) :
    ∑ i, share μ s i x = 1 := by
  rw [Fintype.sum_option, sum_share_some]
  exact add_sub_cancel _ _

theorem share_le_one (μ : FiniteProbability X) (s : ℝ) (i : Part μ) (x : X) :
    share μ s i x ≤ 1 :=
  (Finset.single_le_sum (f := fun i => share μ s i x) (fun i _ => share_nonneg μ s i x)
    (Finset.mem_univ i)).trans_eq (sum_share μ s x)

theorem continuous_share (μ : FiniteProbability X) (s : ℝ) (i : Part μ) :
    Continuous (share μ s i) := by
  have h1 := continuous_cutoff μ s
  cases i with
  | none => exact h1
  | some y =>
    have h2 := continuous_tent s (y : X)
    exact ((continuous_const.mul (continuous_const.sub h1)).mul h2).add
      (continuous_const.mul ((continuous_const.sub h1).pow 2))

theorem density_nonneg (μ : FiniteProbability X) (s : ℝ) (i : Part μ) (x : X) :
    0 ≤ density μ s i x := by
  cases i with
  | none => exact cutoff_nonneg μ s x
  | some y => exact le_max_left _ _

theorem density_le_one (hs : 0 < s) (i : Part μ) (x : X) : density μ s i x ≤ 1 := by
  cases i with
  | none => exact cutoff_le_one μ s x
  | some y => exact max_le zero_le_one (by linarith [tent_le_one hs (y : X) x])

theorem continuous_density (μ : FiniteProbability X) (s : ℝ) (i : Part μ) :
    Continuous (density μ s i) := by
  cases i with
  | none => exact continuous_cutoff μ s
  | some y => exact continuous_const.max ((continuous_tent s (y : X)).sub continuous_const)

theorem half_lt_tent_of_density_pos {y : μ.weights.support} (h : 0 < density μ s (some y) x) :
    1 / 2 < tent s y.1 x := by
  rcases lt_max_iff.1 h with h | h
  · exact absurd h (lt_irrefl _)
  · linarith

/-- The densities are positive only in the balls of radius `s` around the support of `μ`. -/
theorem exists_dist_lt_of_density_pos (hs : 0 < s) {i : Part μ} (h : 0 < density μ s i x) :
    ∃ y ∈ μ.weights.support, dist x y < s := by
  cases i with
  | none =>
    have h1 : 0 < ∑ y ∈ μ.weights.support, tent s y x := by
      have := (lt_min_iff.1 h).2
      linarith
    obtain ⟨y, hy, hxy⟩ := (Finset.sum_pos_iff_of_nonneg fun y _ => tent_nonneg s y x).1 h1
    exact ⟨y, hy, by simpa using dist_lt_of_lt_tent hs le_rfl hxy⟩
  | some y =>
    refine ⟨y, y.2, ?_⟩
    have := dist_lt_of_lt_tent hs (by norm_num) (half_lt_tent_of_density_pos h)
    linarith

theorem IsLocalScale.linearExt_density_pos (h : IsLocalScale μ s ε) {ν : FiniteProbability X}
    (hν : ν ∈ nearSet μ s ε) (i : Part μ) : 0 < linearExt (density μ s i) ν := by
  refine (linearExt_pos_iff (density_nonneg μ s i) ν).2 ?_
  cases i with
  | none =>
    obtain ⟨y, hy⟩ := μ.support_nonempty
    obtain ⟨x, hx, hxy⟩ := h.exists_half_lt_tent hν hy
    exact ⟨x, hx, zero_lt_one.trans_eq (cutoff_eq_one hy hxy.le).symm⟩
  | some y =>
    obtain ⟨x, hx, hxy⟩ := h.exists_half_lt_tent hν y.2
    exact ⟨x, hx, lt_max_of_lt_right (sub_pos.2 hxy)⟩

/-- The measure `ν₁` for a measure `ν` in the neighborhood of `μ`: the mass `(1 - w) ν` is moved to
the points of the support of `ν` with `h_y > 1/2` for some point `y` of the support of `μ`. -/
def gather (h : IsLocalScale μ s ε) (ν : nearSet μ s ε) : FiniteProbability X :=
  convexSum Finset.univ (fun i => linearExt (share μ s i) ν)
    (fun i => withWeight ν (density μ s i) (density_nonneg μ s i) (h.linearExt_density_pos ν.2 i))
    (fun i _ => linearExt_nonneg _ fun x _ => share_nonneg μ s i x) <| by
      rw [← linearExt_finsetSum]
      simp only [sum_share, linearExt_const]

variable (h : IsLocalScale μ s ε)

theorem exists_of_mem_support_gather {ν : nearSet μ s ε}
    (hx : x ∈ (gather h ν).weights.support) :
    x ∈ ν.1.weights.support ∧ ∃ y ∈ μ.weights.support, dist x y < s := by
  obtain ⟨i, -, -, hi⟩ := exists_mem_support_of_mem_support_convexSum hx
  obtain ⟨h1, h2⟩ := mem_support_withWeight.1 hi
  exact ⟨h1, exists_dist_lt_of_density_pos h.pos h2⟩

/-- The integral with respect to `ν₁` is the sum of `∫ w f dν` and of the integrals over the moved
parts. -/
theorem linearExt_gather (ν : nearSet μ s ε) (f : X → ℝ) :
    linearExt f (gather h ν) = linearExt (fun x => cutoff μ s x * f x) ν +
      ∑ y : μ.weights.support, linearExt (share μ s (some y)) ν *
        linearExt f (withWeight ν (density μ s (some y)) (density_nonneg μ s _)
          (h.linearExt_density_pos ν.2 _)) := by
  rw [gather, linearExt_convexSum, Fintype.sum_option]
  congr 1
  rw [linearExt_withWeight, ← mul_assoc]
  exact (congrArg (· * _) (mul_inv_cancel₀ (h.linearExt_density_pos ν.2 none).ne')).trans
    (one_mul _)

/-- The integrals of the functions `h_y` do not decrease. -/
theorem linearExt_tent_le_gather (ν : nearSet μ s ε) (hy : y ∈ μ.weights.support) :
    linearExt (tent s y) ν ≤ linearExt (tent s y) (gather h ν) := by
  rw [linearExt_gather]
  set R := fun z : μ.weights.support => withWeight ν.1 (density μ s (some z)) (density_nonneg μ s _)
    (h.linearExt_density_pos ν.2 _)
  have h0 (z : μ.weights.support) : 0 ≤ linearExt (share μ s (some z)) ν.1 :=
    linearExt_nonneg _ fun x _ => share_nonneg μ s _ x
  have h1 : 1 / 2 ≤ linearExt (tent s y) (R ⟨y, hy⟩) := by
    rw [← linearExt_const (1 / 2) (R ⟨y, hy⟩)]
    exact linearExt_mono _ fun x hx =>
      (half_lt_tent_of_density_pos (mem_support_withWeight.1 hx).2).le
  have h2 : linearExt (fun x => (1 - cutoff μ s x) * tent s y x) ν.1 ≤
      linearExt (share μ s (some ⟨y, hy⟩)) ν.1 * (1 / 2) := by
    rw [mul_comm, ← linearExt_const_mul]
    refine linearExt_mono _ fun x _ => ?_
    have : 0 ≤ μ.weights y * (1 - cutoff μ s x) ^ 2 := mul_nonneg (μ.nonneg y) (sq_nonneg _)
    simp only [share]
    linarith
  have h3 : linearExt (share μ s (some ⟨y, hy⟩)) ν.1 * linearExt (tent s y) (R ⟨y, hy⟩) ≤
      ∑ z, linearExt (share μ s (some z)) ν.1 * linearExt (tent s y) (R z) :=
    Finset.single_le_sum (f := fun z => linearExt (share μ s (some z)) ν.1 *
      linearExt (tent s y) (R z)) (fun z _ => mul_nonneg (h0 z)
        (linearExt_nonneg _ fun x _ => tent_nonneg s y x)) (Finset.mem_univ _)
  have h4 : linearExt (tent s y) ν.1 = linearExt (fun x => cutoff μ s x * tent s y x) ν.1 +
      linearExt (fun x => (1 - cutoff μ s x) * tent s y x) ν.1 := by
    rw [← linearExt_add]
    exact congrArg (fun φ => linearExt φ ν.1) (funext fun x => by ring)
  rw [h4]
  exact add_le_add le_rfl
    (h2.trans ((mul_le_mul_of_nonneg_left h1 (h0 _)).trans h3))

/-- The integral of the distance to the support of `μ` does not increase. -/
theorem linearExt_infDist_gather_le (ν : nearSet μ s ε) :
    linearExt (fun x => infDist x μ.weights.support) (gather h ν) ≤
      linearExt (fun x => infDist x μ.weights.support) ν.1 := by
  have hs := h.pos
  rw [linearExt_gather]
  have h1 : ∑ y : μ.weights.support, linearExt (share μ s (some y)) ν.1 *
      linearExt (fun x => infDist x μ.weights.support) (withWeight ν.1 (density μ s (some y))
        (density_nonneg μ s _) (h.linearExt_density_pos ν.2 _)) ≤
      linearExt (fun x => (s / 2) * (1 - cutoff μ s x)) ν.1 := by
    simp only [linearExt_const_mul, ← sum_share_some]
    rw [linearExt_finsetSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (linearExt_nonneg _ fun x _ => share_nonneg μ s _ x)
    refine (linearExt_mono (g := fun _ => s / 2) _ fun x hx => ?_).trans_eq (linearExt_const _ _)
    have h2 := dist_lt_of_lt_tent hs (by norm_num)
      (half_lt_tent_of_density_pos (mem_support_withWeight.1 hx).2)
    have h3 : infDist x μ.weights.support ≤ dist x y := infDist_le_dist_of_mem y.2
    linarith
  refine (add_le_add le_rfl h1).trans ?_
  rw [← linearExt_add]
  refine linearExt_mono _ fun x _ => ?_
  rcases (cutoff_le_one μ s x).eq_or_lt with hw | hw
  · simp [hw]
  · -- where `w < 1`, the distance to the support of `μ` is at least `s / 2`
    obtain ⟨y, hy, hxy⟩ := exists_infDist_eq μ x
    have h2 : s / 2 ≤ infDist x μ.weights.support := by
      rw [hxy]
      by_contra hlt
      exact hw.ne (cutoff_eq_one hy (lt_tent_of_dist_lt hs (by linarith)).le)
    nlinarith

theorem gather_mem_nearSet (ν : nearSet μ s ε) : gather h ν ∈ nearSet μ s ε :=
  ⟨(linearExt_infDist_gather_le h ν).trans_lt ν.2.1,
    fun _ hy => (ν.2.2 _ hy).trans_le (linearExt_tent_le_gather h ν hy)⟩

theorem gather_self : gather h ⟨μ, h.self_mem_nearSet⟩ = μ := by
  have hw : ∀ x ∈ μ.weights.support, cutoff μ s x = 1 := fun x hx =>
    cutoff_eq_one hx (by rw [tent_self]; norm_num)
  have h0 (y : μ.weights.support) : linearExt (share μ s (some y)) μ = 0 := by
    rw [linearExt_congr (g := fun _ => 0) μ fun x hx => by simp [share, hw x hx], linearExt_const]
  have h1 : linearExt (share μ s none) μ = 1 := by
    rw [linearExt_congr (f := share μ s none) (g := fun _ => 1) μ hw, linearExt_const]
  refine FiniteProbability.ext ?_
  rw [gather, weights_convexSum, Fintype.sum_option]
  simp only [h0, h1, zero_smul, Finset.sum_const_zero, add_zero, one_smul]
  exact congrArg _ (withWeight_eq_self (w := density μ s none) _ _ hw)

theorem continuous_gather : Continuous (gather h) := by
  obtain ⟨x₀, -⟩ := μ.support_nonempty
  rw [(isometry_dualEmbedding x₀).isEmbedding.continuous_iff]
  have hc (i : Part μ) : Continuous fun ν : nearSet μ s ε => linearExt (share μ s i) ν.1 :=
    continuous_linearExt_of_abs_le (x₀ := x₀) continuous_subtype_val
      ((continuous_share μ s i).comp continuous_snd) fun _ x => by
        rw [abs_of_nonneg (share_nonneg μ s i x)]
        exact (share_le_one μ s i x).trans (one_le_radialWeight x₀ x)
  have hr (i : Part μ) : Continuous fun ν : nearSet μ s ε => withWeight ν.1 (density μ s i)
      (density_nonneg μ s i) (h.linearExt_density_pos ν.2 i) :=
    continuous_withWeight continuous_subtype_val (w := fun _ => density μ s i)
      ((continuous_density μ s i).comp continuous_snd) (fun _ => density_nonneg μ s i)
      (fun _ => density_le_one h.pos i) fun ν => h.linearExt_density_pos ν.2 i
  refine (continuous_finsetSum Finset.univ fun i _ => (hc i).smul
    ((isometry_dualEmbedding x₀).continuous.comp (hr i))).congr fun ν => ?_
  ext f
  simp [gather, linearExt_convexSum]

/-- For every `δ > 0` the measure `μ` has scales `s` and `ε` such that `s < δ` and the neighborhood
lies in the ball of radius `δ'` around `μ`. -/
theorem exists_isLocalScale (μ : FiniteProbability X) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ s ε, IsLocalScale μ s ε ∧ s < δ ∧ nearSet μ s ε ⊆ ball μ δ' := by
  obtain ⟨s, hs, hsδ, hsep⟩ : ∃ s : ℝ, 0 < s ∧ s < δ ∧ ∀ y ∈ μ.weights.support,
      ∀ z ∈ μ.weights.support, y ≠ z → 2 * s ≤ dist y z := by
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ y ∈ μ.weights.support, ∀ z ∈ μ.weights.support,
        y ≠ z → 2 * s ≤ dist y z := by
      refine (eventually_all_finset _).2 fun y _ => (eventually_all_finset _).2 fun z _ => ?_
      by_cases hyz : y = z
      · exact .of_forall fun _ h => absurd hyz h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hyz))] with s hs _
        linarith [hs.2]
    obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨s, h3.1, h3.2, h2⟩
  obtain ⟨C, hC, hball⟩ := dist_le_of_mem_nearSet μ hs
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ μ.weights.support, ε ≤ μ.weights y / 2 :=
    (eventually_all_finset _).2 fun y hy => by
      filter_upwards [Ioo_mem_nhdsGT (half_pos (weights_pos hy))] with ε hε using hε.2.le
  obtain ⟨ε, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (div_pos hδ' hC))).exists
  have h4 : IsLocalScale μ s ε := ⟨hs, hsep, h3.1, h2⟩
  refine ⟨s, ε, h4, hsδ, fun ν hν => (hball ε h4 ν hν).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hC).1 h3.2

end LocalContraction

end TopComb
