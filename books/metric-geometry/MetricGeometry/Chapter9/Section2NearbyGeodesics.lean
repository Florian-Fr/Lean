module

public import MetricGeometry.Chapter9.Section1CombTree
public import TopComb.HadamardSpaces.Overview
public import TopComb.MetricAngles.Overview
public import TopComb.LengthSpaces.CartanHadamard

/-!
# Chapter 9, Section 2: geodesics near a given geodesic

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 326–328: 9.2.4–9.2.7.

A constant-speed geodesic `[0, 1] → X` is a curve with `IsConstSpeedGeodesicOn c γ (Icc 0 1)` for a
speed `c`. The convexity radius of a set is the infimum of `convexityRadius 0` over its points, with
values in `[0, ∞]`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.NormalBalls
  TopComb.MetricAngles
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {γ α β : ℝ → X} {c a b r : ℝ}

/-- A geodesic of constant speed on `[0, 1]` is a shortest path on all intervals of some fixed
length. -/
theorem exists_isWindowGeodesic_of_constSpeed (hγ : IsConstSpeedGeodesicOn c γ (Icc 0 1)) :
    ∃ h > 0, IsWindowGeodesic h c γ 1 := by
  choose! ε hε h using hγ
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun t : Icc (0 : ℝ) 1 => ball (t : ℝ) (ε t)) isCompact_Icc (fun t => isOpen_ball)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hε t ht)⟩
  refine ⟨δ / 2, half_pos hδ, fun u hu v hv huv => ?_⟩
  obtain ⟨t, ht⟩ := hleb u hu
  rw [Real.ball_eq_Ioo] at ht
  have hv' : v ∈ ball u δ := by
    rw [mem_ball, dist_comm, Real.dist_eq]; linarith
  rw [← Real.ball_eq_Ioo] at ht
  have h1 := ht (mem_ball_self hδ)
  have h2 := ht hv'
  rw [Real.ball_eq_Ioo] at h1 h2
  exact h t t.2 u ⟨hu, h1⟩ v ⟨hv, h2⟩

theorem isConstSpeedGeodesicOn_of_window {h : ℝ} (hh : 0 < h) (hγ : IsWindowGeodesic h c γ 1) :
    IsConstSpeedGeodesicOn c γ (Icc 0 1) := fun t _ => by
  refine ⟨h / 2, half_pos hh, fun u hu v hv => hγ u hu.1 v hv.1 (abs_le.2 ⟨?_, ?_⟩)⟩
  · linarith [hu.2.1, hv.2.2]
  · linarith [hu.2.2, hv.2.1]

/-- If `r` is less than the convexity radius of `K`, the balls of radius `r` about the points of `K`
are convex regions. -/
theorem isConvexRegion_ball_of_lt_convexityRadius {K : Set X} (hr : 0 < r)
    (h : ENNReal.ofReal r < ⨅ p ∈ K, convexityRadius 0 p) {p : X} (hp : p ∈ K) :
    IsConvexRegion (ball p r) :=
  isConvexRegion_of_isNormalRegion (isNormalBall_of_lt_convexityRadius hr
    (h.trans_le (iInf₂_le p hp))).isNormalRegion

/-- **Remark 9.2.5** (p. 326): the geodesic with the end point `q` near `γ 1` depends continuously
on `q`. More precisely, for two geodesics `α`, `β` from `γ 0` at distance less than `r` from `γ`,
where `r` is less than the convexity radius of `γ`, one has `d(α t, β t) ≤ t d(α 1, β 1)`. So the
uniform distance of `α` and `β` is the distance of the end points. -/
theorem remark_9_2_5 (hr : 0 < r)
    (hconv : ENNReal.ofReal r < ⨅ p ∈ γ '' Icc 0 1, convexityRadius 0 p)
    (hα : IsConstSpeedGeodesicOn a α (Icc 0 1)) (hβ : IsConstSpeedGeodesicOn b β (Icc 0 1))
    (h0 : α 0 = β 0) (hαγ : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (α t) < r)
    (hβγ : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (β t) < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (α t) (β t) ≤ t * dist (α 1) (β 1) := by
  obtain ⟨h, hh, wα⟩ := exists_isWindowGeodesic_of_constSpeed hα
  obtain ⟨h', hh', wβ⟩ := exists_isWindowGeodesic_of_constSpeed hβ
  have := wα.dist_le wβ hh hh' one_pos (fun s hs => ⟨ball (γ s) r, isOpen_ball,
    isConvexRegion_ball_of_lt_convexityRadius hr hconv (mem_image_of_mem γ hs),
    by rw [mem_ball']; exact hαγ s hs, by rw [mem_ball']; exact hβγ s hs⟩) ht
  simpa [h0] using this

/-- **Lemma 9.2.4** (p. 326): let `X` be a complete space of nonpositive curvature, `γ` a
constant-speed geodesic on `[0, 1]`, and let `r > 0` be less than the convexity radius of
`γ([0, 1])`. Then for every `q` in the ball of radius `r` about `γ 1` there is a unique
constant-speed geodesic `α` on `[0, 1]` from `γ 0` to `q` with `|γ t, α t| < r` for all `t`. In the
book the space is also locally compact, and `10 r` is less than the convexity radius. -/
theorem lemma_9_2_4 [CompleteSpace X] [CurvatureLE 0 X]
    (hγ : IsConstSpeedGeodesicOn c γ (Icc 0 1)) (hr : 0 < r)
    (hconv : ENNReal.ofReal r < ⨅ p ∈ γ '' Icc 0 1, convexityRadius 0 p) {q : X}
    (hq : q ∈ ball (γ 1) r) :
    ∃ α : ℝ → X, ((∃ a, IsConstSpeedGeodesicOn a α (Icc 0 1)) ∧ α 0 = γ 0 ∧ α 1 = q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (α t) < r) ∧
      ∀ β : ℝ → X, (∃ b, IsConstSpeedGeodesicOn b β (Icc 0 1)) → β 0 = γ 0 → β 1 = q →
        (∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (β t) < r) → EqOn β α (Icc 0 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  suffices H : ∃ α : ℝ → X, (∃ a, IsConstSpeedGeodesicOn a α (Icc 0 1)) ∧ α 0 = γ 0 ∧ α 1 = q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (α t) < r by
    obtain ⟨α, hα⟩ := H
    refine ⟨α, hα, fun β ⟨b, hb⟩ b0 b1 hβ t ht => ?_⟩
    obtain ⟨⟨a, ha⟩, a0, a1, hα⟩ := hα
    have := remark_9_2_5 hr hconv hb ha (b0.trans a0.symm) hβ hα ht
    rw [b1, a1, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  -- the given geodesic as a point of the space of geodesics
  have hloc := CurvatureLE.exists_isConvexRegion (X := X) (κ := 0) le_rfl
  have := completeSpace_geodesicsFrom hloc (γ 0)
  obtain ⟨h, hh, w⟩ := exists_isWindowGeodesic_of_constSpeed hγ
  let γ' : C(unitInterval, X) := ⟨fun t => γ t,
    (w.continuousOn hh).comp_continuous continuous_subtype_val fun t => t.2⟩
  have hγ' : γ' ∈ geodesicsFrom (γ 0) :=
    ⟨rfl, h, hh, c, w.congr fun t ht => IccExtend_of_mem _ _ ht⟩
  -- the shortest path from `γ 1` to `q` and its lift
  obtain ⟨τ, hτ⟩ := (isConvexRegion_ball_of_lt_convexityRadius hr hconv
    (mem_image_of_mem γ h11)).exists_isGeodesicSegment _ (mem_ball_self hr) _ hq
  obtain ⟨τ', s1, s2, s3, -⟩ := exists_isShortestOn hτ
  obtain ⟨g, g0, g1, g2⟩ := (isMetricLocalIsometry_eval hloc (γ 0)).exists_lift
    (e := ⟨γ', hγ'⟩) dist_nonneg (fun u hu v hv => (s1 u hu v hv).le) s2.symm
  have hd : (0 : ℝ) ∈ Icc 0 (dist (γ 1) q) := ⟨le_rfl, dist_nonneg⟩
  have hd' : dist (γ 1) q ∈ Icc 0 (dist (γ 1) q) := ⟨dist_nonneg, le_rfl⟩
  have hdist : dist (g 0) (g (dist (γ 1) q)) < r := by
    refine (g2 _ hd _ hd').trans_lt ?_
    rw [zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    rwa [mem_ball'] at hq
  obtain ⟨h', hh', w'⟩ := exists_isWindowGeodesic (g (dist (γ 1) q))
  refine ⟨IccExtend zero_le_one (g (dist (γ 1) q)).1, ⟨_, isConstSpeedGeodesicOn_of_window hh' w'⟩,
    ?_, ?_, fun t ht => ?_⟩
  · rw [IccExtend_of_mem _ _ h01]
    exact (g (dist (γ 1) q)).2.1
  · rw [IccExtend_of_mem _ _ h11]
    exact (g1 _ hd').trans s3
  · rw [IccExtend_of_mem _ _ ht]
    rw [g0] at hdist
    exact (ContinuousMap.dist_apply_le_dist (f := γ') (g := (g (dist (γ 1) q)).1) ⟨t, ht⟩).trans_lt
      hdist

/-! ### Broken geodesics with the least sum of squares -/

/-- The broken geodesics near `γ` with `N` pieces from `γ 0` to `q`: sequences of vertices `a₀`, …,
`a_N` with `|aᵢ, γ (i/N)| ≤ r`. -/
def brokenGeodesicsNear (γ : ℝ → X) (N : ℕ) (r : ℝ) (q : X) : Set (ℕ → X) :=
  {a | a 0 = γ 0 ∧ a N = q ∧ ∀ i ≤ N, dist (a i) (γ (i / N)) ≤ r}

/-- **Remark 9.2.6** (p. 328), existence: in a complete locally compact length space the sum of the
squares `∑ |aᵢ aᵢ₊₁|²` has a minimum on the set of broken geodesics near `γ`, for `q` at distance at
most `r` from `γ 1`. -/
theorem remark_9_2_6_exists [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X] {N : ℕ}
    (hN : 0 < N) (hr : 0 ≤ r) {q : X} (hq : dist q (γ 1) ≤ r) :
    ∃ a ∈ brokenGeodesicsNear γ N r q, ∀ b ∈ brokenGeodesicsNear γ N r q,
      ∑ i ∈ Finset.range N, dist (a i) (a (i + 1)) ^ 2 ≤
        ∑ i ∈ Finset.range N, dist (b i) (b (i + 1)) ^ 2 := by
  have := properSpace_of_completeSpace (X := X)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set K : Set (ℕ → X) := (univ.pi fun i => if i ≤ N then closedBall (γ (i / N)) r else {γ 0}) ∩
    {a | a 0 = γ 0 ∧ a N = q} with hK
  have hKc : IsCompact K := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ((isClosed_eq (continuous_apply 0)
      continuous_const).inter (isClosed_eq (continuous_apply N) continuous_const))
    split_ifs
    · exact isCompact_closedBall _ _
    · exact isCompact_singleton
  have hcut {b : ℕ → X} (hb : b ∈ brokenGeodesicsNear γ N r q) :
      (fun i => if i ≤ N then b i else γ 0) ∈ K := by
    refine ⟨fun i _ => ?_, ?_, ?_⟩
    · by_cases h : i ≤ N
      · simpa [h] using hb.2.2 i h
      · simp [h]
    · simpa using hb.1
    · simpa using hb.2.1
  have hne : K.Nonempty := by
    refine ⟨_, hcut (b := fun i => if i = N then q else γ (i / N)) ⟨?_, by simp, fun i _ => ?_⟩⟩
    · simp [hN.ne]
    · by_cases h : i = N
      · simpa [h, div_self hN'] using hq
      · simpa [h] using hr
  obtain ⟨a, ha, hmin⟩ := hKc.exists_isMinOn hne
    (f := fun a : ℕ → X => ∑ i ∈ Finset.range N, dist (a i) (a (i + 1)) ^ 2)
    (Continuous.continuousOn (by fun_prop))
  refine ⟨a, ⟨ha.2.1, ha.2.2, fun i hi => ?_⟩, fun b hb => (hmin (hcut hb)).trans_eq ?_⟩
  · have := ha.1 i (mem_univ i)
    simpa [hi] using this
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [hi'.le, Nat.succ_le_iff.2 hi', ite_true]

private theorem speed_nonneg {h : ℝ} (hh : 0 < h) (w : IsWindowGeodesic h c γ 1) : 0 ≤ c := by
  have hm : 0 < min h 1 := lt_min hh one_pos
  have := w 0 ⟨le_rfl, zero_le_one⟩ (min h 1) ⟨hm.le, min_le_right _ _⟩
    (by rw [zero_sub, abs_neg, abs_of_pos hm]; exact min_le_left _ _)
  rw [zero_sub, abs_neg, abs_of_pos hm] at this
  exact nonneg_of_mul_nonneg_left (this ▸ dist_nonneg) hm

/-- A piece of a geodesic in an open convex region is a shortest path. -/
private theorem isGeodesicSegment_piece {h : ℝ} (hh : 0 < h) (w : IsWindowGeodesic h c γ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) {U : Set X} (hUo : IsOpen U)
    (hU : IsConvexRegion U) (hm : MapsTo γ (Icc s t) U) :
    IsGeodesicSegment (fun x => γ (s + x * (t - s))) (γ s) (γ t) := by
  have h1 := (w.comp_add hs (b := t - s) (by linarith)).of_mapsTo hh (sub_pos.2 hst) hUo hU
    fun x hx => hm ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := h1.isGeodesicSegment le_rfl (sub_pos.2 hst).le le_rfl (by rw [sub_zero])
  simpa using h2

/-- If two sequences agree except at `i` and `i + 1`, sums are compared by these two terms. -/
private theorem two_terms_le {N i : ℕ} (hi : i + 2 ≤ N) {f g : ℕ → ℝ}
    (hfg : ∀ j, j ≠ i → j ≠ i + 1 → f j = g j)
    (h : ∑ j ∈ Finset.range N, f j ≤ ∑ j ∈ Finset.range N, g j) :
    f i + f (i + 1) ≤ g i + g (i + 1) := by
  have h1 : ∑ j ∈ Finset.range N, (g j - f j) = (g i - f i) + (g (i + 1) - f (i + 1)) := by
    rw [← Finset.sum_pair (f := fun j => g j - f j) (by simp : i ≠ i + 1)]
    refine (Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      exact Finset.mem_range.2 (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hfg j hj.1 hj.2, sub_self]
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-- Shortest paths of the same length `e` with `|aᵢ aᵢ₊₂| = 2 e` form a geodesic. -/
private theorem exists_window_of_midpoints {N : ℕ} (hN : 0 < N) {a : ℕ → X} {e : ℝ}
    (hseg : ∀ i < N, ∃ σ : ℝ → X, IsGeodesicSegment σ (a i) (a (i + 1)))
    (he : ∀ i < N, dist (a i) (a (i + 1)) = e)
    (h2 : ∀ i, i + 2 ≤ N → dist (a i) (a (i + 2)) = 2 * e) :
    ∃ α : ℝ → X, IsWindowGeodesic (1 / N) (e * N) α 1 ∧ (∀ i ≤ N, α (i / N) = a i) ∧
      ∀ i < N, IsGeodesicSegment (fun x => α (i / N + x * ((i + 1) / N - i / N))) (a i)
        (a (i + 1)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : ∀ i, ∃ σ : ℝ → X, σ 0 = a i ∧ (i < N → IsGeodesicSegment σ (a i) (a (i + 1))) := by
    intro i
    by_cases h : i < N
    · obtain ⟨σ, hσ⟩ := hseg i h
      exact ⟨σ, hσ.source, fun _ => hσ⟩
    · exact ⟨fun _ => a i, rfl, fun h' => absurd h' h⟩
  choose σ hσ0 hσ using this
  set A : ℝ → X := fun u => σ ⌊u⌋₊ (u - ⌊u⌋₊) with hA
  have hAi (i : ℕ) : A i = a i := by simp [hA, hσ0]
  -- the value on a piece
  have hF {i : ℕ} (hi : i < N) {u : ℝ} (hu : u ∈ Icc (i : ℝ) (i + 1)) : A u = σ i (u - i) := by
    rcases hu.2.lt_or_eq with h | rfl
    · have : ⌊u⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hu.1)).2 ⟨hu.1, h⟩
      rw [hA]; simp only [this]
    · have := hAi (i + 1)
      push_cast at this
      rw [this, add_sub_cancel_left, (hσ i hi).target]
  have hG {i : ℕ} (hi : i < N) {u v : ℝ} (hu : u ∈ Icc (i : ℝ) (i + 1))
      (hv : v ∈ Icc (i : ℝ) (i + 1)) : dist (A u) (A v) = e * |u - v| := by
    rw [hF hi hu, hF hi hv, (hσ i hi).dist_eq _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _
      ⟨by linarith [hv.1], by linarith [hv.2]⟩, he i hi, sub_sub_sub_cancel_right, mul_comm]
  have hW {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) (h : v - u ≤ 1) :
      dist (A u) (A v) = e * (v - u) := by
    rcases huv.eq_or_lt with rfl | huv'
    · simp
    set i := ⌊u⌋₊
    have i1 : (i : ℝ) ≤ u := Nat.floor_le hu
    have i2 : u < i + 1 := Nat.lt_floor_add_one u
    have hi : i < N := by exact_mod_cast i1.trans_lt (huv'.trans_le hv)
    rcases le_or_gt v (i + 1) with h' | h'
    · rw [hG hi ⟨i1, i2.le⟩ ⟨by linarith, h'⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
    · have hi2 : i + 2 ≤ N := by
        have : ((i + 1 : ℕ) : ℝ) < N := by push_cast; exact h'.trans_le hv
        exact Nat.succ_le_iff.2 (by exact_mod_cast this)
      have hi1 : i + 1 < N := by omega
      have c1 : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
      have k1 := hG hi ⟨i1, i2.le⟩ (v := i + 1) ⟨by linarith, le_rfl⟩
      have k2 := hG hi1 (u := i + 1) (v := v) ⟨by rw [c1], by rw [c1]; linarith⟩
        ⟨by rw [c1]; exact h'.le, by rw [c1]; linarith⟩
      have k3 := hG hi (u := i) (v := u) ⟨le_rfl, by linarith⟩ ⟨i1, i2.le⟩
      have k4 := hG hi1 (u := v) (v := i + 2) ⟨by rw [c1]; exact h'.le, by rw [c1]; linarith⟩
        ⟨by rw [c1]; linarith, by rw [c1]; linarith⟩
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at k1 k2 k3 k4
      have k5 := h2 i hi2
      have c2 := hAi (i + 2)
      push_cast at c2
      rw [← hAi i, ← c2] at k5
      refine le_antisymm ?_ ?_
      · linarith [dist_triangle (A u) (A (i + 1)) (A v)]
      · linarith [dist_triangle4 (A i) (A u) (A v) (A (i + 2))]
  refine ⟨fun t => A (t * N), fun u hu v hv huv => ?_, fun i _ => ?_, fun i hi => ?_⟩
  · have key {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv' : u ≤ v)
        (huv : |u - v| ≤ 1 / N) : dist (A (u * N)) (A (v * N)) = e * N * |u - v| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv')] at huv ⊢
      rw [hW (mul_nonneg hu.1 hN'.le) (mul_le_mul_of_nonneg_right huv' hN'.le)
        (mul_le_of_le_one_left hN'.le hv.2) (by rw [← sub_mul]; exact (le_div_iff₀ hN').1 huv)]
      ring
    rcases le_total u v with h | h
    · exact key hu hv h huv
    · rw [dist_comm, abs_sub_comm]
      exact key hv hu h (by rwa [abs_sub_comm])
  · simp only [div_mul_cancel₀ _ hN'.ne']
    exact hAi i
  · refine ⟨?_, ?_, fun s hs t ht => ?_⟩
    · simp only [zero_mul, add_zero, div_mul_cancel₀ _ hN'.ne']
      exact hAi i
    · have := hAi (i + 1)
      push_cast at this
      simp only [one_mul, add_sub_cancel, div_mul_cancel₀ _ hN'.ne']
      exact this
    · have k (x : ℝ) : ((i : ℝ) / N + x * ((i + 1) / N - i / N)) * N = i + x := by
        field_simp
        ring
      simp only [k]
      rw [hG hi ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        he i hi, add_sub_add_left_eq_sub, mul_comm]

/-- **Remark 9.2.6** (p. 328): let `10 r` be less than the convexity radius of the geodesic `γ`, and
let the pieces of `γ` of length `1 / N` be shorter than `r`. If a broken geodesic `a₀ … a_N` near
`γ` minimizes the sum of the squares `∑ |aᵢ aᵢ₊₁|²`, then every vertex `aᵢ₊₁` is a midpoint of
`aᵢ` and `aᵢ₊₂`. Hence it is a constant-speed geodesic `α` with `α (i / N) = aᵢ`, and it stays at
distance at most `r` from `γ`. -/
theorem remark_9_2_6 (hγ : IsConstSpeedGeodesicOn c γ (Icc 0 1)) (hr : 0 < r)
    (hconv : ENNReal.ofReal (10 * r) < ⨅ p ∈ γ '' Icc 0 1, convexityRadius 0 p) {N : ℕ}
    (hN : 0 < N) (hNr : c / N < r) {q : X} {a : ℕ → X} (ha : a ∈ brokenGeodesicsNear γ N r q)
    (hmin : ∀ b ∈ brokenGeodesicsNear γ N r q, ∑ i ∈ Finset.range N, dist (a i) (a (i + 1)) ^ 2 ≤
      ∑ i ∈ Finset.range N, dist (b i) (b (i + 1)) ^ 2) :
    (∀ i, i + 2 ≤ N → dist (a i) (a (i + 1)) = dist (a i) (a (i + 2)) / 2 ∧
      dist (a (i + 1)) (a (i + 2)) = dist (a i) (a (i + 2)) / 2) ∧
      ∃ (α : ℝ → X) (d : ℝ), IsConstSpeedGeodesicOn d α (Icc 0 1) ∧ (∀ i ≤ N, α (i / N) = a i) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (α t) ≤ r := by
  obtain ⟨h, hh, w⟩ := exists_isWindowGeodesic_of_constSpeed hγ
  have hc := speed_nonneg hh w
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hI {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ N) : x / N ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hN'.le, (div_le_one hN').2 h1⟩
  have hU {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : IsConvexRegion (ball (γ x) (10 * r)) :=
    isConvexRegion_ball_of_lt_convexityRadius (by positivity) hconv (mem_image_of_mem γ hx)
  -- points of `γ` with parameters at distance at most `1 / N`
  have hstep {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : |x - y| ≤ 1 / N) :
      dist (γ x) (γ y) < r := by
    have key {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : x ≤ y)
        (hxy : |x - y| ≤ 1 / N) : dist (γ x) (γ y) < r := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hxy
      refine (w.dist_apply_le hh hx.1 h hy.2).trans_lt (lt_of_le_of_lt ?_ hNr)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hxy hc
    rcases le_total x y with h | h
    · exact key hx hy h hxy
    · rw [dist_comm]; exact key hy hx h (by rwa [abs_sub_comm])
  -- the vertices are midpoints
  have hmid (i : ℕ) (hi : i + 2 ≤ N) : dist (a i) (a (i + 1)) = dist (a i) (a (i + 2)) / 2 ∧
      dist (a (i + 1)) (a (i + 2)) = dist (a i) (a (i + 2)) / 2 := by
    have hi' : (i : ℝ) + 2 ≤ N := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have m0 := hI i0 (by linarith)
    have m1 := hI (x := i + 1) (by linarith) (by linarith)
    have m2 := hI (x := i + 2) (by linarith) hi'
    have v0 := ha.2.2 i (by omega)
    have v2 := ha.2.2 (i + 2) hi
    push_cast at v2
    set B := ball (γ ((i + 1) / N)) (10 * r)
    have hB := hU m1
    have hγB : MapsTo γ (Icc (i / N) ((i + 2) / N)) B := fun x hx => by
      have := hstep (x := x) ⟨m0.1.trans hx.1, hx.2.trans m2.2⟩ m1 (abs_le.2 ⟨by
        have := hx.1; rw [add_div]; linarith, by have := hx.2; rw [add_div] at this ⊢
                                                 have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
                                                 linarith⟩)
      exact mem_ball.2 (by linarith)
    have hlt : (i : ℝ) / N < (i + 2) / N := by gcongr; linarith
    have s1 := isGeodesicSegment_piece hh w m0.1 hlt m2.2 isOpen_ball hB hγB
    have g0 := mem_ball.1 (hγB ⟨le_rfl, hlt.le⟩)
    have a0 : a i ∈ B := by
      have := hstep m0 m1 (by rw [← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_one,
        abs_of_pos hN'])
      rw [mem_ball]; linarith [dist_triangle (a i) (γ (i / N)) (γ ((i + 1) / N))]
    have a2 : a (i + 2) ∈ B := by
      have := hstep m2 m1 (by
        rw [← sub_div, abs_div, abs_of_pos hN', show (i : ℝ) + 2 - (i + 1) = 1 by ring, abs_one])
      rw [mem_ball]; linarith [dist_triangle (a (i + 2)) (γ ((i + 2) / N)) (γ ((i + 1) / N))]
    obtain ⟨σ, hσ⟩ := hB.exists_isGeodesicSegment _ a0 _ a2
    have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have d1 := hB.dist_le _ a0 _ a2 _ (hγB ⟨le_rfl, hlt.le⟩) _ (hγB ⟨hlt.le, le_rfl⟩) σ _ hσ s1 _
      half
    rw [show (i : ℝ) / N + 1 / 2 * ((i + 2) / N - i / N) = (i + 1) / N by ring] at d1
    -- replace the vertex by the midpoint
    have hb : Function.update a (i + 1) (σ (1 / 2)) ∈ brokenGeodesicsNear γ N r q := by
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact ha.1
      · rw [Function.update_of_ne (by omega)]; exact ha.2.1
      · rcases eq_or_ne j (i + 1) with rfl | hj'
        · rw [Function.update_self]; push_cast; linarith
        · rw [Function.update_of_ne hj']; exact ha.2.2 j hj
    have hsum := two_terms_le hi (f := fun j => dist (a j) (a (j + 1)) ^ 2)
      (g := fun j => dist (Function.update a (i + 1) (σ (1 / 2)) j)
        (Function.update a (i + 1) (σ (1 / 2)) (j + 1)) ^ 2) (fun j h1 h2 => by
        rw [Function.update_of_ne h2, Function.update_of_ne (by omega)]) (hmin _ hb)
    rw [Function.update_of_ne (by omega), Function.update_self, Function.update_of_ne (by omega),
      hσ.dist_source_apply half, hσ.dist_apply_target half] at hsum
    have t1 := dist_triangle (a i) (a (i + 1)) (a (i + 2))
    set x := dist (a i) (a (i + 1))
    set y := dist (a (i + 1)) (a (i + 1 + 1))
    set z := dist (a i) (a (i + 2))
    have hz : 0 ≤ z := dist_nonneg
    have q1 : (x - y) ^ 2 ≤ 0 := by nlinarith
    have q2 : x = y :=
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm q1 (sq_nonneg _)))
    have q3 : z ≤ 2 * x := by linarith
    have q4 : x ≤ z / 2 := by
      have hx : 0 ≤ x := dist_nonneg
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨hmid, ?_⟩
  -- all pieces have the same length
  have he (i : ℕ) (hi : i < N) : dist (a i) (a (i + 1)) = dist (a 0) (a 1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [← ih (by omega), (hmid i (by omega)).1, (hmid i (by omega)).2]
  have hpiece (i : ℕ) (hi : i < N) : a i ∈ ball (γ (i / N)) (10 * r) ∧
      a (i + 1) ∈ ball (γ (i / N)) (10 * r) ∧
      MapsTo γ (Icc (i / N) ((i + 1) / N)) (ball (γ (i / N)) (10 * r)) := by
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have m0 := hI i0 (by linarith)
    have m1 := hI (x := i + 1) (by linarith) (by linarith)
    have v0 := ha.2.2 i hi.le
    have v1 := ha.2.2 (i + 1) hi
    push_cast at v1
    have hmap : ∀ x ∈ Icc ((i : ℝ) / N) ((i + 1) / N), dist (γ x) (γ (i / N)) < r := fun x hx =>
      hstep ⟨m0.1.trans hx.1, hx.2.trans m1.2⟩ m0 (by
        rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; have := hx.2; rw [add_div] at this; linarith)
    have := hmap _ ⟨by gcongr; linarith, le_rfl⟩
    refine ⟨mem_ball.2 (by linarith), mem_ball.2 ?_, fun x hx => mem_ball.2 ?_⟩
    · linarith [dist_triangle (a (i + 1)) (γ ((i + 1) / N)) (γ (i / N))]
    · linarith [hmap x hx]
  have hI' (i : ℕ) (hi : i < N) : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    hI (Nat.cast_nonneg i) (by exact_mod_cast hi.le)
  obtain ⟨α, w', hα, hσ⟩ := exists_window_of_midpoints hN (a := a) (e := dist (a 0) (a 1))
    (fun i hi => (hU (hI' i hi)).exists_isGeodesicSegment _ (hpiece i hi).1 _ (hpiece i hi).2.1) he
    fun i hi => by rw [← he i (by omega), (hmid i hi).1]; ring
  refine ⟨α, _, isConstSpeedGeodesicOn_of_window (by positivity) w', hα, fun t ht => ?_⟩
  -- a piece that contains `t`
  obtain ⟨i, hi, hti⟩ : ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := by
    rcases ht.2.lt_or_eq with h | rfl
    · have h0 : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
      refine ⟨⌊t * N⌋₊, (Nat.floor_lt h0).2 (by nlinarith), ?_, ?_⟩
      · rw [div_le_iff₀ hN']; exact Nat.floor_le h0
      · rw [le_div_iff₀ hN']; exact (Nat.lt_floor_add_one _).le
    · refine ⟨N - 1, by omega, ?_⟩
      rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel, div_self hN'.ne']
      exact ⟨(div_le_one hN').2 (by linarith), le_rfl⟩
  obtain ⟨b0, b1, bγ⟩ := hpiece i hi
  have hlt : (i : ℝ) / N < (i + 1) / N := by gcongr; linarith
  have m1 : ((i : ℝ) + 1) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hi)
  have s1 := isGeodesicSegment_piece hh w (hI' i hi).1 hlt m1 isOpen_ball (hU (hI' i hi)) bγ
  have hx : (t - i / N) * N ∈ Icc (0 : ℝ) 1 := by
    have h1 := hti.1
    have h2 := hti.2
    rw [add_div] at h2
    exact ⟨mul_nonneg (by linarith) hN'.le, by rw [← le_div_iff₀ hN']; linarith⟩
  have := (hU (hI' i hi)).dist_le _ (bγ ⟨le_rfl, hlt.le⟩) _ (bγ ⟨hlt.le, le_rfl⟩) _ b0 _ b1 _ _ s1
    (hσ i hi) _ hx
  have e : (i : ℝ) / N + (t - i / N) * N * ((i + 1) / N - i / N) = t := by
    field_simp
    ring
  simp only [e] at this
  have v0 := ha.2.2 i hi.le
  have v1 := ha.2.2 (i + 1) hi
  push_cast at v1
  rw [dist_comm] at v0 v1
  nlinarith [hx.1, hx.2]

/-! ### The space of geodesics and the tangent cone -/

/-- **Remark 9.2.7** (p. 328): let two geodesics `γ₁`, `γ₂ : [0, 1] → X` with positive speeds start
at the same point in the same direction, that is, with angle zero, and let none of them be a part of
the other. Then there are two different geodesics `α₁`, `α₂` from this point with the same speed
and the same direction. A point of the tangent cone is a pair of a length and a direction, so the
map that sends a geodesic to its length and its direction is not injective. -/
theorem remark_9_2_7 {γ₁ γ₂ : ℝ → X} {c₁ c₂ : ℝ} (h₁ : IsConstSpeedGeodesicOn c₁ γ₁ (Icc 0 1))
    (h₂ : IsConstSpeedGeodesicOn c₂ γ₂ (Icc 0 1)) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h0 : γ₁ 0 = γ₂ 0) (hdir : HasAngle γ₁ γ₂ 0)
    (h12 : ¬∃ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ (s * t))
    (h21 : ¬∃ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t = γ₁ (s * t)) :
    ∃ (α₁ α₂ : ℝ → X) (d : ℝ), IsConstSpeedGeodesicOn d α₁ (Icc 0 1) ∧
      IsConstSpeedGeodesicOn d α₂ (Icc 0 1) ∧ α₁ 0 = γ₁ 0 ∧ α₂ 0 = γ₁ 0 ∧ HasAngle α₁ α₂ 0 ∧
      HasAngle α₁ γ₁ 0 ∧ HasAngle α₂ γ₂ 0 ∧ ¬EqOn α₁ α₂ (Icc 0 1) := by
  -- a part of a geodesic
  have part {γ : ℝ → X} {c s : ℝ} (h : IsConstSpeedGeodesicOn c γ (Icc 0 1)) (hs : 0 < s)
      (hs1 : s ≤ 1) : IsConstSpeedGeodesicOn (s * c) (fun t => γ (s * t)) (Icc 0 1) := by
    obtain ⟨k, hk, w⟩ := exists_isWindowGeodesic_of_constSpeed h
    refine isConstSpeedGeodesicOn_of_window hk fun u hu v hv huv => ?_
    have hm {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : s * x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.le hx.1, (mul_le_of_le_one_right hs.le hx.2).trans hs1⟩
    have e : |s * u - s * v| = s * |u - v| := by rw [← mul_sub, abs_mul, abs_of_pos hs]
    rw [w _ (hm hu) _ (hm hv) (by rw [e]; nlinarith [abs_nonneg (u - v)]), e]
    ring
  have self {γ : ℝ → X} {c : ℝ} (hc : 0 < c) (h : IsConstSpeedGeodesicOn c γ (Icc 0 1)) :
      HasAngle γ γ 0 := by
    obtain ⟨k, hk, w⟩ := exists_isWindowGeodesic_of_constSpeed h
    have hm : 0 < min k 1 := lt_min hk one_pos
    have h1 : IsShortestOn (fun t => γ (c⁻¹ * t)) (Icc 0 (c * min k 1)) := fun u hu v hv => by
      have hI {x : ℝ} (hx : x ∈ Icc 0 (c * min k 1)) : c⁻¹ * x ∈ Icc 0 (min k 1) :=
        ⟨mul_nonneg (inv_nonneg.2 hc.le) hx.1, (inv_mul_le_iff₀ hc).2 hx.2⟩
      have i1 := hI hu
      have i2 := hI hv
      have k1 := min_le_right k 1
      have k2 := min_le_left k 1
      rw [w _ ⟨i1.1, i1.2.trans k1⟩ _ ⟨i2.1, i2.2.trans k1⟩ (abs_le.2
        ⟨by linarith [i1.1, i2.2], by linarith [i1.2, i2.1]⟩), ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hc), mul_inv_cancel_left₀ hc.ne']
    exact (hasAngle_comp_mul_iff (inv_pos.2 hc) (inv_pos.2 hc)).1
      (hasAngle_zero_self (mul_pos hc hm) h1)
  have key {γ₁ γ₂ : ℝ → X} {c₁ c₂ : ℝ} (h₁ : IsConstSpeedGeodesicOn c₁ γ₁ (Icc 0 1))
      (h₂ : IsConstSpeedGeodesicOn c₂ γ₂ (Icc 0 1)) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
      (h0 : γ₁ 0 = γ₂ 0) (hdir : HasAngle γ₁ γ₂ 0) (hle : c₁ ≤ c₂)
      (h12 : ¬∃ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ (s * t)) :
      ∃ (α : ℝ → X), IsConstSpeedGeodesicOn c₁ α (Icc 0 1) ∧ α 0 = γ₁ 0 ∧ HasAngle γ₁ α 0 ∧
        HasAngle α γ₂ 0 ∧ ¬EqOn γ₁ α (Icc 0 1) := by
    have hs : 0 < c₁ / c₂ := div_pos hc₁ hc₂
    have hs1 : c₁ / c₂ ≤ 1 := (div_le_one hc₂).2 hle
    refine ⟨fun t => γ₂ (c₁ / c₂ * t), ?_, by simp [h0], ?_, ?_, fun h => h12 ⟨_, ⟨hs.le, hs1⟩,
      fun t ht => h ht⟩⟩
    · have := part h₂ hs hs1
      rwa [div_mul_cancel₀ _ hc₂.ne'] at this
    · have := (hasAngle_comp_mul_iff one_pos hs).2 hdir
      simpa only [one_mul] using this
    · have := (hasAngle_comp_mul_iff hs one_pos).2 (self hc₂ h₂)
      simpa only [one_mul] using this
  rcases le_total c₁ c₂ with hle | hle
  · obtain ⟨α, k1, k2, k3, k4, k5⟩ := key h₁ h₂ hc₁ hc₂ h0 hdir hle h12
    exact ⟨γ₁, α, c₁, h₁, k1, rfl, k2, k3, self hc₁ h₁, k4, k5⟩
  · obtain ⟨α, k1, k2, k3, k4, k5⟩ := key h₂ h₁ hc₂ hc₁ h0.symm hdir.symm hle h21
    exact ⟨α, γ₂, c₂, k1, h₂, k2.trans h0.symm, h0.symm, k3.symm, k4, self hc₂ h₂,
      fun h => k5 fun t ht => (h ht).symm⟩

/-- **Remark 9.2.7** (p. 328), an example in a space of nonpositive curvature in the large:
in the tree `Comb`, the ray `[0, ∞)` with a segment of length `x` attached at every point `x`, the
shortest paths from the origin to the ends of the segments at `1` and at `2` have the same direction
and none of them is a part of the other. -/
theorem remark_9_2_7_example : ∃ (γ₁ γ₂ : ℝ → Comb) (c₁ c₂ : ℝ),
    IsConstSpeedGeodesicOn c₁ γ₁ (Icc 0 1) ∧ IsConstSpeedGeodesicOn c₂ γ₂ (Icc 0 1) ∧ 0 < c₁ ∧
      0 < c₂ ∧ γ₁ 0 = Comb.origin ∧ γ₂ 0 = Comb.origin ∧ HasAngle γ₁ γ₂ 0 ∧
      (¬∃ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ (s * t)) ∧
      ¬∃ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t = γ₁ (s * t) := by
  let p : Comb := ⟨1, 1, zero_le_one, le_rfl⟩
  let q : Comb := ⟨2, 2, zero_le_two, le_rfl⟩
  have hp : dist Comb.origin p = 2 := by rw [Comb.dist_origin]; norm_num [p]
  have hq : dist Comb.origin q = 4 := by rw [Comb.dist_origin]; norm_num [q]
  have hpq : dist p q = 4 := by
    rw [Comb.dist_of_ne (by norm_num [p, q])]; norm_num [p, q]
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment Comb.origin p
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment Comb.origin q
  have speed {γ : ℝ → Comb} {x y : Comb} (h : IsGeodesicSegment γ x y) :
      IsConstSpeedGeodesicOn (dist x y) γ (Icc 0 1) := fun t _ => ⟨1, one_pos, fun u hu v hv => by
    rw [h.dist_eq _ hu.1 _ hv.1, mul_comm]⟩
  refine ⟨γ₁, γ₂, _, _, speed h₁, speed h₂, by rw [hp]; norm_num, by rw [hq]; norm_num, h₁.source,
    h₂.source, ?_, ?_, ?_⟩
  · have := Comb.hasAngle_zero (by rw [hp]; norm_num) (by rw [hq]; norm_num) h₁.isShortestOn
      h₂.isShortestOn (by rw [zero_div, h₁.source]) (by rw [zero_div, h₂.source])
    rw [hp, hq] at this
    refine (hasAngle_comp_mul_iff (c := 2⁻¹) (d := 4⁻¹) (by norm_num) (by norm_num)).1 ?_
    simpa only [div_eq_inv_mul] using this
  · rintro ⟨s, hs, h⟩
    have h1 := h 1 h11
    rw [mul_one, h₁.target] at h1
    have h2 := h₂.dist_source_apply hs
    have h3 := h₂.dist_apply_target hs
    rw [← h1, hp, hq] at h2
    rw [← h1, hpq, hq] at h3
    linarith
  · rintro ⟨s, hs, h⟩
    have h1 := h 1 h11
    rw [mul_one, h₂.target] at h1
    have h2 := h₁.dist_source_apply hs
    rw [← h1, hp, hq] at h2
    linarith [hs.2]

end MetricGeometry
