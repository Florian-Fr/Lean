module

public import TopComb.PointedConvergence.Basic

/-!
# Nets of balls and pointed convergence

A set `s` is an `ε`-net of the ball of radius `r` about `p` if every point of the ball is at
distance at most `ε` from a point of `s`. If pointed spaces `(X i, p i)` converge to `(Y, q)`, then
nets of the balls of the limit give nets of the balls of `X i` with the same number of points, and
conversely. So the balls of the limit are totally bounded if the balls of the spaces `X i` are, and
then the numbers of points needed for `ε`-nets of the balls of radius `r` are bounded uniformly in
`i`.

## Main definitions

* `BallHasNet p r ε N`: the closed ball of radius `r` about `p` has an `ε`-net of at most `N`
  points.
* `UniformNets p l`: for all `r` and `ε > 0` there is a number `N` such that eventually the balls of
  radius `r` about `p i` have an `ε`-net of at most `N` points.

## Main results

* `IsPointedApprox.ballHasNet`, `TendstoPointed.uniformNets`,
  `TendstoPointed.uniformNets_of_frequently`.
* `TendstoPointed.totallyBounded_closedBall`, `TendstoPointed.properSpace`: limits of proper spaces
  are proper if they are complete.
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence

namespace TopComb.PointedConvergence

section

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : X} {q : Y}
  {r r' ε ε' δ : ℝ} {N N' : ℕ}

/-- There are at most `N` points of `X` such that every point of the closed ball of radius `r` about
`p` is at distance at most `ε` from one of them. -/
def BallHasNet (p : X) (r ε : ℝ) (N : ℕ) : Prop :=
  ∃ s : Finset X, s.card ≤ N ∧ ∀ x ∈ closedBall p r, ∃ y ∈ s, dist x y ≤ ε

theorem BallHasNet.mono (h : BallHasNet p r ε N) (hr : r' ≤ r) (hε : ε ≤ ε') (hN : N ≤ N') :
    BallHasNet p r' ε' N' :=
  let ⟨s, hs, hd⟩ := h
  ⟨s, hs.trans hN, fun x hx ↦ (hd x (closedBall_subset_closedBall hr hx)).imp fun _ hy ↦
    ⟨hy.1, hy.2.trans hε⟩⟩

/-- The points of a net can be taken in the ball, for twice the distance. -/
theorem BallHasNet.exists_subset (h : BallHasNet p r ε N) (hr : 0 ≤ r) :
    ∃ s : Finset X, s.card ≤ N ∧ (∀ y ∈ s, y ∈ closedBall p r) ∧
      ∀ x ∈ closedBall p r, ∃ y ∈ s, dist x y ≤ 2 * ε := by
  classical
  obtain ⟨s, hs, hd⟩ := h
  let g (y : X) : X := if h : ∃ x ∈ closedBall p r, dist x y ≤ ε then h.choose else p
  refine ⟨s.image g, Finset.card_image_le.trans hs, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    by_cases h : ∃ x ∈ closedBall p r, dist x z ≤ ε
    · simpa only [g, dite_eq_left h] using h.choose_spec.1
    · simpa only [g, dite_eq_right h] using mem_closedBall_self hr
  · obtain ⟨y, hy, hxy⟩ := hd x hx
    have h : ∃ x ∈ closedBall p r, dist x y ≤ ε := ⟨x, hx, hxy⟩
    refine ⟨g y, Finset.mem_image_of_mem g hy, ?_⟩
    simp only [g, dite_eq_left h]
    linarith [dist_triangle_right x h.choose y, h.choose_spec.2]

/-- The closed balls about `p` are totally bounded if and only if they have finite nets. -/
theorem totallyBounded_closedBall_iff :
    (∀ r, TotallyBounded (closedBall p r)) ↔ ∀ r, ∀ ε > 0, ∃ N, BallHasNet p r ε N := by
  refine ⟨fun h r ε hε ↦ ?_, fun h r ↦ totallyBounded_iff.2 fun ε hε ↦ ?_⟩
  · obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 (h r) ε hε
    refine ⟨ht.toFinset.card, ht.toFinset, le_rfl, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, by simpa using hy, (mem_ball.1 hxy).le⟩
  · obtain ⟨N, s, -, hd⟩ := h r (ε / 2) (half_pos hε)
    refine ⟨s, s.finite_toSet, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hd x hx
    exact mem_iUnion₂.2 ⟨y, hy, by rw [mem_ball]; linarith⟩

/-- An approximation on the ball of radius `r` with error `ε` maps `δ`-nets of this ball to
`2 (δ + ε)`-nets of the ball of radius `r - ε`. -/
theorem IsPointedApprox.ballHasNet {f : X → Y} (hf : IsPointedApprox r ε p q f) (hr : 0 ≤ r)
    (h : BallHasNet p r δ N) : BallHasNet q (r - ε) (2 * (δ + ε)) N := by
  classical
  obtain ⟨s, hs, hsub, hd⟩ := h.exists_subset hr
  refine ⟨s.image f, Finset.card_image_le.trans hs, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le hy
  obtain ⟨z, hz, hxz⟩ := hd x hx
  refine ⟨f z, Finset.mem_image_of_mem f hz, ?_⟩
  linarith [dist_triangle_left y (f z) (f x), hf.dist_le hx (hsub z hz)]

theorem properSpace_of_totallyBounded [CompleteSpace Y]
    (h : ∀ r, TotallyBounded (closedBall q r)) : ProperSpace Y := by
  refine ⟨fun x r ↦ ?_⟩
  have hsub : closedBall x r ⊆ closedBall q (r + dist x q) := closedBall_subset_closedBall' le_rfl
  exact ((h _).subset hsub).isCompact_of_isClosed isClosed_closedBall

end

section Convergence

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [PseudoMetricSpace Y] {q : Y}

/-- **Uniformly totally bounded balls**: for all `r` and `ε > 0` there is a number `N` such that for
all `i` in a set of the filter `l` the closed ball of radius `r` about `p i` has an `ε`-net of at
most `N` points. For `l = ⊤` this is a condition on all `i`. -/
def UniformNets (p : ∀ i, X i) (l : Filter ι) : Prop :=
  ∀ r : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ᶠ i in l, BallHasNet (p i) r ε N

theorem UniformNets.mono_filter {l' : Filter ι} (h : UniformNets p l) (hl : l' ≤ l) :
    UniformNets p l' := fun r ε hε ↦ (h r ε hε).imp fun _ hN ↦ hl hN

theorem UniformNets.comp {κ : Type*} {k : Filter κ} (h : UniformNets p l) {φ : κ → ι}
    (hφ : Tendsto φ k l) : UniformNets (fun j ↦ p (φ j)) k :=
  fun r ε hε ↦ (h r ε hε).imp fun _ hN ↦ hφ.eventually hN

/-- If a limit has totally bounded balls, then the balls of the converging spaces are uniformly
totally bounded. -/
theorem TendstoPointed.uniformNets (h : TendstoPointed p l q)
    (hq : ∀ r, TotallyBounded (closedBall q r)) : UniformNets p l := fun r ε hε ↦ by
  obtain ⟨N, hN⟩ := totallyBounded_closedBall_iff.1 hq (max r 0 + ε / 4) (ε / 4) (by positivity)
  refine ⟨N, ?_⟩
  filter_upwards [tendstoPointed_iff_exists_symm.1 h (max r 0 + ε / 4) (ε / 4) (by positivity)]
    with i ⟨g, hg⟩
  exact (hg.ballHasNet (by positivity) hN).mono (by linarith [le_max_left r 0]) (by linarith)
    le_rfl

/-- **Total boundedness of the limit.** If frequently the balls of the spaces `X i` are totally
bounded, then the balls of the limit are totally bounded. -/
theorem TendstoPointed.totallyBounded_closedBall (h : TendstoPointed p l q)
    (hp : ∃ᶠ i in l, ∀ r, TotallyBounded (closedBall (p i) r)) (r : ℝ) :
    TotallyBounded (closedBall q r) := by
  refine totallyBounded_closedBall_iff.2 (fun r ε hε ↦ ?_) r
  obtain ⟨i, hi, f, hf⟩ := (hp.and_eventually (h (max r 0 + ε / 4) (ε / 4) (by positivity))).exists
  obtain ⟨N, hN⟩ := totallyBounded_closedBall_iff.1 hi (max r 0 + ε / 4) (ε / 4) (by positivity)
  exact ⟨N, (hf.ballHasNet (by positivity) hN).mono (by linarith [le_max_left r 0]) (by linarith)
    le_rfl⟩

/-- If the spaces converge and frequently their balls are totally bounded, then the balls are
uniformly totally bounded. This holds for every limit, complete or not. -/
theorem TendstoPointed.uniformNets_of_frequently (h : TendstoPointed p l q)
    (hp : ∃ᶠ i in l, ∀ r, TotallyBounded (closedBall (p i) r)) : UniformNets p l :=
  h.uniformNets (h.totallyBounded_closedBall hp)

/-- **A complete limit of proper spaces is proper** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 8.1.8). -/
theorem TendstoPointed.properSpace [CompleteSpace Y] (h : TendstoPointed p l q)
    (hp : ∃ᶠ i in l, ProperSpace (X i)) : ProperSpace Y :=
  properSpace_of_totallyBounded (h.totallyBounded_closedBall (hp.mono fun i _ r ↦
    (isCompact_closedBall (p i) r).totallyBounded))

end Convergence

end TopComb.PointedConvergence
