module

public import TopComb.PointedConvergence.Limits
public import TopComb.MetricConvergence.Convergence

/-!
# Pointed convergence and the Gromov–Hausdorff distance

If the spaces `(X i, p i)` converge to `(Y, q)` as pointed spaces, then the ball of radius `r` about
`p i` is close, in the Gromov–Hausdorff distance, to a set that contains the ball of radius `r - ε`
about `q` and is contained in the ball of radius `r + ε`. If `Y` is a length space, then the balls
converge to the ball of `Y`; and convergence of balls by maps that respect the centres is equivalent
to pointed convergence. If the diameters of the spaces are bounded, or if they are length spaces and
the limit is bounded, then pointed convergence implies convergence for the Gromov–Hausdorff distance
of the whole spaces. Conversely, if compact spaces converge for the Gromov–Hausdorff distance to a
compact space, then base points can be chosen such that they converge as pointed spaces.

## Main results

* `TendstoPointed.eventually_exists_set`: the balls are close to sets between two balls of the
  limit.
* `tendstoPointed_iff_closedBall`, `TendstoPointed.tendsto_closedBall`,
  `TendstoPointed.tendsto_ball`: balls in the case that the limit is a length space.
* `TendstoPointed.tendsto_correspondenceEGHDist`,
  `TendstoPointed.tendsto_correspondenceEGHDist_of_isLengthSpace`: convergence of the whole spaces.
* `exists_tendstoPointed`: choice of base points.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, pp. 272–273
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.LengthSpaces
open scoped ENNReal

namespace TopComb.PointedConvergence

section

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}

/-! ### Balls -/

/-- **Balls are close to sets between two balls**: if `(X i, p i)` converges to `(Y, q)`, then
eventually the closed ball of radius `r` about `p i` is at Gromov–Hausdorff distance at most `ε`
from a set that contains the ball of radius `r - ε` about `q` and is contained in the ball of radius
`r + ε` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, p. 273). -/
theorem TendstoPointed.eventually_exists_set {Y : Type*} [PseudoMetricSpace Y] {q : Y}
    (h : TendstoPointed p l q) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ s : Set Y, closedBall q (r - ε) ⊆ s ∧ s ⊆ closedBall q (r + ε) ∧
      correspondenceEGHDist (closedBall (p i) r) s ≤ ENNReal.ofReal ε := by
  filter_upwards [h r (ε / 2) (half_pos hε)] with i ⟨f, hf⟩
  let s : Set Y := {y | y ∈ closedBall q (r + ε) ∧ ∃ x ∈ closedBall (p i) r, dist (f x) y ≤ ε / 2}
  have hs (x : closedBall (p i) r) : f x ∈ s :=
    ⟨closedBall_subset_closedBall (by linarith) (hf.mapsTo_closedBall x.2), x, x.2,
      by rw [dist_self]; positivity⟩
  refine ⟨s, fun y hy ↦ ⟨closedBall_subset_closedBall (by linarith) hy, ?_⟩, fun y hy ↦ hy.1, ?_⟩
  · exact hf.exists_dist_le (closedBall_subset_closedBall (by linarith) hy)
  · have hF : IsApproxIsometry (ε / 2) fun x : closedBall (p i) r ↦ (⟨f x, hs x⟩ : s) :=
      ⟨fun x x' ↦ hf.abs_dist_sub_le x.2 x'.2, fun ⟨y, _, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
    exact hF.correspondenceEGHDist_le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- In a length space every point of the ball of radius `r + δ` is `2δ`-close to a point of the open
ball of radius `r`. -/
private theorem exists_mem_ball_dist_le {Y : Type*} [PseudoMetricSpace Y] [IsLengthSpace Y]
    {q y : Y} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hy : dist y q ≤ r + δ) :
    ∃ z ∈ ball q r, dist y z ≤ 2 * δ + δ := by
  by_cases h : dist y q < r
  · exact ⟨y, h, by rw [dist_self]; positivity⟩
  have h0 : 0 < min δ (r / 2) := lt_min hδ (by positivity)
  have h1 := min_le_left δ (r / 2)
  have h2 := min_le_right δ (r / 2)
  obtain ⟨m, hm, hm'⟩ := exists_dist_eq_and_dist_lt q y (t := r - min δ (r / 2))
    ⟨by linarith, by rw [dist_comm]; linarith⟩ h0
  refine ⟨m, mem_ball'.2 (by linarith), ?_⟩
  rw [dist_comm y m]
  rw [dist_comm q y] at hm'
  linarith

/-- **Approximation of balls in a length space.** If `Y` is a length space and `f : X → Y` is an
approximation on the ball of radius `r` with error `ε`, then there is a `10ε`-isometry of every set
between the open and the closed ball of radius `r` about `p` to every such set about `q`, which
sends `p` to `q`. -/
theorem IsPointedApprox.exists_isApproxIsometry_ball {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [IsLengthSpace Y] {p : X} {q : Y} {f : X → Y} {r ε : ℝ}
    (hf : IsPointedApprox r ε p q f) (hr : 0 < r) (hε : 0 < ε) {s : Set X} {t : Set Y}
    (hs : ball p r ⊆ s) (hs' : s ⊆ closedBall p r) (ht : ball q r ⊆ t) (ht' : t ⊆ closedBall q r) :
    ∃ g : s → t, IsApproxIsometry (10 * ε) g ∧
      ∀ hp hq, g ⟨p, hp⟩ = ⟨q, hq⟩ := by
  classical
  have hex (x : s) : ∃ z ∈ ball q r, dist (f x) z ≤ 3 * ε := by
    obtain ⟨z, hz, h⟩ := exists_mem_ball_dist_le hr hε (hf.mapsTo_closedBall (hs' x.2))
    exact ⟨z, hz, by linarith⟩
  choose g₀ hg₀ hg using hex
  let g (x : s) : Y := if (x : X) = p then q else g₀ x
  have hgt (x : s) : g x ∈ ball q r := by
    by_cases h : (x : X) = p
    · simpa only [g, ite_eq_left h] using mem_ball_self hr
    · simpa only [g, ite_eq_right h] using hg₀ x
  have hgf (x : s) : dist (f x) (g x) ≤ 3 * ε := by
    by_cases h : (x : X) = p
    · simp only [g, ite_eq_left h]
      rw [h, hf.map_base, dist_self]
      positivity
    · simpa only [g, ite_eq_right h] using hg x
  refine ⟨fun x ↦ ⟨g x, ht (hgt x)⟩, ⟨fun x x' ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩, fun hp hq ↦
    Subtype.ext (ite_eq_left rfl)⟩
  · have h1 := abs_le.1 (hf.abs_dist_sub_le (hs' x.2) (hs' x'.2))
    have h2 := dist_triangle4 (f x) (g x) (g x') (f x')
    have h3 := dist_triangle4 (g x) (f x) (f x') (g x')
    rw [dist_comm (g x') (f x')] at h2
    rw [dist_comm (g x) (f x)] at h3
    have h4 := hgf x
    have h5 := hgf x'
    exact abs_le.2 ⟨by change _ ≤ dist (g x) (g x') - dist (x : X) x'; linarith,
      by change dist (g x) (g x') - dist (x : X) x' ≤ _; linarith⟩
  · -- a point `y` is close to a point of a smaller ball
    by_cases hεr : r ≤ 3 * ε
    · refine ⟨⟨p, hs (mem_ball_self hr)⟩, ?_⟩
      have h1 : g ⟨p, hs (mem_ball_self hr)⟩ = q := ite_eq_left rfl
      change dist (g _) y ≤ _
      rw [h1, dist_comm]
      exact (ht' hy).trans (by linarith)
    push Not at hεr
    obtain ⟨z, hz, hyz⟩ := exists_mem_ball_dist_le (q := q) (y := y) (r := r - 2 * ε)
      (δ := 2 * ε) (by linarith) (by positivity) (by linarith [mem_closedBall.1 (ht' hy)])
    have hz' : dist z q < r - 2 * ε := hz
    obtain ⟨x, hx, hxz, hxp⟩ := hf.exists_dist_le_of_mem (y := z) (mem_closedBall.2 (by linarith))
    refine ⟨⟨x, hs (mem_ball.2 (by linarith))⟩, ?_⟩
    have h1 := hgf ⟨x, hs (mem_ball.2 (by linarith))⟩
    change dist (g _) y ≤ _
    linarith [dist_triangle4 (g ⟨x, hs (mem_ball.2 (by linarith))⟩) (f x) z y, dist_comm y z,
      dist_comm (g ⟨x, hs (mem_ball.2 (by linarith))⟩) (f x)]

/-- For a length space `Y`, pointed convergence to `(Y, q)` implies that the open balls of radius
`r > 0` about `p i` converge to the open ball of radius `r` about `q`, and also to the closed ball
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.1.3). -/
theorem TendstoPointed.tendsto_of_ball_subset {Y : Type*} [PseudoMetricSpace Y] [IsLengthSpace Y]
    {q : Y} (h : TendstoPointed p l q) {r : ℝ} (hr : 0 < r) {s : ∀ i, Set (X i)} {t : Set Y}
    (hs : ∀ i, ball (p i) r ⊆ s i) (hs' : ∀ i, s i ⊆ closedBall (p i) r) (ht : ball q r ⊆ t)
    (ht' : t ⊆ closedBall q r) :
    Tendsto (fun i ↦ correspondenceEGHDist (s i) t) l (𝓝 0) := by
  refine tendsto_correspondenceEGHDist_iff.2 fun ε hε ↦ ?_
  filter_upwards [h r (ε / 10) (by positivity)] with i ⟨f, hf⟩
  obtain ⟨g, hg, -⟩ := hf.exists_isApproxIsometry_ball hr (by positivity) (hs i) (hs' i) ht ht'
  exact ⟨g, hg.mono (by linarith)⟩

/-- If the limit is a length space, the open balls of radius `r > 0` converge to the closed ball of
radius `r` of the limit (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 8.1.3). -/
theorem TendstoPointed.tendsto_ball {Y : Type*} [PseudoMetricSpace Y] [IsLengthSpace Y]
    {q : Y} (h : TendstoPointed p l q) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i ↦ correspondenceEGHDist (ball (p i) r) (closedBall q r)) l (𝓝 0) :=
  h.tendsto_of_ball_subset hr (fun _ ↦ Subset.rfl) (fun _ ↦ ball_subset_closedBall)
    ball_subset_closedBall Subset.rfl

/-- If the limit is a length space, the closed balls of radius `r > 0` converge to the closed ball
of radius `r` of the limit. -/
theorem TendstoPointed.tendsto_closedBall {Y : Type*} [PseudoMetricSpace Y] [IsLengthSpace Y]
    {q : Y} (h : TendstoPointed p l q) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i ↦ correspondenceEGHDist (closedBall (p i) r) (closedBall q r)) l (𝓝 0) :=
  h.tendsto_of_ball_subset hr (fun _ ↦ ball_subset_closedBall) (fun _ ↦ Subset.rfl)
    ball_subset_closedBall Subset.rfl

/-- Convergence of balls by maps that respect the centres implies pointed convergence, for all
spaces. -/
theorem tendstoPointed_of_closedBall {Y : Type*} [PseudoMetricSpace Y] {q : Y}
    (h : ∀ r > 0, ∀ ε > 0, ∀ᶠ i in l, ∃ f : closedBall (p i) r → closedBall q r,
      IsApproxIsometry ε f ∧ ∀ hp hq, f ⟨p i, hp⟩ = ⟨q, hq⟩) : TendstoPointed p l q := by
  classical
  refine tendstoPointed_of_forall_ge 1 1 fun r hr ε hε _ ↦ ?_
  have hr0 : 0 < r := by linarith
  filter_upwards [h r hr0 ε hε] with i ⟨f, hf, h0⟩
  let F (x : X i) : Y := if hx : x ∈ closedBall (p i) r then f ⟨x, hx⟩ else q
  have hF (x : closedBall (p i) r) : F x = f x := dite_eq_left x.2
  have hp : F (p i) = q := by
    rw [hF ⟨p i, mem_closedBall_self hr0.le⟩, h0 _ (mem_closedBall_self hr0.le)]
  exact ⟨F, by simpa using IsPointedApprox.of_restrict hr0.le hp hf hF⟩

/-- **Pointed convergence to a length space by balls.** The spaces `(X i, p i)` converge to a length
space `Y` with the point `q` if and only if for every `r > 0` and `ε > 0` there is eventually an
`ε`-isometry of the closed ball of radius `r` about `p i` to the closed ball of radius `r` about `q`
that sends `p i` to `q`. The condition implies the convergence for every space `Y`. -/
theorem tendstoPointed_iff_closedBall {Y : Type*} [PseudoMetricSpace Y] [IsLengthSpace Y] {q : Y} :
    TendstoPointed p l q ↔ ∀ r > 0, ∀ ε > 0, ∀ᶠ i in l,
      ∃ f : closedBall (p i) r → closedBall q r, IsApproxIsometry ε f ∧
        ∀ hp hq, f ⟨p i, hp⟩ = ⟨q, hq⟩ := by
  refine ⟨fun h r hr ε hε ↦ ?_, tendstoPointed_of_closedBall⟩
  filter_upwards [h r (ε / 10) (by positivity)] with i ⟨f, hf⟩
  obtain ⟨g, hg, h0⟩ := hf.exists_isApproxIsometry_ball hr (by positivity) ball_subset_closedBall
    Subset.rfl ball_subset_closedBall Subset.rfl
  exact ⟨g, hg.mono (by linarith), h0⟩

/-! ### Whole spaces -/

/-- **Bounded spaces.** If the spaces `X i` are contained in balls of a fixed radius about the base
points, then pointed convergence implies convergence for the Gromov–Hausdorff distance (compare
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.1.2 (1)). -/
theorem TendstoPointed.tendsto_correspondenceEGHDist {Y : Type*} [PseudoMetricSpace Y] {q : Y}
    (h : TendstoPointed p l q) {D : ℝ} (hD : ∀ᶠ i in l, ∀ x, dist x (p i) ≤ D) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hY (y : Y) : dist y q ≤ D := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨i, hi, f, hf⟩ := (hD.and (h (dist y q + ε / 2) (ε / 2) (half_pos hε))).exists
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le (y := y) (mem_closedBall.2 (by linarith))
    linarith [hf.dist_base_le hx, hi x, dist_triangle_left y q (f x)]
  refine tendsto_correspondenceEGHDist_iff.2 fun ε hε ↦ ?_
  filter_upwards [hD, h (D + ε) ε hε] with i hi ⟨f, hf⟩
  have hx (x : X i) : x ∈ closedBall (p i) (D + ε) := mem_closedBall.2 (by linarith [hi x])
  refine ⟨f, fun x x' ↦ hf.abs_dist_sub_le (hx x) (hx x'), fun y ↦ ?_⟩
  obtain ⟨x, -, hxy⟩ := hf.exists_dist_le (y := y) (mem_closedBall.2 (by linarith [hY y]))
  exact ⟨x, hxy⟩

/-- If connected spaces `X i` converge to a bounded space `Y` as pointed spaces, they converge for
the Gromov–Hausdorff distance. -/
theorem TendstoPointed.tendsto_correspondenceEGHDist_of_preconnectedSpace {Y : Type*}
    [PseudoMetricSpace Y] [BoundedSpace Y] {q : Y} (h : TendstoPointed p l q)
    (hX : ∀ᶠ i in l, PreconnectedSpace (X i)) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ y : Y, dist y q ≤ D :=
    ⟨diam (univ : Set Y), fun y ↦ dist_le_diam_of_mem (Bornology.IsBounded.all univ) trivial
      trivial⟩
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD q)
  refine h.tendsto_correspondenceEGHDist (D := D + 1) ?_
  filter_upwards [hX, h (D + 1) (1 / 2) (by norm_num)] with i hi ⟨f, hf⟩ x
  by_contra! hx
  obtain ⟨z, hz⟩ := intermediate_value_univ (p i) x (f := fun z ↦ dist z (p i)) (by fun_prop)
    (show D + 1 ∈ Icc _ _ from ⟨by rw [dist_self]; positivity, hx.le⟩)
  change dist z (p i) = D + 1 at hz
  linarith [hf.dist_base_le' (x := z) (mem_closedBall.2 hz.le), hD (f z)]

/-- If length spaces `X i` converge to a bounded space `Y`, for example a compact one, as pointed
spaces, they converge for the Gromov–Hausdorff distance (compare D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 8.1.2 (1)). -/
theorem TendstoPointed.tendsto_correspondenceEGHDist_of_isLengthSpace {Y : Type*}
    [PseudoMetricSpace Y] [BoundedSpace Y] {q : Y} (h : TendstoPointed p l q)
    (hX : ∀ᶠ i in l, IsLengthSpace (X i)) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) :=
  h.tendsto_correspondenceEGHDist_of_preconnectedSpace <| hX.mono fun i _ ↦
    have : Nonempty (X i) := ⟨p i⟩
    have := IsLengthSpace.pathConnectedSpace (X := X i)
    inferInstance

/-- Spaces at small Gromov–Hausdorff distance with suitable base points. -/
theorem exists_isPointedApprox_of_correspondenceEGHDist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (q : Y) {ε : ℝ} (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    ∃ p : X, ∀ r, ∃ f : X → Y, IsPointedApprox r (8 * ε) p q f := by
  classical
  have hε : 0 < ε := ENNReal.ofReal_pos.1 h.bot_lt
  obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt h
  obtain ⟨p, hp⟩ := hf.exists_dist_le q
  refine ⟨p, fun r ↦ ⟨Function.update f p q, ?_⟩⟩
  have := IsPointedApprox.of_dist_base_le (r := r) (ε := 4 * ε) (hp.trans (by linarith))
    (fun x _ x' _ ↦ (hf.abs_dist_sub_le x x').trans (by linarith)) fun y hy ↦ by
      obtain ⟨x, hx⟩ := hf.exists_dist_le y
      refine ⟨x, mem_closedBall.2 ?_, by linarith⟩
      have hy' : dist y q ≤ r - 2 * (4 * ε) := hy
      linarith [hf.dist_le' x p, dist_triangle4 (f x) y q (f p), dist_comm q (f p)]
  convert this using 1
  ring

/-- **Choice of base points.** If nonempty compact spaces `X i` converge to a compact space `Y` for
the Gromov–Hausdorff distance and `q` is a point of `Y`, then there are points `p i` such that the
pointed spaces `(X i, p i)` converge to `(Y, q)` (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 8.1.2 (2)). -/
theorem exists_tendstoPointed {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] {Y : Type*} [MetricSpace Y] [CompactSpace Y] (q : Y)
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0)) :
    ∃ p : ∀ i, X i, TendstoPointed p l q := by
  have hex (i : ι) : ∃ p : X i, ∀ ε > 0, correspondenceEGHDist (X i) Y < ENNReal.ofReal ε →
      ∀ r, ∃ f : X i → Y, IsPointedApprox r (32 * ε) p q f := by
    by_cases h0 : correspondenceEGHDist (X i) Y = 0
    · obtain ⟨e⟩ := nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero h0
      exact ⟨e.symm q, fun ε hε _ r ↦ ⟨e, e.isPointedApprox (e.apply_symm_apply q)
        (by positivity) r⟩⟩
    by_cases h1 : correspondenceEGHDist (X i) Y = ⊤
    · exact ⟨Classical.arbitrary _, fun ε _ hlt ↦ absurd (h1 ▸ hlt) (by simp)⟩
    set d := (correspondenceEGHDist (X i) Y).toReal
    have hd : correspondenceEGHDist (X i) Y = ENNReal.ofReal d := (ENNReal.ofReal_toReal h1).symm
    have hd0 : 0 < d := ENNReal.toReal_pos h0 h1
    obtain ⟨p, hp⟩ := exists_isPointedApprox_of_correspondenceEGHDist_lt (X := X i) q
      (ε := 2 * d) (by
        rw [hd]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    refine ⟨p, fun ε hε hlt r ↦ ?_⟩
    rw [hd, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
    obtain ⟨f, hf⟩ := hp r
    exact ⟨f, hf.mono le_rfl (by linarith) (by positivity)⟩
  choose p hp using hex
  refine ⟨p, tendstoPointed_of_forall_ge 32 0 fun r _ ε hε _ ↦ ?_⟩
  filter_upwards [h.eventually_lt_const (ENNReal.ofReal_pos.2 hε)] with i hi
  exact hp i ε hε hi r

end

end TopComb.PointedConvergence
