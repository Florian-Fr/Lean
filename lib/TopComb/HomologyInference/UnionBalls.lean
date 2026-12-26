module

public import TopComb.HomologyInference.Offsets
public import TopComb.MetricThickening.ReachNormal

/-!
# Reconstruction of a set of positive reach from a union of balls

Let `X ⊆ ℝᵈ` be a set of reach at least `τ > 0` and let `S` be a sample: a set of points that are
close to `X` and such that every point of `X` is close to a point of `S`. Under a condition on the
density of the sample, the noise and the radius `r`, the union of the balls of radius `r` about the
points of `S` deformation retracts to `X`. This is the theorem of P. Niyogi, S. Smale and
S. Weinberger, *Finding the homology of submanifolds with high confidence from random samples*
(2008), for all sets of positive reach.

## Main results

* `deformsOnto_iUnion_ball`, `deformsOnto_iUnion_closedBall`: **the geometric argument.** The balls
  may have different radii `r s`. If their union contains the open offset of `X` of radius `α`, and
  `(r s)² ≤ (τ - dist s x)² - (τ - α)²` for a point `x ∈ X`, then the union deformation retracts to
  `X`.
* `deformsOnto_thickening_sample`: every point of `X` has distance at most `ε` from `S`, every
  point of `S` has distance at most `η` from `X`, and `r² + (τ + ε - r)² ≤ (τ - η)²`.
* `deformsOnto_thickening_sample_of_le`: a suitable radius is `r = (τ - η) / √2` if
  `ε + √2 η ≤ (√2 - 1) τ`.
* `deformsOnto_thickening_of_subset_of_le_four_fifths`: for a sample `S ⊆ X` such that every point
  of `X` has distance at most `r / 2` from `S`, the condition is `0 < r ≤ 4/5 τ`.

The union of the open balls of radius `r` about the points of `S` is Mathlib's `Metric.thickening r
S`. The retraction is the nearest-point projection, along segments.

## The proof

Let `u` be a point of the ball about `s ∈ S`, let `p` be its nearest point in `X`, and let `y` be a
point between `p` and `u`. If `dist y p < α`, then `y` is in the union by assumption. The point `z`
at distance `τ` from `p` on the ray from `p` through `u` has distance at least `τ` from `X`, so
distance at least `τ - η` from `s`. Stewart's theorem for the triangle `y, z, s` and the point `u`
between `y` and `z` gives `dist y s ≤ dist u s` if `dist y p ≥ α`.

## Comparison of the constants

For a sample without noise (`η = 0`):

* Niyogi, Smale and Weinberger consider compact submanifolds, `r = 2 ε` and `r < √(3/5) τ`. For
  `r = 2 ε` the argument here needs `r ≤ 4/5 τ`, for all sets of positive reach, and
  `√(3/5) = 0.774… < 4/5`; so their range is included
  (`deformsOnto_thickening_of_subset_of_lt_sqrt`).
* With `r` as a further parameter the condition is `ε ≤ (√2 - 1) τ`. D. Attali, H. Dal Poz
  Kouřimská, C. Fillmore, I. Ghosh, A. Lieutier, E. Stephenson and M. Wintraecken, arXiv:2206.10485,
  prove the statement with the condition `ε + √2 η ≤ (√2 - 1) τ` and show by examples that it cannot
  be weakened for general sets of positive reach.
* For submanifolds the same authors obtain `ε ≤ (2 - √2) τ`, in general
  `(τ - η)² - ε² ≥ (4 √2 - 5) τ²`. See `TopComb.HomologyInference.SymmetricNormals`.
* If `ε = η`, the condition is `ε ≤ (3 - √8) τ`
  (`deformsOnto_thickening_sample_of_le_three_sub_sqrt_eight`).
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.HomologyInference

section Stewart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared distance from `s` to a point of the line through `p` and `u`. -/
theorem sq_dist_lineMap (p u s : E) (t : ℝ) :
    dist (AffineMap.lineMap p u t) s ^ 2 =
      t ^ 2 * dist u p ^ 2 - 2 * t * ⟪u - p, s - p⟫ + dist s p ^ 2 := by
  rw [AffineMap.lineMap_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have : (t • (u -ᵥ p) +ᵥ p) - s = t • (u - p) - (s - p) := by
    simp only [vsub_eq_sub, vadd_eq_add]
    abel
  rw [this, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  ring

/-- The estimate for the points on a segment. The segment from `p` to `u` points in a direction in
which `s` satisfies an exterior-ball inequality with defect `B`. If `u` is close to `s`, then the
points of the segment at distance at least `α` from `p` are at least as close to `s`. -/
theorem dist_lineMap_le_of_inner_le {p u s : E} {τ α A t : ℝ} (hu : dist u p < τ)
    (hs : 2 * τ * ⟪u - p, s - p⟫ ≤ dist u p * (dist s p ^ 2 + τ ^ 2 - A))
    (hA : dist u s ^ 2 ≤ A - (τ - α) ^ 2) (ht : t ≤ 1)
    (hα : α ≤ t * dist u p) : dist (AffineMap.lineMap p u t) s ≤ dist u s := by
  have h1 := sq_dist_lineMap p u s 1
  rw [AffineMap.lineMap_apply_one] at h1
  have h2 := sq_dist_lineMap p u s t
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  set a := dist u p with ha
  set c : ℝ := ⟪u - p, s - p⟫
  set L := dist s p ^ 2
  set g := dist u s ^ 2
  have ha0 : 0 ≤ a := dist_nonneg
  rw [h2]
  have hta : t * a ≤ a := mul_le_of_le_one_left ha0 ht
  -- the product `(τ - a) (τ - t a)` is at most `(τ - α)²`
  have hq : (τ - a) * (τ - t * a) ≤ (τ - α) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hc : 2 * c ≤ (1 + t) * a ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (sub_pos.2 hu)
    nlinarith [mul_le_mul_of_nonneg_left hq ha0, mul_le_mul_of_nonneg_left hA ha0]
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 ht)]

/-- An exterior-ball inequality with a defect. If the open ball of radius `τ` that touches `p` in
the direction of `w` does not contain `x`, then the concentric ball of radius `τ - dist s x` does
not contain `s`. -/
theorem inner_le_of_dist_le {w p x s : E} {τ : ℝ} (hsx : dist s x ≤ τ)
    (hn : 2 * τ * ⟪w, x - p⟫ ≤ ‖w‖ * dist x p ^ 2) :
    2 * τ * ⟪w, s - p⟫ ≤ ‖w‖ * (dist s p ^ 2 + τ ^ 2 - (τ - dist s x) ^ 2) := by
  have hτ : 0 ≤ τ := dist_nonneg.trans hsx
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  -- `z` is the point at distance `τ` from `p` in the direction of `w`
  set z := p + (τ / ‖w‖) • w with hz
  have key (y : E) : dist z y ^ 2 = τ ^ 2 - 2 * (τ / ‖w‖) * ⟪w, y - p⟫ + dist y p ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show z - y = (τ / ‖w‖) • w - (y - p) by rw [hz]; abel,
      norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
    have hh : τ / ‖w‖ * ‖w‖ = τ := div_mul_cancel₀ _ h0.ne'
    linear_combination (τ / ‖w‖ * ‖w‖ + τ) * hh
  have hzx : τ ≤ dist z x := by
    refine (sq_le_sq₀ hτ dist_nonneg).1 ?_
    rw [key]
    have : 2 * (τ / ‖w‖) * ⟪w, x - p⟫ ≤ dist x p ^ 2 := by
      rw [show 2 * (τ / ‖w‖) * ⟪w, x - p⟫ = (2 * τ * ⟪w, x - p⟫) / ‖w‖ by ring, div_le_iff₀ h0]
      linarith
    linarith
  have hzs : (τ - dist s x) ^ 2 ≤ dist z s ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hsx) (by linarith [dist_triangle z s x]) 2
  rw [key, show 2 * (τ / ‖w‖) * ⟪w, s - p⟫ = (2 * τ * ⟪w, s - p⟫) / ‖w‖ by ring] at hzs
  have := (div_le_iff₀ h0).1 (show (2 * τ * ⟪w, s - p⟫) / ‖w‖ ≤
    dist s p ^ 2 + τ ^ 2 - (τ - dist s x) ^ 2 by linarith)
  linarith

end Stewart

variable {d : ℕ} {X S : Set (EuclideanSpace ℝ (Fin d))} {τ α ε η : ℝ}

/-- The exterior-ball inequality at the nearest point of `u`, for a point `s` near `X`. -/
theorem inner_sub_proj_le (h : HasReachAtLeast X τ) {u x s : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ thickening τ X) (hx : x ∈ X) (hsx : dist s x ≤ τ) :
    2 * τ * ⟪u - h.proj u, s - h.proj u⟫ ≤
      dist u (h.proj u) * (dist s (h.proj u) ^ 2 + τ ^ 2 - (τ - dist s x) ^ 2) := by
  have hn := h.normal_inequality hu hx
  rw [dist_eq_norm] at hn ⊢
  exact inner_le_of_dist_le hsx hn

/-- **Moving towards `X` does not increase the distance to the sample.** Let `s` be a point near
`X`, let `u` be a point with `dist u s ^ 2 ≤ (τ - dist s x) ^ 2 - (τ - α) ^ 2` for a point `x ∈ X`.
Then the points at distance at least `α` from `X` on the segment from `u` to its nearest point in
`X` are at most as far from `s` as `u`. -/
theorem dist_lineMap_proj_le (h : HasReachAtLeast X τ) {u x s : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ thickening τ X) (hx : x ∈ X) (hsx : dist s x ≤ τ)
    (hd : dist u s ^ 2 ≤ (τ - dist s x) ^ 2 - (τ - α) ^ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hα : α ≤ t * dist u (h.proj u)) :
    dist (AffineMap.lineMap (h.proj u) u t) s ≤ dist u s :=
  dist_lineMap_le_of_inner_le (h.proj_dist_lt hu) (inner_sub_proj_le h hu hx hsx) hd ht.2 hα

/-- The common part of the statements for open and closed balls. -/
private theorem deformsOnto_of_forall_exists (h : HasReachAtLeast X τ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hα : 0 < α) (hcov : thickening α X ⊆ U)
    (hU : U ⊆ thickening τ X)
    (hmem : ∀ u ∈ U, ∃ s, ∃ x ∈ X, dist s x ≤ τ ∧
      dist u s ^ 2 ≤ (τ - dist s x) ^ 2 - (τ - α) ^ 2 ∧ ∀ y, dist y s ≤ dist u s → y ∈ U) :
    DeformsOnto U X := by
  refine deformsOnto_of_segment_subset h ((self_subset_thickening hα X).trans hcov) hU
    fun u hu t ht => ?_
  rcases lt_or_ge (t * dist u (h.proj u)) α with hlt | hge
  · refine hcov (mem_thickening_iff.2 ⟨h.proj u, h.proj_mem (hU hu), ?_⟩)
    rwa [dist_lineMap_proj _ _ ht.1]
  · obtain ⟨s, x, hx, hsx, hd, hs⟩ := hmem u hu
    exact hs _ (dist_lineMap_proj_le h (hU hu) hx hsx hd ht hge)

/-- **Reconstruction from a union of open balls: the geometric argument.** Let `X` be a set of reach
at least `τ` and `α > 0`. Let `S` be a set of points and `r s ≥ 0` a radius for each of them,
such that some `x ∈ X` satisfies `dist s x ≤ τ` and `(r s)² ≤ (τ - dist s x)² - (τ - α)²`. If the
union of the open balls of radius `r s` about the points `s ∈ S` contains the open offset of `X` of
radius `α`, then `X` is a strong deformation retract of this union, by the nearest-point projection.

For a constant radius this is a theorem of D. Attali et al., arXiv:2206.10485 (the geometric
argument for subsets of Euclidean space). -/
theorem deformsOnto_iUnion_ball (h : HasReachAtLeast X τ) (hα : 0 < α)
    {r : EuclideanSpace ℝ (Fin d) → ℝ} (hr : ∀ s ∈ S, 0 ≤ r s)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ τ ∧ r s ^ 2 ≤ (τ - dist s x) ^ 2 - (τ - α) ^ 2)
    (hcov : thickening α X ⊆ ⋃ s ∈ S, ball s (r s)) :
    DeformsOnto (⋃ s ∈ S, ball s (r s)) X := by
  refine deformsOnto_of_forall_exists h hα hcov (fun u hu => ?_) fun u hu => ?_
  all_goals
    obtain ⟨s, hs, hus⟩ := mem_iUnion₂.1 hu
    obtain ⟨x, hx, hsx, hrs⟩ := hS s hs
    rw [mem_ball] at hus
  · have : r s ≤ τ - dist s x :=
      (sq_le_sq₀ (hr s hs) (sub_nonneg.2 hsx)).1 (by linarith [sq_nonneg (τ - α)])
    exact mem_thickening_iff.2 ⟨x, hx, by linarith [dist_triangle u s x]⟩
  · exact ⟨s, x, hx, hsx, (pow_le_pow_left₀ dist_nonneg hus.le 2).trans hrs,
      fun y hy => mem_iUnion₂.2 ⟨s, hs, hy.trans_lt hus⟩⟩

/-- **Reconstruction from a union of closed balls: the geometric argument.** The statement of
`deformsOnto_iUnion_ball` for closed balls and `α < τ`. -/
theorem deformsOnto_iUnion_closedBall (h : HasReachAtLeast X τ) (hα : 0 < α) (hατ : α < τ)
    {r : EuclideanSpace ℝ (Fin d) → ℝ} (hr : ∀ s ∈ S, 0 ≤ r s)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ τ ∧ r s ^ 2 ≤ (τ - dist s x) ^ 2 - (τ - α) ^ 2)
    (hcov : thickening α X ⊆ ⋃ s ∈ S, closedBall s (r s)) :
    DeformsOnto (⋃ s ∈ S, closedBall s (r s)) X := by
  refine deformsOnto_of_forall_exists h hα hcov (fun u hu => ?_) fun u hu => ?_
  all_goals
    obtain ⟨s, hs, hus⟩ := mem_iUnion₂.1 hu
    obtain ⟨x, hx, hsx, hrs⟩ := hS s hs
    rw [mem_closedBall] at hus
  · have : r s < τ - dist s x :=
      (sq_lt_sq₀ (hr s hs) (sub_nonneg.2 hsx)).1 (by linarith [pow_pos (sub_pos.2 hατ) 2])
    exact mem_thickening_iff.2 ⟨x, hx, by linarith [dist_triangle u s x]⟩
  · exact ⟨s, x, hx, hsx, (pow_le_pow_left₀ dist_nonneg hus 2).trans hrs,
      fun y hy => mem_iUnion₂.2 ⟨s, hs, hy.trans hus⟩⟩

/-- Every point near `X` is near the sample. -/
theorem thickening_subset_thickening_sample {r : ℝ} (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) :
    thickening (r - ε) X ⊆ thickening r S := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.1 hy
  obtain ⟨s, hs, hxs⟩ := hX x hx
  exact mem_thickening_iff.2 ⟨s, hs, by linarith [dist_triangle y x s]⟩

/-- **Reconstruction from a sample.** Let `X` be a set of reach at least `τ`. Let `S` be a set such
that every point of `X` has distance at most `ε` from a point of `S` and every point of `S` has
distance at most `η ≤ τ` from a point of `X`. If `r > 0` and `r² + (τ + ε - r)² ≤ (τ - η)²`, then
the union of the open balls of radius `r` about the points of `S` deformation retracts to `X`. -/
theorem deformsOnto_thickening_sample (h : HasReachAtLeast X τ) {r : ℝ} (hr : 0 < r)
    (hη : 0 ≤ η) (hητ : η ≤ τ) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η) (hc : r ^ 2 + (τ + ε - r) ^ 2 ≤ (τ - η) ^ 2) :
    DeformsOnto (thickening r S) X := by
  have hrη : r ≤ τ - η :=
    (sq_le_sq₀ hr.le (sub_nonneg.2 hητ)).1 (by linarith [sq_nonneg (τ + ε - r)])
  have hεr : ε < r := by
    by_contra! hle
    have h1 : τ ^ 2 ≤ (τ + ε - r) ^ 2 := pow_le_pow_left₀ (hη.trans hητ) (by linarith) 2
    have h2 : (τ - η) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2
    linarith [pow_pos hr 2]
  have hcov := thickening_subset_thickening_sample (r := r) hX
  rw [thickening_eq_biUnion_ball (E := S)] at hcov ⊢
  refine deformsOnto_iUnion_ball h (α := r - ε) (r := fun _ => r) (sub_pos.2 hεr)
    (fun _ _ => hr.le) (fun s hs => ?_) hcov
  obtain ⟨x, hx, hsx⟩ := hS s hs
  refine ⟨x, hx, hsx.trans hητ, ?_⟩
  have : (τ - η) ^ 2 ≤ (τ - dist s x) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2
  rw [show τ - (r - ε) = τ + ε - r by ring]
  linarith

/-- **Reconstruction from a sample with closed balls.** The statement of
`deformsOnto_thickening_sample` for the union of the closed balls of radius `r < τ` about the points
of `S`; here `S` need not be finite. -/
theorem deformsOnto_iUnion_closedBall_sample (h : HasReachAtLeast X τ) {r : ℝ} (hr : 0 < r)
    (hrτ : r < τ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hητ : η ≤ τ) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η) (hc : r ^ 2 + (τ + ε - r) ^ 2 ≤ (τ - η) ^ 2) :
    DeformsOnto (⋃ s ∈ S, closedBall s r) X := by
  have hεr : ε < r := by
    by_contra! hle
    have h1 : τ ^ 2 ≤ (τ + ε - r) ^ 2 := pow_le_pow_left₀ (hη.trans hητ) (by linarith) 2
    have h2 : (τ - η) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2
    linarith [pow_pos hr 2]
  have hcov := thickening_subset_thickening_sample (r := r) hX
  rw [thickening_eq_biUnion_ball (E := S)] at hcov
  refine deformsOnto_iUnion_closedBall h (α := r - ε) (r := fun _ => r) (sub_pos.2 hεr)
    (by linarith) (fun _ _ => hr.le) (fun s hs => ?_)
    (hcov.trans (iUnion₂_mono fun s _ => ball_subset_closedBall))
  obtain ⟨x, hx, hsx⟩ := hS s hs
  refine ⟨x, hx, hsx.trans hητ, ?_⟩
  have : (τ - η) ^ 2 ≤ (τ - dist s x) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 hητ) (by linarith) 2
  rw [show τ - (r - ε) = τ + ε - r by ring]
  linarith

/-- The radius `(τ - η) / √2` satisfies the condition of `deformsOnto_thickening_sample`. -/
theorem sq_add_sq_le_of_le (hε : 0 ≤ ε) (hη : 0 ≤ η) (hτ : 0 < τ)
    (hc : ε + √2 * η ≤ (√2 - 1) * τ) :
    η < τ ∧ ((τ - η) / √2) ^ 2 + (τ + ε - (τ - η) / √2) ^ 2 ≤ (τ - η) ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs : 0 < √2 := by positivity
  have hητ : η < τ := by nlinarith
  refine ⟨hητ, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (τ - η) / √2 := ⟨_, rfl⟩
  have hm' : τ - η = √2 * m := by rw [hm]; field_simp
  have hm0 : 0 < m := hm ▸ div_pos (sub_pos.2 hητ) hs
  rw [← hm, hm', mul_pow, h2]
  have h3 : τ + ε - m ≤ m := by nlinarith
  have h4 : 0 ≤ τ + ε - m := by nlinarith
  nlinarith [mul_le_mul h3 h3 h4 hm0.le]

/-- **Reconstruction from a sample, the condition on density and noise.** Let `X` be a set of reach
at least `τ > 0`. Let `S` be a set such that every point of `X` has distance at most `ε` from a
point of `S` and every point of `S` has distance at most `η` from a point of `X`. If
`ε + √2 η ≤ (√2 - 1) τ`, then the union of the open balls of radius `(τ - η) / √2` about the points
of `S` deformation retracts to `X`.

The condition is the one of D. Attali et al., arXiv:2206.10485, for sets of positive reach; they
show that for larger `ε` or `η` there are examples in which no radius gives the homology of `X`. -/
theorem deformsOnto_thickening_sample_of_le (h : HasReachAtLeast X τ) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ η) (hc : ε + √2 * η ≤ (√2 - 1) * τ) :
    DeformsOnto (thickening ((τ - η) / √2) S) X := by
  obtain ⟨hητ, hr⟩ := sq_add_sq_le_of_le hε hη hτ hc
  exact deformsOnto_thickening_sample h (div_pos (sub_pos.2 hητ) (by positivity)) hη hητ.le hX hS hr

/-- **Reconstruction from a set at small Hausdorff distance.** If two sets `X`, of reach at least
`τ > 0`, and `S` are such that each point of one of them has distance at most `ε ≤ (3 - √8) τ` from
the other one, then the union of the open balls of radius `(τ - ε) / √2` about the points of `S`
deformation retracts to `X`. -/
theorem deformsOnto_thickening_sample_of_le_three_sub_sqrt_eight (h : HasReachAtLeast X τ)
    (hτ : 0 < τ) (hε : 0 ≤ ε) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε)
    (hS : ∀ s ∈ S, ∃ x ∈ X, dist s x ≤ ε) (hc : ε ≤ (3 - √8) * τ) :
    DeformsOnto (thickening ((τ - ε) / √2) S) X := by
  refine deformsOnto_thickening_sample_of_le h hτ hε hε hX hS ?_
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [h8] at hc
  calc ε + √2 * ε = (1 + √2) * ε := by ring
    _ ≤ (1 + √2) * ((3 - 2 * √2) * τ) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (√2 - 1) * τ + (2 * τ) * (2 - √2 ^ 2) := by ring
    _ = (√2 - 1) * τ := by rw [h2]; ring

/-- **Reconstruction from a sample in the set.** Let `X` be a set of reach at least `τ`, and let
`S ⊆ X` be such that every point of `X` has distance at most `r / 2` from a point of `S`. If
`0 < r ≤ 4/5 τ`, then the union of the open balls of radius `r` about the points of `S` deformation
retracts to `X`. -/
theorem deformsOnto_thickening_of_subset_of_le_four_fifths (h : HasReachAtLeast X τ) {r : ℝ}
    (hr : 0 < r) (hrτ : r ≤ 4 / 5 * τ) (hSX : S ⊆ X) (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s ≤ r / 2) :
    DeformsOnto (thickening r S) X :=
  deformsOnto_thickening_sample h hr (ε := r / 2) (η := 0) le_rfl (by linarith) hX
    (fun s hs => ⟨s, hSX hs, by simp⟩) (by nlinarith)

/-- **The theorem of Niyogi, Smale and Weinberger, for sets of positive reach.** Let `X` be a set of
reach at least `τ`, and let `S ⊆ X` be such that every point of `X` has distance less than `r / 2`
from a point of `S`. If `0 < r < √(3/5) τ`, then the union of the open balls of radius `r` about the
points of `S` deformation retracts to `X`.

P. Niyogi, S. Smale and S. Weinberger, *Finding the homology of submanifolds with high confidence
from random samples* (2008), prove this for compact submanifolds `X` and finite samples. -/
theorem deformsOnto_thickening_of_subset_of_lt_sqrt (h : HasReachAtLeast X τ) {r : ℝ}
    (hr : 0 < r) (hrτ : r < √(3 / 5) * τ) (hSX : S ⊆ X)
    (hX : ∀ x ∈ X, ∃ s ∈ S, dist x s < r / 2) :
    DeformsOnto (thickening r S) X := by
  have h1 : √(3 / 5) ≤ 4 / 5 := Real.sqrt_le_iff.2 (by norm_num)
  have hτ : 0 < τ := pos_of_mul_pos_right (hr.trans hrτ) (Real.sqrt_nonneg _)
  exact deformsOnto_thickening_of_subset_of_le_four_fifths h hr
    (hrτ.le.trans (mul_le_mul_of_nonneg_right h1 hτ.le)) hSX
    fun x hx => (hX x hx).imp fun s hs => ⟨hs.1, hs.2.le⟩

end TopComb.HomologyInference
