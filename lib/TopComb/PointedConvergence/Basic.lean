module

public import TopComb.MetricConvergence.ApproxIsometry

/-!
# Pointed convergence of metric spaces

Let `X i` be metric spaces with points `p i`, for `i` in an index type with a filter `l`, and let
`q` be a point of a metric space `Y`. The pointed spaces `(X i, p i)` converge to `(Y, q)` in the
sense of Gromov and Hausdorff if for all `r` and `ε > 0` there are, for all `i` in a set of the
filter, maps `f : X i → Y` that send `p i` to `q`, change the distances in the ball of radius `r`
about `p i` by at most `ε`, and whose values on this ball come `ε`-close to every point of the ball
of radius `r - ε` about `q`.

The maps are defined on the whole space, and nothing is demanded outside the ball. Balls are closed,
and all inequalities are weak; `tendstoPointed_iff_ball` is the form with open balls and strict
inequalities. No completeness or compactness is assumed.

## Main definitions

* `IsPointedApprox r ε p q f`: the conditions above on one map `f : X → Y`.
* `TendstoPointed p l q`: the pointed spaces `(X i, p i)` converge to `(Y, q)` along `l`.
* `PointedIsometric p q`: there is an isometry of `X` onto `Y` that sends `p` to `q`.

## Main results

* `IsPointedApprox.comp`, `IsPointedApprox.exists_inverse`: composition and approximate inverse.
* `tendstoPointed_iff_ball`, `tendstoPointed_iff_exists_symm`, `tendstoPointed_iff_one_div`,
  `TendstoPointed.exists_maps`, `tendstoPointed_iff_seq`: equivalent forms.
* `TendstoPointed.of_approx`: families of pointed spaces that are close to each other have the same
  limits.
* `TendstoPointed.eventually_exists_points`: finite sets of points of the limit are approximated,
  with all their distances, by points of the spaces `X i`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.1
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence

namespace TopComb.PointedConvergence

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-! ### Approximations on a ball -/

/-- The map `f : X → Y` is an **approximation of the pointed space `(Y, q)` by `(X, p)` on the ball
of radius `r`, with error `ε`**: it sends `p` to `q`, it changes the distances in the closed ball of
radius `r` about `p` by at most `ε`, and every point of the closed ball of radius `r - ε` about `q`
is at distance at most `ε` from the image of the ball. -/
structure IsPointedApprox (r ε : ℝ) (p : X) (q : Y) (f : X → Y) : Prop where
  map_base : f p = q
  abs_dist_sub_le : ∀ ⦃x⦄, x ∈ closedBall p r → ∀ ⦃x'⦄, x' ∈ closedBall p r →
    |dist (f x) (f x') - dist x x'| ≤ ε
  exists_dist_le : ∀ ⦃y⦄, y ∈ closedBall q (r - ε) → ∃ x ∈ closedBall p r, dist (f x) y ≤ ε

variable {r r' ε ε' δ : ℝ} {p : X} {q : Y} {o : Z} {f f' : X → Y} {g : Y → Z}

namespace IsPointedApprox

theorem nonneg (hf : IsPointedApprox r ε p q f) (hr : 0 ≤ r) : 0 ≤ ε :=
  (abs_nonneg _).trans (hf.abs_dist_sub_le (mem_closedBall_self hr) (mem_closedBall_self hr))

theorem dist_le (hf : IsPointedApprox r ε p q f) {x x' : X} (hx : x ∈ closedBall p r)
    (hx' : x' ∈ closedBall p r) : dist (f x) (f x') ≤ dist x x' + ε := by
  linarith [(abs_le.1 (hf.abs_dist_sub_le hx hx')).2]

theorem dist_le' (hf : IsPointedApprox r ε p q f) {x x' : X} (hx : x ∈ closedBall p r)
    (hx' : x' ∈ closedBall p r) : dist x x' ≤ dist (f x) (f x') + ε := by
  linarith [(abs_le.1 (hf.abs_dist_sub_le hx hx')).1]

theorem dist_base_le (hf : IsPointedApprox r ε p q f) {x : X} (hx : x ∈ closedBall p r) :
    dist (f x) q ≤ dist x p + ε := by
  have h := hf.dist_le hx (mem_closedBall_self (dist_nonneg.trans hx))
  rwa [hf.map_base] at h

theorem dist_base_le' (hf : IsPointedApprox r ε p q f) {x : X} (hx : x ∈ closedBall p r) :
    dist x p ≤ dist (f x) q + ε := by
  have h := hf.dist_le' hx (mem_closedBall_self (dist_nonneg.trans hx))
  rwa [hf.map_base] at h

/-- The ball of radius `r` is mapped to the ball of radius `r + ε`. -/
theorem mapsTo_closedBall (hf : IsPointedApprox r ε p q f) :
    MapsTo f (closedBall p r) (closedBall q (r + ε)) := fun x hx ↦ by
  have h : dist x p ≤ r := hx
  exact (hf.dist_base_le hx).trans (by linarith)

/-- A point `y` of the ball of radius `r - ε` is `ε`-close to the image of a point whose distance
from `p` is at most `d(y, q) + 2ε`. -/
theorem exists_dist_le_of_mem (hf : IsPointedApprox r ε p q f) {y : Y}
    (hy : y ∈ closedBall q (r - ε)) :
    ∃ x ∈ closedBall p r, dist (f x) y ≤ ε ∧ dist x p ≤ dist y q + 2 * ε := by
  obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le hy
  exact ⟨x, hx, hxy, by linarith [hf.dist_base_le' hx, dist_triangle (f x) y q]⟩

/-- An approximation on a ball is an approximation on smaller balls, with twice the error. -/
theorem mono (hf : IsPointedApprox r ε p q f) (hr : r' ≤ r) (h : 2 * ε ≤ ε') (hε : 0 ≤ ε) :
    IsPointedApprox r' ε' p q f where
  map_base := hf.map_base
  abs_dist_sub_le x hx x' hx' := (hf.abs_dist_sub_le (closedBall_subset_closedBall hr hx)
    (closedBall_subset_closedBall hr hx')).trans (by linarith)
  exists_dist_le y hy := by
    have hy' : dist y q ≤ r' - ε' := hy
    obtain ⟨x, -, hxy, hx⟩ := hf.exists_dist_le_of_mem (y := y)
      (mem_closedBall.2 (by linarith))
    exact ⟨x, mem_closedBall.2 (by linarith), hxy.trans (by linarith)⟩

/-- Only the values of the map on the ball matter. -/
theorem congr (hf : IsPointedApprox r ε p q f) (h0 : f' p = q) (h : EqOn f f' (closedBall p r)) :
    IsPointedApprox r ε p q f' where
  map_base := h0
  abs_dist_sub_le x hx x' hx' := by rw [← h hx, ← h hx']; exact hf.abs_dist_sub_le hx hx'
  exists_dist_le y hy := by
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le hy
    exact ⟨x, hx, by rwa [← h hx]⟩

/-- **Composition.** If `f` is an approximation on the ball of radius `r` with error `ε` and `g` is
an approximation on a ball of radius at least `r + ε` with error `δ`, then `g ∘ f` is an
approximation on the ball of radius `r` with error `ε + 2δ`. -/
theorem comp (hg : IsPointedApprox r' δ q o g) (hf : IsPointedApprox r ε p q f) (hr : r + ε ≤ r')
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : IsPointedApprox r (ε + 2 * δ) p o (g ∘ f) where
  map_base := by rw [Function.comp_apply, hf.map_base, hg.map_base]
  abs_dist_sub_le x hx x' hx' := by
    have h1 := abs_le.1 (hf.abs_dist_sub_le hx hx')
    have h2 := abs_le.1 (hg.abs_dist_sub_le (closedBall_subset_closedBall hr
      (hf.mapsTo_closedBall hx)) (closedBall_subset_closedBall hr (hf.mapsTo_closedBall hx')))
    exact abs_le.2 ⟨by simp only [Function.comp_apply]; linarith,
      by simp only [Function.comp_apply]; linarith⟩
  exists_dist_le z hz := by
    have hz' : dist z o ≤ r - (ε + 2 * δ) := hz
    obtain ⟨y, hy, hyz, hyq⟩ := hg.exists_dist_le_of_mem (y := z) (mem_closedBall.2 (by linarith))
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le (y := y) (mem_closedBall.2 (by linarith))
    refine ⟨x, hx, ?_⟩
    have h1 := hg.dist_le (closedBall_subset_closedBall hr (hf.mapsTo_closedBall hx)) hy
    exact (dist_triangle (g (f x)) (g y) z).trans (by linarith)

/-- **Approximate inverse.** An approximation `f` on the ball of radius `r` with error `ε` has an
approximation `g` in the other direction on the ball of radius `r - ε`, with error `3ε`, such that
`f ∘ g` is `ε`-close and `g ∘ f` is `2ε`-close to the identity on balls. -/
theorem exists_inverse (hf : IsPointedApprox r ε p q f) (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    ∃ g : Y → X, IsPointedApprox (r - ε) (3 * ε) q p g ∧
      (∀ y ∈ closedBall q (r - ε), g y ∈ closedBall p r ∧ dist (f (g y)) y ≤ ε) ∧
      ∀ x ∈ closedBall p (r - 2 * ε), dist (g (f x)) x ≤ 2 * ε := by
  classical
  have : Nonempty X := ⟨p⟩
  choose! g₀ hg₀ using fun y ↦ hf.exists_dist_le (y := y)
  let g (y : Y) : X := if y = q then p else g₀ y
  have hgq : g q = p := ite_eq_left rfl
  have hg (y : Y) (hy : y ∈ closedBall q (r - ε)) :
      g y ∈ closedBall p r ∧ dist (f (g y)) y ≤ ε := by
    by_cases h : y = q
    · rw [h, hgq, hf.map_base, dist_self]
      exact ⟨mem_closedBall_self hr, hε⟩
    · simpa only [g, ite_eq_right h] using hg₀ y hy
  have hgf (x : X) (hx : x ∈ closedBall p (r - 2 * ε)) : dist (g (f x)) x ≤ 2 * ε := by
    have hx' : dist x p ≤ r - 2 * ε := hx
    have hxr : x ∈ closedBall p r := mem_closedBall.2 (by linarith)
    have h1 := hg (f x) (mem_closedBall.2 (by linarith [hf.dist_base_le hxr]))
    linarith [hf.dist_le' h1.1 hxr]
  refine ⟨g, ⟨hgq, fun y hy y' hy' ↦ ?_, fun x hx ↦ ?_⟩, hg, hgf⟩
  · have h1 := hg y hy
    have h2 := hg y' hy'
    have h3 := abs_le.1 (hf.abs_dist_sub_le h1.1 h2.1)
    have h4 := dist_triangle4 (f (g y)) y y' (f (g y'))
    have h5 := dist_triangle4 y (f (g y)) (f (g y')) y'
    rw [dist_comm y'] at h4
    rw [dist_comm y (f _)] at h5
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hx' : dist x p ≤ r - ε - 3 * ε := hx
    have hxr : x ∈ closedBall p r := mem_closedBall.2 (by linarith)
    exact ⟨f x, mem_closedBall.2 (by linarith [hf.dist_base_le hxr]),
      (hgf x (mem_closedBall.2 (by linarith))).trans (by linarith)⟩

/-- A map with the metric properties of an approximation with error `ε` that sends `p` to a point at
distance at most `ε` from `q` becomes an approximation with error `2ε` when its value at `p` is
replaced by `q`. -/
theorem of_dist_base_le [DecidableEq X] (h0 : dist (f p) q ≤ ε)
    (h1 : ∀ ⦃x⦄, x ∈ closedBall p r → ∀ ⦃x'⦄, x' ∈ closedBall p r →
      |dist (f x) (f x') - dist x x'| ≤ ε)
    (h2 : ∀ ⦃y⦄, y ∈ closedBall q (r - 2 * ε) → ∃ x ∈ closedBall p r, dist (f x) y ≤ ε) :
    IsPointedApprox r (2 * ε) p q (Function.update f p q) := by
  have hε : 0 ≤ ε := dist_nonneg.trans h0
  have h (x : X) (hx : x ∈ closedBall p r) :
      |dist (Function.update f p q x) q - dist x p| ≤ 2 * ε := by
    by_cases hxp : x = p
    · simpa [hxp] using hε
    · rw [Function.update_of_ne hxp]
      have h3 := abs_le.1 (h1 hx (mem_closedBall_self (dist_nonneg.trans hx)))
      exact abs_le.2 ⟨by linarith [dist_triangle (f x) q (f p), dist_comm q (f p)],
        by linarith [dist_triangle (f x) (f p) q]⟩
  refine ⟨Function.update_self .., fun x hx x' hx' ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hxp : x = p
    · rw [hxp, Function.update_self, dist_comm, dist_comm p]
      exact h x' hx'
    · by_cases hxp' : x' = p
      · rw [hxp', Function.update_self]
        exact h x hx
      · rw [Function.update_of_ne hxp, Function.update_of_ne hxp']
        exact (h1 hx hx').trans (by linarith)
  · obtain ⟨x, hx, hxy⟩ := h2 hy
    refine ⟨x, hx, ?_⟩
    by_cases hxp : x = p
    · rw [hxp, Function.update_self]
      rw [hxp] at hxy
      linarith [dist_triangle q (f p) y, dist_comm q (f p)]
    · rw [Function.update_of_ne hxp]
      linarith

/-- A map that is `δ`-close on the ball to an approximation is an approximation. -/
theorem of_dist_le (hf : IsPointedApprox r ε p q f) (h0 : f' p = q)
    (h : ∀ x ∈ closedBall p r, dist (f x) (f' x) ≤ δ) (hδ : 0 ≤ δ) :
    IsPointedApprox r (ε + 2 * δ) p q f' where
  map_base := h0
  abs_dist_sub_le x hx x' hx' := by
    have h1 := abs_le.1 (hf.abs_dist_sub_le hx hx')
    have h2 := dist_triangle4 (f x) (f' x) (f' x') (f x')
    have h3 := dist_triangle4 (f' x) (f x) (f x') (f' x')
    have h4 := h x hx
    have h5 := h x' hx'
    rw [dist_comm (f' x') (f x')] at h2
    rw [dist_comm (f' x) (f x)] at h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exists_dist_le y hy := by
    obtain ⟨x, hx, hxy⟩ := hf.exists_dist_le (y := y)
      (closedBall_subset_closedBall (by linarith) hy)
    refine ⟨x, hx, ?_⟩
    linarith [dist_triangle_left (f' x) y (f x), h x hx]

end IsPointedApprox

/-- An `ε`-isometry that sends `p` to `q` is an approximation on all balls, with error `2ε`. -/
theorem _root_.TopComb.MetricConvergence.IsApproxIsometry.isPointedApprox
    (hf : IsApproxIsometry ε f) (h0 : f p = q) (r : ℝ) : IsPointedApprox r (2 * ε) p q f where
  map_base := h0
  abs_dist_sub_le x _ x' _ := (hf.abs_dist_sub_le x x').trans (by
    linarith [@IsApproxIsometry.nonneg _ _ _ _ _ _ ⟨x⟩ hf])
  exists_dist_le y hy := by
    have hε := @IsApproxIsometry.nonneg _ _ _ _ _ _ ⟨p⟩ hf
    have hy' : dist y q ≤ r - 2 * ε := hy
    obtain ⟨x, hx⟩ := hf.exists_dist_le y
    refine ⟨x, mem_closedBall.2 ?_, by linarith⟩
    have := hf.dist_le' x p
    rw [h0] at this
    linarith [dist_triangle (f x) y q]

theorem isPointedApprox_id (hε : 0 ≤ ε) (r : ℝ) (p : X) : IsPointedApprox r ε p p id where
  map_base := rfl
  abs_dist_sub_le x _ x' _ := by simpa using hε
  exists_dist_le y hy := ⟨y, closedBall_subset_closedBall (by linarith) hy, by simpa using hε⟩

/-- An isometry onto `Y` that sends `p` to `q` is an approximation on all balls. -/
theorem _root_.IsometryEquiv.isPointedApprox (e : X ≃ᵢ Y) (h0 : e p = q) (hε : 0 ≤ ε) (r : ℝ) :
    IsPointedApprox r ε p q e :=
  ((e.isApproxIsometry.isPointedApprox h0 r).mono le_rfl (by simpa) (by simp))

/-- A map whose restriction to the closed ball of radius `r` is an `ε`-isometry onto the closed ball
of radius `r` is an approximation. -/
theorem IsPointedApprox.of_restrict (hr : 0 ≤ r) (h0 : f p = q)
    {F : closedBall p r → closedBall q r} (hF : IsApproxIsometry ε F)
    (h : ∀ x : closedBall p r, f x = F x) : IsPointedApprox r ε p q f where
  map_base := h0
  abs_dist_sub_le x hx x' hx' := by
    rw [h ⟨x, hx⟩, h ⟨x', hx'⟩]
    exact hF.abs_dist_sub_le ⟨x, hx⟩ ⟨x', hx'⟩
  exists_dist_le y hy := by
    have hε : 0 ≤ ε := @IsApproxIsometry.nonneg _ _ _ _ _ _ ⟨p, mem_closedBall_self hr⟩ hF
    obtain ⟨x, hx⟩ := hF.exists_dist_le ⟨y, closedBall_subset_closedBall (by linarith) hy⟩
    exact ⟨x, x.2, by rw [h x]; exact hx⟩

/-! ### Pointed convergence -/

/-- **Pointed convergence in the sense of Gromov and Hausdorff.** The pointed spaces `(X i, p i)`
converge to `(Y, q)` along the filter `l` if for every `r` and every `ε > 0` there is eventually a
map `f : X i → Y` with `f (p i) = q` that changes the distances in the ball of radius `r` about
`p i` by at most `ε` and whose values on this ball come `ε`-close to every point of the ball of
radius `r - ε` about `q` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 8.1.1). For a sequence take `l = atTop`. -/
def TendstoPointed {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i)
    (l : Filter ι) (q : Y) : Prop :=
  ∀ r : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∃ f : X i → Y, IsPointedApprox r ε (p i) q f

/-- The pointed spaces `(X, p)` and `(Y, q)` are **isometric as pointed spaces**: there is an
isometry of `X` onto `Y` that sends `p` to `q` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 8.1.6). -/
def PointedIsometric (p : X) (q : Y) : Prop := ∃ e : X ≃ᵢ Y, e p = q

theorem PointedIsometric.refl (p : X) : PointedIsometric p p := ⟨.refl X, rfl⟩

theorem PointedIsometric.symm (h : PointedIsometric p q) : PointedIsometric q p :=
  let ⟨e, he⟩ := h
  ⟨e.symm, by rw [← he, e.symm_apply_apply]⟩

theorem PointedIsometric.trans (h : PointedIsometric p q) (h' : PointedIsometric q o) :
    PointedIsometric p o :=
  let ⟨e, he⟩ := h
  let ⟨e', he'⟩ := h'
  ⟨e.trans e', by rw [IsometryEquiv.trans_apply, he, he']⟩

section Convergence

variable {ι : Type*} {l : Filter ι} {X X' : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, PseudoMetricSpace (X' i)] {p : ∀ i, X i} {p' : ∀ i, X' i}

/-- It suffices to have the approximations for large radii, with errors at most a constant times
`ε`. -/
theorem tendstoPointed_of_forall_ge (C : ℝ) (r₀ : ℝ) (h : ∀ r ≥ r₀, ∀ ε > 0, ε ≤ 1 → ∀ᶠ i in l,
      ∃ f : X i → Y, IsPointedApprox r (C * ε) (p i) q f) :
    TendstoPointed p l q := fun r ε hε ↦ by
  have hC : 0 < 2 * (|C| + 1) := by positivity
  filter_upwards [h (max (max r r₀) 0) ((le_max_right _ _).trans (le_max_left _ _))
    (min 1 (ε / (2 * (|C| + 1)))) (lt_min one_pos (by positivity)) (min_le_left _ _)] with i hi
  obtain ⟨f, hf⟩ := hi
  have h1 := hf.nonneg (le_max_right _ _)
  refine ⟨f, hf.mono ((le_max_left _ _).trans (le_max_left _ _)) ?_ h1⟩
  have h2 : min 1 (ε / (2 * (|C| + 1))) ≤ ε / (2 * (|C| + 1)) := min_le_right _ _
  have h3 : 0 < min 1 (ε / (2 * (|C| + 1))) := lt_min one_pos (by positivity)
  rw [le_div_iff₀ hC] at h2
  nlinarith [le_abs_self C]

theorem TendstoPointed.mono_filter {l' : Filter ι} (h : TendstoPointed p l q) (hl : l' ≤ l) :
    TendstoPointed p l' q := fun r ε hε ↦ hl (h r ε hε)

theorem TendstoPointed.comp {κ : Type*} {k : Filter κ} (h : TendstoPointed p l q) {φ : κ → ι}
    (hφ : Tendsto φ k l) : TendstoPointed (fun j ↦ p (φ j)) k q :=
  fun r ε hε ↦ hφ.eventually (h r ε hε)

/-- For a countably generated filter, for example `atTop` on `ℕ` or `ℝ` and `𝓝[>] 0` on `ℝ`,
convergence means convergence along every sequence of parameters. -/
theorem tendstoPointed_iff_seq [l.IsCountablyGenerated] :
    TendstoPointed p l q ↔
      ∀ u : ℕ → ι, Tendsto u atTop l → TendstoPointed (fun n ↦ p (u n)) atTop q :=
  ⟨fun h _ hu ↦ h.comp hu, fun h r ε hε ↦
    eventually_iff_seq_eventually.2 fun u hu ↦ h u hu r ε hε⟩

/-- A constant family converges to itself. -/
theorem tendstoPointed_const (l : Filter ι) (q : Y) : TendstoPointed (fun _ : ι ↦ q) l q :=
  fun r _ hε ↦ .of_forall fun _ ↦ ⟨id, isPointedApprox_id hε.le r q⟩

/-- **Close families have the same limits.** Let `(X' i, p' i)` be a second family such that for all
`r` and `ε > 0` there is eventually an approximation `X' i → X i` on the ball of radius `r` with
error `ε`. If the spaces `(X i, p i)` converge to `(Y, q)`, then so do the spaces
`(X' i, p' i)`. -/
theorem TendstoPointed.of_approx (h : TendstoPointed p l q)
    (h' : ∀ r : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∃ g : X' i → X i, IsPointedApprox r ε (p' i) (p i) g) :
    TendstoPointed p' l q := by
  refine tendstoPointed_of_forall_ge 3 0 fun r _ ε hε _ ↦ ?_
  filter_upwards [h (r + ε) ε hε, h' r ε hε] with i ⟨f, hf⟩ ⟨g, hg⟩
  exact ⟨f ∘ g, by convert hf.comp hg le_rfl hε.le hε.le using 1; ring⟩

/-- The same with approximations `X i → X' i`. -/
theorem TendstoPointed.of_approx' (h : TendstoPointed p l q)
    (h' : ∀ r : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∃ g : X i → X' i, IsPointedApprox r ε (p i) (p' i) g) :
    TendstoPointed p' l q := by
  refine h.of_approx fun r ε hε ↦ ?_
  filter_upwards [h' (max r 0 + ε / 6) (ε / 6) (by positivity)] with i ⟨g, hg⟩
  obtain ⟨g', hg', -⟩ := hg.exists_inverse (by positivity) (by positivity)
  exact ⟨g', hg'.mono (by linarith [le_max_left r 0]) (by linarith) (by positivity)⟩

/-- If the spaces `(X i, p i)` and `(X' i, p' i)` are isometric as pointed spaces, they have the
same limits. -/
theorem TendstoPointed.congr (h : TendstoPointed p l q)
    (h' : ∀ᶠ i in l, PointedIsometric (p' i) (p i)) : TendstoPointed p' l q :=
  h.of_approx fun r _ hε ↦ h'.mono fun _ ⟨e, he⟩ ↦ ⟨e, e.isPointedApprox he hε.le r⟩

/-- A space that is isometric to a limit is a limit. -/
theorem TendstoPointed.congr_limit (h : TendstoPointed p l q) (h' : PointedIsometric q o) :
    TendstoPointed p l o := by
  obtain ⟨e, he⟩ := h'
  refine tendstoPointed_of_forall_ge 3 0 fun r _ ε hε _ ↦ ?_
  filter_upwards [h r ε hε] with i ⟨f, hf⟩
  exact ⟨e ∘ f, by
    convert (e.isPointedApprox he hε.le (r + ε)).comp hf le_rfl hε.le hε.le using 1; ring⟩

/-- **Convergence by maps in the other direction**, from the limit to the spaces `X i`. -/
theorem tendstoPointed_iff_exists_symm :
    TendstoPointed p l q ↔
      ∀ r : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∃ g : Y → X i, IsPointedApprox r ε q (p i) g := by
  refine ⟨fun h r ε hε ↦ ?_, fun h r ε hε ↦ ?_⟩ <;>
  · filter_upwards [h (max r 0 + ε / 6) (ε / 6) (by positivity)] with i ⟨g, hg⟩
    obtain ⟨g', hg', -⟩ := hg.exists_inverse (by positivity) (by positivity)
    exact ⟨g', hg'.mono (by linarith [le_max_left r 0]) (by linarith) (by positivity)⟩

/-- Radius and error can be combined into one parameter. -/
theorem tendstoPointed_iff_one_div :
    TendstoPointed p l q ↔
      ∀ ε > 0, ∀ᶠ i in l, ∃ f : X i → Y, IsPointedApprox (1 / ε) ε (p i) q f := by
  refine ⟨fun h ε hε ↦ h _ ε hε, fun h r ε hε ↦ ?_⟩
  have hδ : 0 < min (ε / 2) (1 / (|r| + 1)) := lt_min (by positivity) (by positivity)
  filter_upwards [h _ hδ] with i ⟨f, hf⟩
  refine ⟨f, hf.mono ?_ (by linarith [min_le_left (ε / 2) (1 / (|r| + 1))]) hδ.le⟩
  rw [le_div_iff₀ hδ]
  have h1 : min (ε / 2) (1 / (|r| + 1)) ≤ 1 / (|r| + 1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith [le_abs_self r, abs_nonneg r]

/-- It suffices to consider radii `n` and errors `1 / (n + 1)`. -/
theorem tendstoPointed_iff_nat :
    TendstoPointed p l q ↔ ∀ n : ℕ, ∀ᶠ i in l, ∃ f : X i → Y,
      IsPointedApprox n (1 / ((n : ℝ) + 1)) (p i) q f := by
  refine ⟨fun h n ↦ h _ _ (by positivity), fun h r ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  obtain ⟨m', hm'⟩ := exists_nat_ge r
  have h1 : (m : ℝ) ≤ max m m' := by exact_mod_cast le_max_left m m'
  have h2 : (m' : ℝ) ≤ max m m' := by exact_mod_cast le_max_right m m'
  filter_upwards [h (max m m')] with i ⟨f, hf⟩
  refine ⟨f, hf.mono (hm'.trans h2) ?_ (by positivity)⟩
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hm
  nlinarith

/-- **One map for all balls.** If there is a function on the index set that tends to infinity, for
example for sequences, then a convergent family has maps `f i : X i → Y` such that for all `r` and
`ε > 0` the map `f i` is eventually an approximation on the ball of radius `r` with error `ε`. -/
theorem TendstoPointed.exists_maps (h : TendstoPointed p l q) {k : ι → ℕ}
    (hk : Tendsto k l atTop) :
    ∃ f : ∀ i, X i → Y, ∀ r : ℝ, ∀ ε > 0, ∀ᶠ i in l, IsPointedApprox r ε (p i) q (f i) := by
  classical
  have h' := tendstoPointed_iff_nat.1 h
  let P (i : ι) (n : ℕ) : Prop := ∃ f : X i → Y, IsPointedApprox n (1 / ((n : ℝ) + 1)) (p i) q f
  let N (i : ι) : ℕ := Nat.findGreatest (P i) (k i)
  let F (i : ι) : X i → Y := if hi : P i (N i) then hi.choose else fun _ ↦ q
  refine ⟨F, fun r ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  obtain ⟨m', hm'⟩ := exists_nat_ge r
  filter_upwards [h' (max m m'), hk.eventually_ge_atTop (max m m')] with i hi hki
  have h0 : P i (N i) := Nat.findGreatest_spec hki hi
  have h1 : max m m' ≤ N i := Nat.le_findGreatest hki hi
  have h2 : (m : ℝ) ≤ N i := by exact_mod_cast (le_max_left m m').trans h1
  have h3 : (m' : ℝ) ≤ N i := by exact_mod_cast (le_max_right m m').trans h1
  have h4 : F i = h0.choose := dite_eq_left h0
  rw [h4]
  refine h0.choose_spec.mono (by linarith) ?_ (by positivity)
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hm
  nlinarith

/-- **The printed form of the definition**, with open balls, maps on the balls, and strict
inequalities (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 8.1.1). -/
theorem tendstoPointed_iff_ball :
    TendstoPointed p l q ↔ ∀ r > 0, ∀ ε > 0, ∀ᶠ i in l, ∃ f : ball (p i) r → Y,
      (∀ h, f ⟨p i, h⟩ = q) ∧ (∃ ε' < ε, ∀ x x', |dist (f x) (f x') - dist x x'| ≤ ε') ∧
        ball q (r - ε) ⊆ thickening ε (range f) := by
  classical
  refine ⟨fun h r hr ε hε ↦ ?_, fun h ↦ tendstoPointed_of_forall_ge 2 1 fun r hr ε hε hε1 ↦ ?_⟩
  · filter_upwards [h r (ε / 3) (by positivity)] with i ⟨f, hf⟩
    refine ⟨fun x ↦ f x, fun _ ↦ hf.map_base, ⟨ε / 3, by linarith, fun x x' ↦
      hf.abs_dist_sub_le (ball_subset_closedBall x.2) (ball_subset_closedBall x'.2)⟩,
      fun y hy ↦ ?_⟩
    have hy' : dist y q < r - ε := hy
    obtain ⟨x, -, hxy, hx⟩ := hf.exists_dist_le_of_mem (y := y) (mem_closedBall.2 (by linarith))
    exact mem_thickening_iff.2 ⟨f x, ⟨⟨x, mem_ball.2 (by linarith)⟩, rfl⟩,
      by rw [dist_comm]; linarith⟩
  · filter_upwards [h (r + ε) (by linarith) ε hε] with i ⟨f, h0, ⟨ε', hε', h1⟩, h2⟩
    have hsub : closedBall (p i) r ⊆ ball (p i) (r + ε) := closedBall_subset_ball (by linarith)
    let F (x : X i) : Y := if hx : x ∈ ball (p i) (r + ε) then f ⟨x, hx⟩ else q
    have hF (x : X i) (hx : x ∈ ball (p i) (r + ε)) : F x = f ⟨x, hx⟩ := dite_eq_left hx
    have hp : p i ∈ ball (p i) (r + ε) := mem_ball_self (by linarith)
    refine ⟨F, by rw [hF _ hp, h0], fun x hx x' hx' ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hF x (hsub hx), hF x' (hsub hx')]
      exact (h1 _ _).trans (by linarith)
    · have hy' : dist y q ≤ r - 2 * ε := hy
      obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := mem_thickening_iff.1 (h2 (mem_ball.2 (by linarith)))
      have h3 := (abs_le.1 (h1 x ⟨p i, hp⟩)).1
      rw [h0] at h3
      have h4 : dist (x : X i) (p i) ≤ r := by
        change _ ≤ dist (f x) q - dist (x : X i) (p i) at h3
        linarith [dist_triangle (f x) y q, dist_comm (f x) y]
      exact ⟨x, h4, by rw [hF x x.2, dist_comm]; linarith⟩

/-- **Finite sets of points.** Finitely many points of the limit are approximated, together with all
their distances from each other and from the base point, by points of the spaces `X i`. -/
theorem TendstoPointed.eventually_exists_points (h : TendstoPointed p l q) {κ : Type*} [Finite κ]
    (y : κ → Y) (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ x : κ → X i, (∀ a, |dist (x a) (p i) - dist (y a) q| ≤ ε) ∧
      ∀ a b, |dist (x a) (x b) - dist (y a) (y b)| ≤ ε := by
  obtain ⟨R, hR⟩ := (finite_range fun a ↦ dist (y a) q).bddAbove
  filter_upwards [tendstoPointed_iff_exists_symm.1 h R ε hε] with i ⟨g, hg⟩
  have hy (a : κ) : y a ∈ closedBall q R := hR ⟨a, rfl⟩
  refine ⟨g ∘ y, fun a ↦ ?_, fun a b ↦ hg.abs_dist_sub_le (hy a) (hy b)⟩
  have h1 := hg.abs_dist_sub_le (hy a) (mem_closedBall_self (dist_nonneg.trans (hy a)))
  rwa [hg.map_base] at h1

end Convergence

end TopComb.PointedConvergence
