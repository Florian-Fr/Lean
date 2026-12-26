module

public import TopComb.SplittingTheorem.Quadratic
public import TopComb.SplittingTheorem.Rays

/-!
# Parallel lines in a space of nonnegative curvature

Let `X` be a complete geodesic space of nonnegative curvature in the sense of Alexandrov and
`γ : ℝ → X` a line.

* A line `l` is *directed by* `γ` if `footParam γ (l t) = t` for all `t` (`IsDirectedBy`): the point
  of `γ` nearest to `l t` is `γ t`. Two lines directed by `γ` satisfy
  `d(l s, l' t)² = (s - t)² + d(l 0, l' 0)²` (`IsDirectedBy.dist_sq`).
* Two lines `γ` and `σ` are *parallel* if the distances between their points are those of two
  parallel lines in the Euclidean plane: `d(γ s, σ t)² = (s - (ε t + a))² + c` with `ε = 1` or `ε =
  -1` (`ParallelLines`).
* Through every point of `X` there is exactly one line parallel to `γ`, up to the parametrization
  (`exists_isDirectedBy`, `ParallelLines.range_eq`), and being parallel is an equivalence relation
  (`ParallelLines.symm`, `ParallelLines.trans`).

These are Definition 10.5.3, Lemma 10.5.6 and Step 1 of the proof of Theorem 10.5.1 in D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry* (2001). Local compactness is not needed: lines
parallel to `γ` are found through a dense set of points first (`dense_exists_line`).
-/

@[expose] public section

open Set TauCeti Metric Filter
open scoped Topology

namespace TopComb.SplittingTheorem

variable {X : Type*} [MetricSpace X] {γ l l' : ℝ → X}

/-- The line `l` is **directed by** the line `γ`: for every `t` the point of `γ` nearest to `l t` is
`γ t`. -/
structure IsDirectedBy (l γ : ℝ → X) : Prop where
  /-- `l` is a line. -/
  isometry : Isometry l
  /-- The point of `γ` nearest to `l t` is `γ t`. -/
  footParam_apply (t : ℝ) : footParam γ (l t) = t

theorem IsDirectedBy.refl (hγ : Isometry γ) : IsDirectedBy γ γ :=
  ⟨hγ, SplittingTheorem.footParam_apply hγ⟩

section Dist

variable [IsCBBZeroSpace X]

/-- The point of `l'` nearest to the point `l s` of another line directed by `γ` is `l' s`. -/
theorem IsDirectedBy.footParam_eq (hγ : Isometry γ) (hl : IsDirectedBy l γ)
    (hl' : IsDirectedBy l' γ)
    (s : ℝ) : footParam l' (l s) = s := by
  have h : 2 * (s - footParam l' (l s)) = 0 := by
    refine eq_zero_of_forall_affine_nonneg
      (c := footParam l' (l s) ^ 2 + dist (l s) (l' (footParam l' (l s))) ^ 2 - s ^ 2) fun t => ?_
    have h1 := abs_sub_footParam_le hl'.isometry (l s) t
    have h2 := (lipschitzWith_footParam hγ).dist_le_mul (l s) (l' t)
    rw [hl.footParam_apply, hl'.footParam_apply, Real.dist_eq, NNReal.coe_one, one_mul] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, dist_line_sq hl'.isometry (l s) t] at h3
    linear_combination h3
  linarith

/-- **Two lines directed by the same line are parallel**: the distances between their points are
those of two parallel lines in the Euclidean plane, `d(l s, l' t)² = (s - t)² + d(l 0, l' 0)²`. -/
theorem IsDirectedBy.dist_sq (hγ : Isometry γ) (hl : IsDirectedBy l γ) (hl' : IsDirectedBy l' γ)
    (s t : ℝ) : dist (l s) (l' t) ^ 2 = (s - t) ^ 2 + dist (l 0) (l' 0) ^ 2 := by
  have h1 (s t : ℝ) : dist (l s) (l' t) ^ 2 = (t - s) ^ 2 + dist (l s) (l' s) ^ 2 := by
    rw [dist_line_sq hl'.isometry (l s) t, hl.footParam_eq hγ hl']
  have h2 (s t : ℝ) : dist (l s) (l' t) ^ 2 = (s - t) ^ 2 + dist (l t) (l' t) ^ 2 := by
    rw [dist_comm, dist_line_sq hl.isometry (l' t) s, hl'.footParam_eq hγ hl, dist_comm]
  have h3 := h1 s 0
  rw [h2 s 0] at h3
  linear_combination h1 s t - h3

/-- The distance of points with the same parameter is the smallest distance between the points of
the two lines. -/
theorem IsDirectedBy.dist_apply_le (hγ : Isometry γ) (hl : IsDirectedBy l γ)
    (hl' : IsDirectedBy l' γ) (r s t : ℝ) : dist (l r) (l' r) ≤ dist (l s) (l' t) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [hl.dist_sq hγ hl', hl.dist_sq hγ hl' s t]
  linarith [sq_nonneg (s - t)]

/-- Two lines directed by `γ` with a common point are equal. -/
theorem IsDirectedBy.eq_of_apply_eq (hγ : Isometry γ) (hl : IsDirectedBy l γ)
    (hl' : IsDirectedBy l' γ) {s t : ℝ} (h : l s = l' t) : l = l' := funext fun r =>
  dist_le_zero.1 ((hl.dist_apply_le hγ hl' r s t).trans_eq (by rw [h, dist_self]))

end Dist

section Exists

variable [IsCBBZeroSpace X]

/-- The function `footParam γ` has slope one. -/
theorem hasSlopeOne_footParam (hγ : Isometry γ) : HasSlopeOne (footParam γ) where
  sub_le := footParam_sub_le hγ
  exists_growth p s ε hs hε := by
    obtain ⟨T, hT⟩ := exists_dist_line_le hγ p hε
    set t := max T (footParam γ p + s)
    obtain ⟨-, h1⟩ := hT t (le_max_left _ _)
    have h2 : s ≤ dist p (γ t) := by
      refine le_trans ?_ ((le_abs_self _).trans (abs_sub_footParam_le hγ p t))
      linarith [le_max_right T (footParam γ p + s)]
    rcases hs.eq_or_lt with rfl | hs'
    · exact ⟨p, by simp, by linarith⟩
    have h0 : 0 < dist p (γ t) := hs'.trans_le h2
    obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p (γ t)
    have hu : s / dist p (γ t) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 h2⟩
    refine ⟨σ (s / dist p (γ t)), ?_, ?_⟩
    · rw [hσ.dist_source_apply hu, div_mul_cancel₀ _ h0.ne']
    · have h3 := (le_abs_self _).trans (abs_sub_footParam_le hγ (σ (s / dist p (γ t))) t)
      rw [hσ.dist_apply_target hu, sub_mul, div_mul_cancel₀ _ h0.ne'] at h3
      linarith

/-- **Through every point there is a line parallel to a given line** (Step 1 of the proof of Theorem
10.5.1 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001), in a complete
geodesic space of nonnegative curvature. -/
theorem exists_isDirectedBy [CompleteSpace X] (hγ : Isometry γ) (p : X) :
    ∃ l, IsDirectedBy l γ ∧ l (footParam γ p) = p := by
  have hdense := dense_exists_line (hasSlopeOne_footParam hγ) (by
    have := hasSlopeOne_footParam (isometry_reverse hγ)
    rwa [show footParam (fun t => γ (-t)) = fun x => -footParam γ x from
      funext (footParam_reverse hγ)] at this)
  -- Lines through points `q n` that converge to `p`, parametrized by the function `footParam γ`.
  have hex (n : ℕ) : ∃ q l, dist q p < 1 / ((n : ℝ) + 1) ∧ IsDirectedBy l γ ∧
      l (footParam γ q) = q := by
    obtain ⟨q, hq, l, hl, hl0, hlt⟩ := (Metric.dense_iff.1 hdense) p (1 / ((n : ℝ) + 1))
      (by positivity)
    refine ⟨q, fun t => l (t - footParam γ q), hq, ⟨hl.comp ?_, fun t => ?_⟩, by simp [hl0]⟩
    · exact (IsometryEquiv.subRight (footParam γ q)).isometry
    · rw [hlt]
      ring
  choose q l hq hl hlq using hex
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hqp : Tendsto q atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hq n).le) hlim)
  have hd (n m : ℕ) (t : ℝ) : dist (l n t) (l m t) ≤ dist (q n) (q m) := by
    have := (hl n).dist_apply_le hγ (hl m) t (footParam γ (q n)) (footParam γ (q m))
    rwa [hlq, hlq] at this
  have hcau (t : ℝ) : CauchySeq fun n => l n t := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hqp.cauchySeq ε hε
    exact ⟨N, fun n hn m hm => (hd n m t).trans_lt (hN n hn m hm)⟩
  choose L hL using fun t => cauchySeq_tendsto_of_complete (hcau t)
  refine ⟨L, ⟨Isometry.of_dist_eq fun s t => ?_, fun t => ?_⟩, ?_⟩
  · refine tendsto_nhds_unique ((hL s).dist (hL t)) (tendsto_const_nhds.congr fun n => ?_)
    exact ((hl n).isometry.dist_eq s t).symm
  · refine tendsto_nhds_unique (((continuous_footParam γ).tendsto _).comp (hL t))
      (tendsto_const_nhds.congr fun n => ?_)
    exact ((hl n).footParam_apply t).symm
  · refine tendsto_nhds_unique (hL _) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
      (g := fun n => dist (q n) p + dist (q n) p) (fun _ => dist_nonneg) (fun n => ?_) ?_))
    · refine (dist_triangle _ (q n) p).trans (add_le_add ?_ le_rfl)
      conv_lhs => rw [← hlq n]
      rw [(hl n).isometry.dist_eq, dist_comm]
      exact (lipschitzWith_footParam hγ).dist_le_mul (q n) p |>.trans_eq (by simp)
    · simpa using (tendsto_iff_dist_tendsto_zero.1 hqp).add (tendsto_iff_dist_tendsto_zero.1 hqp)

/-- The line through `p` directed by the line `γ`. -/
theorem existsUnique_isDirectedBy [CompleteSpace X] (hγ : Isometry γ) (p : X) :
    ∃! l, IsDirectedBy l γ ∧ p ∈ range l := by
  obtain ⟨l, hl, hlp⟩ := exists_isDirectedBy hγ p
  exact ⟨l, ⟨hl, _, hlp⟩, fun l' ⟨hl', t, ht⟩ => hl'.eq_of_apply_eq hγ hl (ht.trans hlp.symm)⟩

end Exists

/-! ### Parallel lines -/

/-- Two lines `γ` and `σ` in a metric space are **parallel** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definition 10.5.3) if the distances between their points are those
of two parallel lines in the Euclidean plane, one with unit speed and the other with speed `ε = 1`
or `ε = -1` in the same direction. -/
def ParallelLines (γ σ : ℝ → X) : Prop :=
  Isometry γ ∧ Isometry σ ∧ ∃ ε a c : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ c ∧
    ∀ s t, dist (γ s) (σ t) ^ 2 = (s - (ε * t + a)) ^ 2 + c

section Parallel

variable {σ τ : ℝ → X}

/-- An affine change of the parameter of a line. -/
theorem isometry_comp_affine {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a : ℝ) (hσ : Isometry σ) :
    Isometry fun t => σ (ε * t + a) :=
  Isometry.of_dist_eq fun s t => by
    rw [hσ.dist_eq, Real.dist_eq, Real.dist_eq, show ε * s + a - (ε * t + a) = ε * (s - t) by ring,
      abs_mul]
    rcases hε with rfl | rfl <;> simp

protected theorem ParallelLines.refl (hγ : Isometry γ) : ParallelLines γ γ :=
  ⟨hγ, hγ, 1, 0, 0, .inl rfl, le_rfl, fun s t => by
    rw [hγ.dist_eq, Real.dist_eq, sq_abs]
    ring⟩

protected theorem ParallelLines.symm (h : ParallelLines γ σ) : ParallelLines σ γ := by
  obtain ⟨hγ, hσ, ε, a, c, hε, hc, h⟩ := h
  have h1 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨hσ, hγ, ε, -(ε * a), c, hε, hc, fun s t => ?_⟩
  rw [dist_comm, h]
  linear_combination (-t ^ 2 - a ^ 2 + 2 * t * a) * h1 + s ^ 2 * h1

theorem parallelLines_comm : ParallelLines γ σ ↔ ParallelLines σ γ := ⟨.symm, .symm⟩

/-- Being parallel does not depend on the parametrizations. -/
theorem ParallelLines.comp_affine (h : ParallelLines γ σ) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) (b : ℝ) :
    ParallelLines γ fun t => σ (δ * t + b) := by
  obtain ⟨hγ, hσ, ε, a, c, hε, hc, h⟩ := h
  refine ⟨hγ, isometry_comp_affine hδ b hσ, ε * δ, ε * b + a, c, ?_, hc, fun s t => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
  · rw [h]
    ring

/-- Being parallel does not depend on the parametrizations. -/
theorem ParallelLines.of_comp_affine {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {b : ℝ}
    (h : ParallelLines γ fun t => σ (δ * t + b)) : ParallelLines γ σ := by
  have h1 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have h2 : (fun t => σ (δ * (δ * t + -(δ * b)) + b)) = σ := funext fun t => congrArg σ (by
    linear_combination (t - b) * h1)
  exact h2 ▸ h.comp_affine hδ (-(δ * b))

/-- A line parallel to `γ` is directed by `γ` after an affine change of the parameter. -/
theorem ParallelLines.exists_isDirectedBy (h : ParallelLines γ σ) :
    ∃ ε a : ℝ, (ε = 1 ∨ ε = -1) ∧ IsDirectedBy (fun t => σ (ε * t + a)) γ := by
  obtain ⟨hγ, hσ, ε, a, c, hε, hc, h⟩ := h
  have h1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, -(ε * a), hε, isometry_comp_affine hε _ hσ, fun t =>
    footParam_eq (c := c) fun s => ?_⟩
  rw [dist_comm, h]
  linear_combination (-2 * (s - t) * (t - a) + (t - a) ^ 2 * (ε * ε - 1)) * h1

variable [IsCBBZeroSpace X]

theorem IsDirectedBy.parallelLines (hγ : Isometry γ) (hl : IsDirectedBy l γ) : ParallelLines γ l :=
  ⟨hγ, hl.isometry, 1, 0, dist (γ 0) (l 0) ^ 2, .inl rfl, sq_nonneg _, fun s t => by
    rw [(IsDirectedBy.refl hγ).dist_sq hγ hl]
    ring⟩

/-- **Uniqueness of parallels** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Lemma 10.5.6): two lines that are parallel to `γ` and have a common point have the same
points. -/
theorem ParallelLines.range_eq (h : ParallelLines γ σ) (h' : ParallelLines γ τ) {s t : ℝ}
    (hst : σ s = τ t) : range σ = range τ := by
  obtain ⟨ε, a, hε, hl⟩ := h.exists_isDirectedBy
  obtain ⟨ε', a', hε', hl'⟩ := h'.exists_isDirectedBy
  have hsurj {ε a : ℝ} (hε : ε = 1 ∨ ε = -1) : Function.Surjective fun t => ε * t + a := fun x => by
    rcases hε with rfl | rfl
    · exact ⟨x - a, by ring⟩
    · exact ⟨a - x, by ring⟩
  obtain ⟨u, rfl⟩ := hsurj (a := a) hε s
  obtain ⟨u', rfl⟩ := hsurj (a := a') hε' t
  have := hl.eq_of_apply_eq h.1 hl' hst
  rw [← (hsurj (a := a) hε).range_comp σ, ← (hsurj (a := a') hε').range_comp τ]
  exact congrArg range this

/-- **Being parallel is transitive** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 10.5.6). -/
protected theorem ParallelLines.trans (h : ParallelLines γ σ) (h' : ParallelLines σ τ) :
    ParallelLines γ τ := by
  obtain ⟨ε, a, hε, hl⟩ := h.exists_isDirectedBy
  -- The lines `γ` and `τ` are directed by the same parametrization of `σ`.
  obtain ⟨ε', a', hε', hl'⟩ := (h'.symm.comp_affine hε a).symm.exists_isDirectedBy
  have hγ' : IsDirectedBy γ fun t => σ (ε * t + a) :=
    ⟨h.1, (IsDirectedBy.refl h.1).footParam_eq h.1 hl⟩
  refine .of_comp_affine hε' (b := a') ⟨h.1, hl'.isometry, 1, 0,
    dist (γ 0) (τ (ε' * 0 + a')) ^ 2, .inl rfl, sq_nonneg _, fun s t => ?_⟩
  rw [hγ'.dist_sq hl.isometry hl']
  ring

/-- Through every point there is a line parallel to `γ`. -/
theorem exists_parallelLines [CompleteSpace X] (hγ : Isometry γ) (p : X) :
    ∃ σ, ParallelLines γ σ ∧ p ∈ range σ := by
  obtain ⟨l, hl, hlp⟩ := exists_isDirectedBy hγ p
  exact ⟨l, hl.parallelLines hγ, _, hlp⟩

end Parallel

end TopComb.SplittingTheorem
