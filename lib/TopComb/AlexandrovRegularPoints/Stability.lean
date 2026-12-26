module

public import TopComb.AlexandrovRegularPoints.StrainedPoints
public import TopComb.AlexandrovLimits.Overview

/-!
# Stability of the sphere and of suspensions

Alexandrov spaces of curvature at least `1` and of dimension at most `n` form a compact set for the
Gromov-Hausdorff distance. Hence statements on equality have versions for almost equality:

* if `Y` has a dimension smaller than `n` and `n` pairs of almost orthogonal points, then `Y` is
  near the unit sphere of `ℝⁿ` (`exists_forall_correspondenceEGHDist_angSphere_lt`);
* if `Y` has a dimension at most `n` and a diameter near `π`, then `Y` is near a suspension
  (`exists_forall_correspondenceEGHDist_kCone_lt`).

The common step is `exists_subseq_isApproxIsometry`: a sequence of these spaces has a subsequence
with approximate isometries to a limit.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Lemma 10.9.14 and
Exercise 10.9.15.
-/

@[expose] public section

open Real Set Metric Filter TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.AlexandrovDirections TopComb.MetricConvergence
open TopComb.MetricCones TopComb.AlexandrovLimits
open scoped ENNReal Topology

namespace TopComb.AlexandrovRegularPoints

universe u

/-- **Compactness for curvature at least one**: a sequence of Alexandrov spaces of curvature at
least `1` and dimension at most `n` has a subsequence with approximate isometries to a compact space
of the same kind, with errors that tend to zero. -/
theorem exists_subseq_isApproxIsometry {n : ℕ} {X : ℕ → Type u} [∀ k, MetricSpace (X k)]
    [hX : ∀ k, IsAlexandrov 1 (X k)] (hn : ∀ k, dimH (univ : Set (X k)) ≤ n) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y), StrictMono φ ∧ CompactSpace Y ∧
      IsAlexandrov 1 Y ∧ dimH (univ : Set Y) ≤ n ∧ ∃ (ε : ℕ → ℝ) (f : ∀ k, X (φ k) → Y),
        Tendsto ε atTop (𝓝 0) ∧ ∀ k, IsApproxIsometry (ε k) (f k) := by
  obtain ⟨φ, Y, _, hφ, h1, h2, h3, -, h4⟩ := exists_subseq_tendsto_isAlexandrov (κ := 1) (D := π)
    hn fun k x y => dist_le_pi_of_isAlexandrov_or (.inl (hX k)) x y
  obtain ⟨ε, hε, h5⟩ := tendsto_correspondenceEGHDist_atTop_iff.1 h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 h5
  choose f hf using fun k => hN (N + k) (Nat.le_add_right _ _)
  exact ⟨fun k => φ (N + k), Y, _, fun a b h => hφ (Nat.add_lt_add_left h N), h1, h2, h3,
    fun k => ε (N + k), f, hε.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k N) tendsto_id),
    hf⟩

/-- An Alexandrov space of dimension smaller than `n` has a dimension at most `n - 1`. -/
theorem dimH_le_pred {κ : ℝ} {Y : Type*} [MetricSpace Y] [H : IsAlexandrov κ Y] {n : ℕ}
    (h : dimH (univ : Set Y) < n) : dimH (univ : Set Y) ≤ (n - 1 : ℕ) := by
  rcases H.exists_dimH_eq Y κ with h1 | ⟨m, h1⟩
  · exact absurd (h1 ▸ h) (by simp)
  · rw [h1] at h ⊢
    have h2 : m < n := by exact_mod_cast h
    exact_mod_cast Nat.le_sub_one_of_lt h2

/-- **Stability of the sphere** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Lemma 10.9.14): for `n` and `ε > 0` there is `δ > 0` such that every Alexandrov space of
curvature at least `1`, or pair of points at distance `π`, of dimension smaller than `n`, with `n`
pairs of points at distances greater than `π - δ` such that the distances of points of different
pairs are greater than `π / 2 - δ`, has a Gromov-Hausdorff distance smaller than `ε` from the unit
sphere of `ℝⁿ` with the angular metric. -/
theorem exists_forall_correspondenceEGHDist_angSphere_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Y : Type u) [MetricSpace Y], IsAlexandrov 1 Y ∨ IsAntipodalPair Y →
      dimH (univ : Set Y) < n → ∀ x y : Fin n → Y, IsAlmostOrthogonal δ δ x y →
        correspondenceEGHDist Y (AngSphere (EuclideanSpace ℝ (Fin n))) < ENNReal.ofReal ε := by
  have h1 : ∃ δ > 0, ∀ (Y : Type u) [MetricSpace Y], IsAlexandrov 1 Y →
      dimH (univ : Set Y) < n → ∀ x y : Fin n → Y, IsAlmostOrthogonal δ δ x y →
        correspondenceEGHDist Y (AngSphere (EuclideanSpace ℝ (Fin n))) < ENNReal.ofReal ε := by
    by_contra! h
    choose! X mX hX hdim x y hxy hfar using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
    have hn : n ≠ 0 := by
      rintro rfl
      exact absurd (hdim 0) (by simp)
    obtain ⟨φ, Y, _, hφ, hYc, hY, hYn, e, f, he, hf⟩ :=
      exists_subseq_isApproxIsometry (X := X) fun k => dimH_le_pred (κ := 1) (hdim k)
    have h2 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h3 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1) + e k) atTop (𝓝 0) := by simpa using h2.add he
    have h4 := fun k => (hxy (φ k)).map (f := f k) (hf k).abs_dist_sub_le
    obtain ⟨⟨a, b⟩, ψ, hψ, hab⟩ := CompactSpace.tendsto_subseq fun k =>
      (f k ∘ x (φ k), f k ∘ y (φ k))
    obtain ⟨h5, h6⟩ := dist_eq_of_tendsto (.inl hY) (fun k => h4 (ψ k))
      (h3.comp hψ.tendsto_atTop) (h3.comp hψ.tendsto_atTop) ((continuous_fst.tendsto _).comp hab)
      ((continuous_snd.tendsto _).comp hab)
    obtain ⟨g⟩ := nonempty_isometryEquiv_of_orthogonal (.inl hY)
      (hYn.trans_lt (by exact_mod_cast Nat.sub_one_lt hn)) h5 fun i j hij => (h6 i j hij).1
    have h7 : Tendsto (fun k => correspondenceEGHDist (X (φ k))
        (AngSphere (EuclideanSpace ℝ (Fin n)))) atTop (𝓝 0) :=
      tendsto_correspondenceEGHDist_atTop_iff.2 ⟨e, he, .of_forall fun k =>
        ⟨g ∘ f k, by simpa using g.isApproxIsometry.comp (hf k)⟩⟩
    obtain ⟨k, hk⟩ := (h7.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    exact absurd hk (hfar (φ k)).not_gt
  obtain ⟨δ, hδ, h⟩ := h1
  refine ⟨min δ 1, by positivity, fun Y _ hY hdim x y hxy => ?_⟩
  rcases hY with hY | hY
  · exact h Y hY hdim x y (hxy.mono (min_le_left _ _) (min_le_left _ _))
  · have h3 := pi_gt_three
    have h2 := min_le_right δ 1
    obtain rfl | rfl | ⟨m, rfl⟩ : n = 0 ∨ n = 1 ∨ ∃ m, n = m + 2 := by
      rcases n with - | - | m
      · simp
      · simp
      · exact .inr (.inr ⟨m, rfl⟩)
    · exact absurd hdim (by simp)
    · obtain ⟨g⟩ := hY.nonempty_equiv isAntipodalPair_angSphere_one
      have h4 := g.isApproxIsometry.correspondenceEGHDist_le
      rw [mul_zero, ENNReal.ofReal_zero] at h4
      exact h4.trans_lt (ENNReal.ofReal_pos.2 hε)
    · exfalso
      have h4 := hxy.pair 1
      obtain ⟨h5, h6, -⟩ := hxy.cross 0 1 (by simp)
      have hne : ∀ {a b : Y}, 0 < dist a b → a ≠ b := fun h => dist_pos.1 h
      obtain ⟨a, b, -, hab⟩ := hY
      have h7 := hne (by linarith : 0 < dist (x 1) (y 1))
      have h8 := hne (by linarith : 0 < dist (x 0) (x 1))
      have h9 := hne (by linarith : 0 < dist (x 0) (y 1))
      rcases hab (x 0) with h | h <;> rcases hab (x 1) with h' | h' <;>
        rcases hab (y 1) with h'' | h'' <;> simp_all

/-- **Stability of suspensions** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 10.9.15 (1)): for `n` and `ε > 0` there is `δ > 0` such that every Alexandrov space
of curvature at least `1` and dimension at most `n` with two points at a distance greater than
`π - δ` has a Gromov-Hausdorff distance smaller than `ε` from the suspension of a space `A` of
dimension smaller than `n`, where `A` is a nonempty compact Alexandrov space of curvature at least
`1` or a pair of points at distance `π`. -/
theorem exists_forall_correspondenceEGHDist_kCone_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X], IsAlexandrov 1 X → dimH (univ : Set X) ≤ n →
      (∃ x y : X, π - δ < dist x y) → ∃ (A : Type) (_ : MetricSpace A), Nonempty A ∧
        CompactSpace A ∧ (IsAlexandrov 1 A ∨ IsAntipodalPair A) ∧ dimH (univ : Set A) < n ∧
          correspondenceEGHDist X (KCone 1 A) < ENNReal.ofReal ε := by
  by_contra! h
  choose! X mX hX hdim hx hfar using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  choose x y hxy using hx
  obtain ⟨φ, Y, _, hφ, hYc, hY, hYn, e, f, he, hf⟩ := exists_subseq_isApproxIsometry (X := X) hdim
  have h2 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h3 : Tendsto (fun k => π - (1 / ((φ k : ℝ) + 1) + e k)) atTop (𝓝 π) := by
    simpa using tendsto_const_nhds.sub (h2.add he)
  obtain ⟨⟨a, b⟩, ψ, hψ, hab⟩ := CompactSpace.tendsto_subseq fun k => (f k (x (φ k)), f k (y (φ k)))
  have h4 : dist a b = π := by
    refine (dist_le_pi_of_isAlexandrov_or (.inl hY) _ _).antisymm (le_of_tendsto_of_tendsto'
      (h3.comp hψ.tendsto_atTop) (((continuous_fst.tendsto _).comp hab).dist
        ((continuous_snd.tendsto _).comp hab)) fun k => ?_)
    have h5 := (abs_le.1 ((hf (ψ k)).abs_dist_sub_le (x (φ (ψ k))) (y (φ (ψ k))))).1
    have h6 := hxy (φ (ψ k))
    simp only [Function.comp_apply]
    linarith
  obtain ⟨g, -⟩ := exists_kCone_equator_equiv h4
  have hE := isAlexandrov_or_isAntipodalPair_equator h4
  have hne : Nonempty (equator a b) := (nonempty_equator h4).to_subtype
  have hdE : dimH (univ : Set (equator a b)) < n := by
    have h5 := g.isometry.dimH_image univ
    rw [image_univ, g.surjective.range_eq] at h5
    have h6 : dimH (univ : Set (KCone 1 (equator a b))) = dimH (univ : Set (equator a b)) + 1 := by
      rcases hE with hE | hE
      · exact dimH_kCone _ _
      · rw [hE.dimH_kCone, hE.dimH_eq_zero, zero_add]
    rw [h5, h6] at hYn
    refine lt_of_lt_of_le (ENNReal.lt_add_right (fun h => ?_) one_ne_zero) hYn
    rw [h, top_add] at hYn
    exact absurd hYn (by simp)
  have h7 : Tendsto (fun k => correspondenceEGHDist (X (φ k)) (KCone 1 (equator a b))) atTop
      (𝓝 0) := tendsto_correspondenceEGHDist_atTop_iff.2 ⟨e, he, .of_forall fun k =>
        ⟨g.symm ∘ f k, by simpa using g.symm.isApproxIsometry.comp (hf k)⟩⟩
  obtain ⟨k, hk⟩ := (h7.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact absurd hk (hfar (φ k) (equator a b) inferInstance hne
    (isCompact_iff_compactSpace.1 (isClosed_equator a b).isCompact) hE hdE).not_gt

end TopComb.AlexandrovRegularPoints
