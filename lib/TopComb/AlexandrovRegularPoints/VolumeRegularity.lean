module

public import TopComb.AlexandrovRegularPoints.LipschitzCharts
public import TopComb.AlexandrovRegularPoints.MaximalRadius
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Balls of almost maximal volume and Euclidean neighbourhoods

Let `X` be an Alexandrov space of curvature at least `κ` and dimension `n ≠ 0`. If the volume of a
ball of radius `r` about `p` is near the volume of a ball of radius `r` in the `n`-dimensional space
of constant curvature `κ`, then the space of directions at `p` is near the unit sphere of `ℝⁿ`
(`exists_forall_correspondenceEGHDist_lt_of_measure_ball`), and `p` has a neighbourhood homeomorphic
to `ℝⁿ` (`exists_forall_euclidean_neighbourhood_of_measure_ball`). If this holds for all points,
then `X` is a topological manifold. The bounds depend only on `n`, `κ` and `r`.

The volume of the ball is at most that of the ball of radius `r` about the apex of the cone of
curvature `κ` over the space of directions `Σ`. Hence the suspension of `Σ` has almost the volume of
the sphere, every point of it has a point at a distance near `π`, and the same holds for `Σ`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 10.9.20.
-/

@[expose] public section

open Real Set Metric Filter TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.AlexandrovDirections TopComb.MetricConvergence
open TopComb.MetricCones TopComb.MetricCones.KCone TopComb.MetricAngles TopComb.Strainers
open TopComb.AlexandrovVolume MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace TopComb.AlexandrovRegularPoints

universe u

/-! ### Neighbourhoods homeomorphic to Euclidean space -/

/-- An `(n, ε)`-strained point of an Alexandrov space of dimension `n` has a neighbourhood
homeomorphic to `ℝⁿ`, if `ε ≤ 1 / (24 (n + 1))`: there is an open embedding of `ℝⁿ` whose image
contains `p`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_openPartialHomeomorph_source_eq_univ
    {X : Type*} [MetricSpace X] {κ : ℝ} [H : IsAlexandrov κ X] {n : ℕ}
    (hn : dimH (univ : Set X) = n) {ε : ℝ} (hε : 0 < ε) (hε1 : 24 * (n + 1) * ε ≤ 1) {p : X}
    (hp : IsStrained κ n ε p) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X, φ.source = univ ∧ p ∈ φ.target := by
  obtain ⟨φ, h1, -, -⟩ := H.exists_chart_near_one hn hε hε1 hp univ_mem
  have h2 := φ.map_source h1
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds h2)
  let ψ := OpenPartialHomeomorph.univBall (φ p) ρ
  have hψ : ψ.target = ball (φ p) ρ := OpenPartialHomeomorph.univBall_target _ hρ
  have hψs : ψ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨ψ.trans φ.symm, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hψs, univ_inter, eq_univ_iff_forall]
    exact fun v => h3 (hψ ▸ ψ.map_source (hψs ▸ mem_univ v))
  · rw [OpenPartialHomeomorph.trans_target]
    refine ⟨by simpa using h1, ?_⟩
    rw [mem_preimage, hψ, φ.symm_symm]
    exact mem_ball_self hρ

/-! ### Balls of almost maximal volume -/

/-- If every point of the suspension of `A` has a point at a distance greater than `π - δ`, then the
same holds for `A`. -/
private theorem exists_dist_of_kCone {A : Type*} [MetricSpace A] [Nonempty A]
    (hA : ∀ x y : A, dist x y ≤ π) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    (h : ∀ x : KCone 1 A, ∃ y, π - δ < dist x y) (a : A) : ∃ b, π - δ < dist a b := by
  have h3 := pi_gt_three
  obtain ⟨y, hy⟩ := h (KCone.mk 1 (π / 2) a)
  obtain ⟨b, hb⟩ := y.exists_eq_mk
  have hr : radius y ∈ Icc 0 π := ⟨y.radius_nonneg, by simpa using y.sqrt_mul_radius_le⟩
  have h1 : dist (KCone.mk 1 (π / 2) a) y ≤ π := by
    simpa using KCone.sqrt_mul_dist_le (KCone.mk 1 (π / 2) a) y
  refine ⟨b, ?_⟩
  by_contra! h2
  have h4 : cos (dist (KCone.mk 1 (π / 2) a) y) < cos (π - δ) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [hδ.2]) h1 hy
  rw [hb, cos_dist_mk_mk ⟨by positivity, by linarith⟩ hr, angDist_eq_dist (hA a b), cos_pi_div_two,
    sin_pi_div_two, zero_mul, zero_add, one_mul] at h4
  have h5 : cos (π - δ) ≤ cos (dist a b) :=
    cos_le_cos_of_nonneg_of_le_pi dist_nonneg (by linarith [hδ.1]) h2
  have h6 : cos (π - δ) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [hδ.2])
    (by linarith [hδ.1])
  have h7 := sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
  have h8 := sin_le_one (radius y)
  nlinarith

variable {κ : ℝ}

variable (κ) in
/-- The volume of a ball about `p` is at most the volume of a ball of the same radius about the apex
of the cone over the space of directions at `p`. Finite dimension is not needed. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ball_le_measure_ball_apex
    {X : Type*} [MetricSpace X] [H : IsAlexandrov κ X] [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (p : X) (r : ℝ) : μHE[n] (ball p r) ≤
      μHE[n] (ball (apex : KCone κ (SpaceOfDirections p)) r) := by
  obtain ⟨f, h0, h1, h2⟩ := exists_dist_le_kCone (κ := κ) p dist_spaceOfDirections_le
    (g := id) fun _ _ => le_rfl
  have h := euclideanHausdorffMeasure_le_of_locally_dist_le (f := f) (s := ball p r)
    (t := ball (apex : KCone κ (SpaceOfDirections p)) r) (K := 1) n one_pos
    one_pos (fun x hx => by rwa [mem_ball', ← h0, h1, ← mem_ball'])
    fun x _ y _ _ => by simpa using h2 x y
  rwa [one_pow, ENNReal.ofReal_one, one_mul] at h

/-- **Balls of almost maximal volume** (compare D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 10.9.20): for `n ≠ 0`, `κ`, `r > 0` and `ε > 0` there is `δ > 0` such that
in every Alexandrov space of curvature at least `κ` and dimension `n` the space of directions at `p`
has a Gromov-Hausdorff distance smaller than `ε` from the unit sphere of `ℝⁿ`, if the volume of the
ball of radius `r` about `p` is at least that of a ball of radius `r` in the `n`-dimensional space
of constant curvature `κ` minus `δ`. -/
theorem exists_forall_correspondenceEGHDist_lt_of_measure_ball {n : ℕ} (hn : n ≠ 0) (κ : ℝ) {r : ℝ}
    (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] [IsAlexandrov κ X], dimH (univ : Set X) = n → ∀ p : X,
        modelVolume κ n r ≤ μHE[n] (ball p r) + ENNReal.ofReal δ →
          correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
            ENNReal.ofReal ε := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_lt_of_exists_dist.{u} m hε
  set δ' := min δ (1 / 2)
  have hδ' : δ' ∈ Ioo 0 1 := ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨η, hη, h'⟩ := exists_forall_exists_dist_of_measure.{u} hn hδ'.1
  have hn0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  set A : ℝ := (m + 1 : ℕ) * radialVolume κ (m + 1) r with hA
  set B : ℝ := (m + 1 : ℕ) * radialVolume 1 (m + 1) π with hB
  have hA0 : 0 < A := mul_pos hn0 (radialVolume_pos hr)
  have hB0 : 0 < B := mul_pos hn0 (radialVolume_pos pi_pos)
  refine ⟨η / 2 * A / B, by positivity, fun X _ _ _ H hdim p hp => ?_⟩
  have hX : dimH (univ : Set X) ≠ ⊤ := hdim ▸ ENNReal.natCast_ne_top (m + 1)
  have hX' : Nontrivial X := by
    by_contra h1
    rw [not_nontrivial_iff_subsingleton] at h1
    rw [subsingleton_univ.dimH_zero] at hdim
    exact hn (by exact_mod_cast hdim.symm)
  have hne : Nonempty (SpaceOfDirections p) := (H.nonempty_spaceOfDirections_iff κ p).2 hX'
  have hY := H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ hX p
  have hK : IsAlexandrov 1 (KCone 1 (SpaceOfDirections p)) :=
    (isAlexandrov_kCone_iff 1 dist_spaceOfDirections_le).2 hY
  have hKdim : dimH (univ : Set (KCone 1 (SpaceOfDirections p))) = (m + 1 : ℕ) := by
    rw [← hdim, ← H.dimH_spaceOfDirections_add_one κ hX p]
    rcases hY with hY | hY
    · exact dimH_kCone _ _
    · rw [hY.dimH_kCone, hY.dimH_eq_zero, zero_add]
  suffices hvol : μHE[m + 1] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (m + 1 + 1))))) <
      μHE[m + 1] (univ : Set (KCone 1 (SpaceOfDirections p))) + ENNReal.ofReal η by
    refine h _ hY (H.dimH_spaceOfDirections hdim p) fun ξ => ?_
    obtain ⟨ζ, hζ⟩ := exists_dist_of_kCone dist_spaceOfDirections_le hδ'
      (h' (KCone 1 (SpaceOfDirections p)) hK hKdim.le hvol) ξ
    exact ⟨ζ, by linarith [min_le_left δ (1 / 2)]⟩
  -- the volume of the suspension
  set V := μHE[m + 1] (ball (apex : KCone 0 (SpaceOfDirections p)) 1)
  have h1 : μHE[m + 1] (univ : Set (KCone 1 (SpaceOfDirections p))) = ENNReal.ofReal B * V := by
    have h2 : (univ : Set (KCone 1 (SpaceOfDirections p))) = ball apex (π + 1) :=
      (eq_univ_of_forall fun y => mem_ball'.2 (by
        have : dist apex y ≤ π := by simpa using KCone.sqrt_mul_dist_le apex y
        linarith)).symm
    rw [h2, KCone.measure_ball_apex 1 hn (by positivity),
      radialVolume_of_pi_le (r := π + 1) one_pos (by simp), sqrt_one, div_one]
  have h2 : ENNReal.ofReal A * volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≤
      ENNReal.ofReal A * V + ENNReal.ofReal (η / 2 * A / B) := by
    rw [← modelVolume_eq κ hn hr.le, ← KCone.measure_ball_apex κ hn hr.le]
    exact hp.trans (add_le_add_left (H.measure_ball_le_measure_ball_apex κ _ p r) _)
  have h3 : μHE[m + 1] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (m + 1 + 1))))) =
      ENNReal.ofReal B * volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    rw [← modelVolume_eq 1 hn pi_pos.le, modelVolume_eq_sphere one_pos hn (by simp)]
    simp
  have h4 : ENNReal.ofReal B = ENNReal.ofReal (B / A) * ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hA0.ne']
  have h5 : ENNReal.ofReal B * V ≠ ∞ := by
    rw [← h1]
    exact (hK.measure_lt_top_of_isBounded 1 hKdim (isBounded_iff.2 ⟨π, fun x _ y _ =>
      dist_le_pi_of_isAlexandrov_or (.inl hK) x y⟩)).ne
  rw [h1, h3]
  calc _ = ENNReal.ofReal (B / A) * (ENNReal.ofReal A *
        volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by rw [h4, mul_assoc]
    _ ≤ ENNReal.ofReal (B / A) * (ENNReal.ofReal A * V + ENNReal.ofReal (η / 2 * A / B)) := by
      gcongr
    _ = ENNReal.ofReal B * V + ENNReal.ofReal (η / 2) := by
      rw [mul_add, ← mul_assoc, ← h4, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    _ < _ := ENNReal.add_lt_add_left h5
      ((ENNReal.ofReal_lt_ofReal_iff hη).2 (half_lt_self hη))

/-- **Balls of almost maximal volume and manifold points** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 10.9.20): for `n ≠ 0`, `κ` and `r > 0` there is `δ > 0`
such that in every Alexandrov space of curvature at least `κ` and dimension `n` a point `p` has a
neighbourhood homeomorphic to `ℝⁿ`, if the volume of the ball of radius `r` about `p` is at least
that of a ball of radius `r` in the `n`-dimensional space of constant curvature `κ` minus `δ`. -/
theorem exists_forall_euclidean_neighbourhood_of_measure_ball {n : ℕ} (hn : n ≠ 0) (κ : ℝ) {r : ℝ}
    (hr : 0 < r) : ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [IsAlexandrov κ X], dimH (univ : Set X) = n → ∀ p : X,
        modelVolume κ n r ≤ μHE[n] (ball p r) + ENNReal.ofReal δ →
          ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X,
            φ.source = univ ∧ p ∈ φ.target := by
  have hε : (0 : ℝ) < 1 / (48 * (n + 1)) := by positivity
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_lt_of_measure_ball.{u} hn κ hr hε
  refine ⟨δ, hδ, fun X _ _ _ H hdim p hp => ?_⟩
  refine H.exists_openPartialHomeomorph_source_eq_univ hdim (by positivity) (le_of_eq ?_)
    (H.isStrained_of_correspondenceEGHDist_lt κ hε (h X hdim p hp))
  field_simp
  norm_num

end TopComb.AlexandrovRegularPoints
