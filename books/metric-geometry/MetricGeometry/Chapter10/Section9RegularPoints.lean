module

public import TopComb.AlexandrovRegularPoints.Overview

/-!
# Chapter 10, Section 9: regular points

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 393–398: 10.9.10–10.9.17,
10.9.19, 10.9.20 and the first part of 10.9.18.

Alexandrov spaces are the spaces with `IsAlexandrov k X`, and the dimension is the Hausdorff
dimension. `IsAntipodalPair Y` means that `Y` consists of two points at distance `π`: this is `S^0`,
the space of directions at an interior point of a one-dimensional space. The sphere `S^{n-1}` is the
unit sphere of `ℝⁿ` with the angular metric, `AngSphere (EuclideanSpace ℝ (Fin n))`.
`IsStrained k n ε p` means that `p` is an `(n, ε)`-strained point (Definition 10.8.9),
`lipschitzEDist` is the Lipschitz distance, and `correspondenceEGHDist` the Gromov-Hausdorff
distance. The `n`-dimensional volume is the Hausdorff measure `μHE[n]`, and `modelVolume k n r` is
the volume of a ball of radius `r` in the `n`-dimensional space of constant curvature `k`.
-/

@[expose] public section

open Real Set Metric Filter TopComb.AlexandrovSpaces TopComb.AlexandrovCones TopComb.MetricCones
open TopComb.AlexandrovDirections TopComb.AlexandrovRegularPoints TopComb.Strainers
open TopComb.Discontinuity TopComb.MetricAngles TopComb.MetricConvergence TopComb.AlexandrovVolume
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology

namespace MetricGeometry

universe u

/-! ### Orthogonal collections -/

section Rigidity

variable {Y : Type*} [MetricSpace Y] {n : ℕ}

/-- **Lemma 10.9.10** (p. 393): let `Y` be an Alexandrov space of curvature at least `1` and of
dimension at most `n - 1`, `n ≥ 2`, with `n` pairs of points `(x i, y i)` such that `|x i y i| = π`
for all `i` and `|x i x j| = |x i y j| = |y i y j| = π / 2` for `i ≠ j`. Then `Y` is isometric to
`S^{n-1}`. -/
theorem lemma_10_9_10 [IsAlexandrov 1 Y] (hn : 2 ≤ n) (hdim : dimH (univ : Set Y) ≤ (n - 1 : ℕ))
    (x y : Fin n → Y) (hxy : ∀ i, dist (x i) (y i) = π)
    (h : ∀ i j, i ≠ j → dist (x i) (x j) = π / 2 ∧ dist (x i) (y j) = π / 2 ∧
      dist (y i) (y j) = π / 2) : Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n))) :=
  nonempty_isometryEquiv_of_orthogonal (.inl ‹_›)
    (hdim.trans_lt (by exact_mod_cast (by omega : n - 1 < n))) hxy fun i j hij => (h i j hij).1

/-- **Lemma 10.9.10** (p. 393) for all `n`, where `Y` may also be a pair of points at distance `π`.
This form is used for spaces of directions and for the induction in the proof. The conditions on
the points `y i` for `i ≠ j` are not needed. -/
theorem lemma_10_9_10_pair (hY : IsAlexandrov 1 Y ∨ IsAntipodalPair Y)
    (hdim : dimH (univ : Set Y) < n) (x y : Fin n → Y) (hxy : ∀ i, dist (x i) (y i) = π)
    (h : ∀ i j, i ≠ j → dist (x i) (x j) = π / 2) :
    Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n))) :=
  nonempty_isometryEquiv_of_orthogonal hY hdim hxy h

/-- **Exercise 10.9.11** (p. 394): let `Y` be an Alexandrov space of curvature at least `1` with `n`
pairs of points `(x i, y i)` such that `|x i y i| = π` for all `i` and the determinant of the matrix
`cos |x i x j|` is not zero. Then `Y` contains a subset isometric to `S^{n-1}`, and `Y` is isometric
to `S^{n-1}` if `dim Y = n - 1`. -/
theorem exercise_10_9_11 [IsAlexandrov 1 Y] (x y : Fin n → Y) (hxy : ∀ i, dist (x i) (y i) = π)
    (hdet : (Matrix.of fun i j => cos (dist (x i) (x j))).det ≠ 0) :
    (∃ S : Set Y, Nonempty (AngSphere (EuclideanSpace ℝ (Fin n)) ≃ᵢ S)) ∧
      (dimH (univ : Set Y) + 1 = n → Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨f, hf⟩ := exists_isometry_angSphere (.inl ‹_›) hxy hdet
  refine ⟨⟨range f, ⟨hf.isometryEquivOnRange⟩⟩, fun h => ?_⟩
  refine nonempty_isometryEquiv_angSphere (.inl ‹_›) ?_ hxy hdet
  rw [← h]
  refine ENNReal.lt_add_right (fun h' => ?_) one_ne_zero
  exact ENNReal.natCast_ne_top n (by rw [← h, h']; rfl)

end Rigidity

/-! ### Regular points and strainers -/

section Regular

variable {X : Type*} [MetricSpace X] {k : ℝ} {n : ℕ}

variable (k) in
/-- The remark after **Lemma 10.9.10** (p. 394): a point `p` of an `n`-dimensional Alexandrov space
is regular if and only if there is an orthogonal collection of `n` pairs of directions at `p`. -/
theorem regular_iff_orthogonal_collection [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n)
    (p : X) : IsRegularPoint n p ↔ ∃ ξ ζ : Fin n → SpaceOfDirections p,
      (∀ i, dist (ξ i) (ζ i) = π) ∧ ∀ i j, i ≠ j →
        dist (ξ i) (ξ j) = π / 2 ∧ dist (ξ i) (ζ j) = π / 2 ∧ dist (ζ i) (ζ j) = π / 2 :=
  H.isRegularPoint_iff_exists_orthogonal k hn p

variable (k) in
/-- **Corollary 10.9.12** (p. 394): a point `p` of an `n`-dimensional Alexandrov space is regular if
and only if it is `(n, ε)`-strained for every `ε > 0`. -/
theorem corollary_10_9_12 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) (p : X) :
    IsRegularPoint n p ↔ ∀ ε > 0, IsStrained k n ε p :=
  H.isRegularPoint_iff_forall_isStrained k hn p

variable (k) in
/-- **Corollary 10.9.13** (p. 394): the set of regular points of an `n`-dimensional Alexandrov space
is dense and is the intersection of a countable collection of open dense sets, namely of the sets
of `(n, 1 / (i + 1))`-strained points. -/
theorem corollary_10_9_13 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) :
    Dense {p : X | IsRegularPoint n p} ∧
      {p : X | IsRegularPoint n p} = ⋂ i : ℕ, {p | IsStrained k n (1 / ((i : ℝ) + 1)) p} ∧
        ∀ i : ℕ, IsOpen {p : X | IsStrained k n (1 / ((i : ℝ) + 1)) p} ∧
          Dense {p : X | IsStrained k n (1 / ((i : ℝ) + 1)) p} :=
  ⟨H.dense_isRegularPoint k hn, H.setOf_isRegularPoint_eq_iInter k hn⟩

end Regular

/-! ### Stability -/

/-- **Lemma 10.9.14** (p. 395): for `n ≥ 2` and `ε > 0` there is `δ > 0` such that the following
holds. If an Alexandrov space `Y` of curvature at least `1` and of dimension at most `n - 1`
contains `n` pairs of points `(x i, y i)` such that `|x i y i| > π - δ` for all `i` and the
distances `|x i x j|`, `|x i y j|`, `|y i y j|`, `i ≠ j`, differ by less than `δ` from `π / 2`,
then the Gromov-Hausdorff distance of `Y` and `S^{n-1}` is less than `ε`. -/
theorem lemma_10_9_14 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Y : Type u) [MetricSpace Y] [IsAlexandrov 1 Y],
      dimH (univ : Set Y) ≤ (n - 1 : ℕ) → ∀ x y : Fin n → Y, (∀ i, π - δ < dist (x i) (y i)) →
        (∀ i j, i ≠ j → |dist (x i) (x j) - π / 2| < δ ∧ |dist (x i) (y j) - π / 2| < δ ∧
          |dist (y i) (y j) - π / 2| < δ) →
            correspondenceEGHDist Y (AngSphere (EuclideanSpace ℝ (Fin n))) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_angSphere_lt.{u} n hε
  refine ⟨δ, hδ, fun Y _ H hdim x y h1 h2 => h Y (.inl H)
    (hdim.trans_lt (by exact_mod_cast (by omega : n - 1 < n))) x y ⟨h1, fun i j hij => ?_⟩⟩
  obtain ⟨h3, h4, h5⟩ := h2 i j hij
  exact ⟨by linarith [(abs_lt.1 h3).1], by linarith [(abs_lt.1 h4).1],
    by linarith [(abs_lt.1 h5).1]⟩

/-- **Exercise 10.9.15 (1)** (p. 396): for `n` and `ε > 0` there is `δ > 0` such that every
`n`-dimensional Alexandrov space `X` of curvature at least `1` with `diam X > π - δ` has a
Gromov-Hausdorff distance less than `ε` from the spherical cone over a compact space `A` of
dimension at most `n - 1`, which is an Alexandrov space of curvature at least `1` or a pair of
points at distance `π`. -/
theorem exercise_10_9_15_1 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [IsAlexandrov 1 X], dimH (univ : Set X) = n →
      π - δ < diam (univ : Set X) → ∃ (A : Type) (_ : MetricSpace A), Nonempty A ∧ CompactSpace A ∧
        (IsAlexandrov 1 A ∨ IsAntipodalPair A) ∧ dimH (univ : Set A) ≤ (n - 1 : ℕ) ∧
          correspondenceEGHDist X (KCone 1 A) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_kCone_lt.{u} n hε
  refine ⟨min δ 1, by positivity, fun X _ H hdim hX => ?_⟩
  obtain ⟨A, _, h1, h2, h3, h4, h5⟩ := h X H hdim.le (by
    by_contra! h'
    refine hX.not_ge (diam_le_of_forall_dist_le ?_ fun x _ y _ => ?_)
    · linarith [min_le_right δ 1, pi_gt_three]
    · linarith [min_le_left δ 1, h' x y])
  refine ⟨A, _, h1, h2, h3, ?_, h5⟩
  rcases h3 with h3 | h3
  · exact dimH_le_pred (κ := 1) h4
  · rw [h3.dimH_eq_zero]
    exact zero_le

/-- **Exercise 10.9.15 (2)** (p. 396): for `n ≥ 1` and `ε > 0` there is `δ > 0` such that every
`n`-dimensional Alexandrov space `X` of curvature at least `1` with radius greater than `π - δ` has
a Gromov-Hausdorff distance less than `ε` from `S^n`. -/
theorem exercise_10_9_15_2 {n : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [IsAlexandrov 1 X], dimH (univ : Set X) = n →
      π - δ < metricRadius X →
        correspondenceEGHDist X (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) <
          ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_lt_of_exists_dist.{u} n hε
  refine ⟨δ, hδ, fun X _ H hdim hX => ?_⟩
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    rw [univ_eq_empty_iff.2 hX, dimH_empty] at hdim
    exact hn (by exact_mod_cast hdim.symm)
  exact h X (.inl H) hdim (exists_lt_dist_of_lt_metricRadius hX)

/-- **Exercise 10.9.15 (3)** (p. 396): for `n ≥ 1` and `ε > 0` there is `δ > 0` such that every
`n`-dimensional Alexandrov space `X` of curvature at least `1` with a volume greater than that of
`S^n` minus `δ` has a Gromov-Hausdorff distance less than `ε` from `S^n`. -/
theorem exercise_10_9_15_3 {n : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [IsAlexandrov 1 X],
      dimH (univ : Set X) = n → μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) <
        μHE[n] (univ : Set X) + ENNReal.ofReal δ →
          correspondenceEGHDist X (AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) <
            ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_correspondenceEGHDist_lt_of_measure.{u} hn hε
  exact ⟨δ, hδ, fun X _ _ _ H => h X H⟩

/-! ### Neighbourhoods close to regions in `ℝⁿ` -/

/-- **Theorem 10.9.16** (p. 396): for `n` and `ε > 0` there is `δ > 0` such that every
`(n, δ)`-strained point in any `n`-dimensional Alexandrov space has a neighbourhood which is
`ε`-close to an open region in `ℝⁿ` for the Lipschitz distance. The neighbourhood is open and can be
taken in every given neighbourhood of the point. -/
theorem theorem_10_9_16 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] (k : ℝ) [IsAlexandrov k X],
      dimH (univ : Set X) = n → ∀ p : X, IsStrained k n δ p → ∀ U ∈ 𝓝 p,
        ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
          lipschitzEDist V W < ENNReal.ofReal ε :=
  exists_forall_isStrained_lipschitzEDist_lt n hε

/-- **Theorem 10.9.16** (p. 396) with an explicit bound: one can take every `δ > 0` with
`24 (n + 1) δ ≤ 1` and `200 (n + 1) ^ 3 δ ≤ ε`. -/
theorem theorem_10_9_16_explicit {X : Type*} [MetricSpace X] {k : ℝ} [H : IsAlexandrov k X] {n : ℕ}
    (hn : dimH (univ : Set X) = n) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : 24 * (n + 1) * δ ≤ 1)
    (hδε : 200 * (n + 1) ^ 3 * δ ≤ ε) {p : X} (hp : IsStrained k n δ p) {U : Set X}
    (hU : U ∈ 𝓝 p) : ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ lipschitzEDist V W < ENNReal.ofReal ε :=
  H.exists_lipschitzEDist_lt_of_isStrained hn hδ hδ1 hδε hp hU

/-- **Corollary 10.9.17** (p. 397): for `n` and `δ > 0` there is `ε > 0` such that the following
holds. If `p` is a point of an `n`-dimensional Alexandrov space and the Gromov-Hausdorff distance of
the space of directions at `p` and `S^{n-1}` is less than `ε`, then `p` has a neighbourhood which is
`δ`-close to an open region in `ℝⁿ` for the Lipschitz distance. -/
theorem corollary_10_9_17 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (X : Type u) [MetricSpace X] (k : ℝ) [IsAlexandrov k X],
      dimH (univ : Set X) = n → ∀ p : X,
        correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
          ENNReal.ofReal ε → ∀ U ∈ 𝓝 p, ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
            ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
              lipschitzEDist V W < ENNReal.ofReal δ :=
  exists_forall_lipschitzEDist_lt n hδ

variable (k : ℝ) in
/-- **Remark 10.9.18** (p. 397), first statement: an `ε`-regular point, that is, a point whose space
of directions has a Gromov-Hausdorff distance less than `ε` from `S^{n-1}`, is
`(n, 2 ε)`-strained. -/
theorem remark_10_9_18_strained {X : Type*} [MetricSpace X] [H : IsAlexandrov k X] {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) {p : X}
    (h : correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
      ENNReal.ofReal ε) : IsStrained k n (2 * ε) p :=
  H.isStrained_of_correspondenceEGHDist_lt k hε h

variable (k : ℝ) in
/-- **Remark 10.9.18** (p. 397), Euclidean neighbourhoods: an `ε`-regular point of an
`n`-dimensional Alexandrov space has a neighbourhood homeomorphic to `ℝⁿ` if
`48 (n + 1) ε ≤ 1`. -/
theorem remark_10_9_18_euclidean {X : Type*} [MetricSpace X] [H : IsAlexandrov k X] {n : ℕ}
    (hn : dimH (univ : Set X) = n) {ε : ℝ} (hε : 0 < ε) (hε1 : 48 * (n + 1) * ε ≤ 1) {p : X}
    (h : correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
      ENNReal.ofReal ε) : ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X,
        φ.source = univ ∧ p ∈ φ.target :=
  H.exists_openPartialHomeomorph_source_eq_univ hn (by positivity) (by linarith)
    (H.isStrained_of_correspondenceEGHDist_lt k hε h)

variable (k : ℝ) in
/-- **Remark 10.9.18** (p. 397), density: the interior of the set of `ε`-regular points of an
`n`-dimensional Alexandrov space is dense. -/
theorem remark_10_9_18_dense {X : Type*} [MetricSpace X] [H : IsAlexandrov k X] {n : ℕ}
    (hn : dimH (univ : Set X) = n) {ε : ℝ} (hε : 0 < ε) :
    Dense (interior {p : X | correspondenceEGHDist (SpaceOfDirections p)
      (AngSphere (EuclideanSpace ℝ (Fin n))) < ENNReal.ofReal ε}) :=
  H.dense_interior_setOf_correspondenceEGHDist_lt k hn hε

variable (k : ℝ) in
/-- **Corollary 10.9.19** (p. 397): a regular point `p` of an `n`-dimensional Alexandrov space has
neighbourhoods arbitrarily close to regions in `ℝⁿ` for the Lipschitz distance. They can be taken
open and arbitrarily small. -/
theorem corollary_10_9_19 {X : Type*} [MetricSpace X] [H : IsAlexandrov k X] {n : ℕ} {p : X}
    (hp : IsRegularPoint n p) {ε : ℝ} (hε : 0 < ε) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
      lipschitzEDist V W < ENNReal.ofReal ε :=
  H.exists_lipschitzEDist_lt_of_isRegularPoint k hp hε hU

/-! ### Balls of almost maximal volume -/

/-- **Exercise 10.9.20** (p. 397): for `n ≥ 1`, `k` and `r > 0` there is `δ > 0` such that the
following holds for every `n`-dimensional Alexandrov space `X` of curvature at least `k`. If the
volume of the ball of radius `r` about `p` is greater than the volume of a ball of radius `r` in the
`n`-dimensional space of constant curvature `k` minus `δ`, then `p` has a neighbourhood homeomorphic
to `ℝⁿ`. If the volume of every ball of radius `r` is at least this number, then `X` is a
topological manifold: it has an atlas of charts with values in `ℝⁿ`. -/
theorem exercise_10_9_20 {n : ℕ} (hn : n ≠ 0) (k : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [IsAlexandrov k X],
      dimH (univ : Set X) = n →
        (∀ p : X, modelVolume k n r < μHE[n] (ball p r) + ENNReal.ofReal δ →
          ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X,
            φ.source = univ ∧ p ∈ φ.target) ∧
        ((∀ p : X, modelVolume k n r ≤ μHE[n] (ball p r) + ENNReal.ofReal δ) →
          Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_euclidean_neighbourhood_of_measure_ball.{u} hn k hr
  refine ⟨δ, hδ, fun X _ _ _ H hdim => ⟨fun p hp => h X hdim p hp.le, fun hX => ?_⟩⟩
  choose φ _ hφ using fun p => h X hdim p (hX p)
  exact ⟨{
    atlas := range fun p => (φ p).symm
    chartAt := fun p => (φ p).symm
    mem_chart_source := hφ
    chart_mem_atlas := fun p => mem_range_self p }⟩

end MetricGeometry
