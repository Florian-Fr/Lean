module

public import PaperLib.Topology.MetricSpace.Correspondence
public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Approximate isometries

A map `f : X → Y` between metric spaces, not necessarily continuous, is an `ε`-isometry if it
changes distances by at most `ε` and every point of `Y` is at distance at most `ε` from its image
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 7.3.27). This
file contains the calculus of these maps and their relation to the Gromov–Hausdorff distance of
arbitrary metric spaces, `Metric.correspondenceEGHDist`, which is defined by correspondences.

## Main definitions

* `IsApproxIsometry ε f`: `|d(f x, f x') - d(x, x')| ≤ ε` for all `x`, `x'`, and every `y` has a
  point `x` with `d(f x, y) ≤ ε`.

## Main results

* `IsApproxIsometry.comp`: the composition `g ∘ f` of an `ε`-isometry `f` and a `δ`-isometry `g` is
  an `(ε + 2δ)`-isometry.
* `IsApproxIsometry.exists_approxInverse`: an `ε`-isometry `f` has a `3ε`-isometry `g` in the other
  direction with `d(f (g y), y) ≤ ε` and `d(g (f x), x) ≤ 2ε`.
* `exists_isApproxIsometry_of_correspondenceEGHDist_lt`,
  `IsApproxIsometry.correspondenceEGHDist_le`: if `d_GH(X, Y) < ε`, there is a `2ε`-isometry from
  `X` to `Y`; if there is an `ε`-isometry, then `d_GH(X, Y) ≤ 3ε / 2`.
* `tendsto_correspondenceEGHDist_iff`, `tendsto_correspondenceEGHDist_iff'`: a family of spaces
  `X i` converges to `Y` along a filter if and only if for every `ε > 0` there are eventually
  `ε`-isometries from `X i` to `Y`, or equivalently from `Y` to `X i`.
* `IsApproxIsometry.exists_mem_closedBall`, `IsApproxIsometry.mapsTo_closedBall`: the behaviour on
  balls.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map `f : X → Y`, not necessarily continuous, is an **`ε`-isometry** if it changes distances by
at most `ε` and every point of `Y` is at distance at most `ε` from a point of the image (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 7.3.27). -/
structure IsApproxIsometry (ε : ℝ) (f : X → Y) : Prop where
  /-- The distances change by at most `ε`. -/
  abs_dist_sub_le (x x' : X) : |dist (f x) (f x') - dist x x'| ≤ ε
  /-- Every point is at distance at most `ε` from a point of the image. -/
  exists_dist_le (y : Y) : ∃ x, dist (f x) y ≤ ε

variable {ε δ : ℝ} {f f' : X → Y} {g : Y → Z}

/-! ### First properties -/

namespace IsApproxIsometry

theorem nonneg [Nonempty X] (hf : IsApproxIsometry ε f) : 0 ≤ ε :=
  (abs_nonneg _).trans (hf.abs_dist_sub_le (Classical.arbitrary X) (Classical.arbitrary X))

theorem nonneg_of_nonempty [Nonempty Y] (hf : IsApproxIsometry ε f) : 0 ≤ ε :=
  let ⟨_, hx⟩ := hf.exists_dist_le (Classical.arbitrary Y)
  dist_nonneg.trans hx

theorem dist_le (hf : IsApproxIsometry ε f) (x x' : X) : dist (f x) (f x') ≤ dist x x' + ε := by
  linarith [(abs_le.1 (hf.abs_dist_sub_le x x')).2]

theorem dist_le' (hf : IsApproxIsometry ε f) (x x' : X) : dist x x' ≤ dist (f x) (f x') + ε := by
  linarith [(abs_le.1 (hf.abs_dist_sub_le x x')).1]

theorem mono (hf : IsApproxIsometry ε f) (h : ε ≤ δ) : IsApproxIsometry δ f :=
  ⟨fun x x' ↦ (hf.abs_dist_sub_le x x').trans h,
    fun y ↦ (hf.exists_dist_le y).imp fun _ hx ↦ hx.trans h⟩

/-- The space `X` is empty if and only if `Y` is. -/
theorem nonempty_iff (hf : IsApproxIsometry ε f) : Nonempty X ↔ Nonempty Y :=
  ⟨fun ⟨x⟩ ↦ ⟨f x⟩, fun ⟨y⟩ ↦ (hf.exists_dist_le y).nonempty⟩

end IsApproxIsometry

/-- A surjective map that changes distances by at most `ε` is an `ε`-isometry. -/
theorem _root_.Function.Surjective.isApproxIsometry (hf : Function.Surjective f) (hε : 0 ≤ ε)
    (h : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ ε) : IsApproxIsometry ε f :=
  ⟨h, fun y ↦ let ⟨x, hx⟩ := hf y; ⟨x, by simpa [hx] using hε⟩⟩

/-- An isometry onto `Y` is a `0`-isometry. -/
theorem _root_.Isometry.isApproxIsometry (hf : Isometry f) (hs : Function.Surjective f) :
    IsApproxIsometry 0 f :=
  hs.isApproxIsometry le_rfl fun x x' ↦ by simp [hf.dist_eq]

theorem _root_.IsometryEquiv.isApproxIsometry (e : X ≃ᵢ Y) : IsApproxIsometry 0 e :=
  e.isometry.isApproxIsometry e.surjective

theorem isApproxIsometry_id (hε : 0 ≤ ε) : IsApproxIsometry ε (id : X → X) :=
  ((IsometryEquiv.refl X).isApproxIsometry).mono hε

/-- Between metric spaces, `0`-isometries are the isometries onto `Y`. -/
theorem isApproxIsometry_zero_iff {Y : Type*} [MetricSpace Y] {f : X → Y} :
    IsApproxIsometry 0 f ↔ Isometry f ∧ Function.Surjective f :=
  ⟨fun hf ↦ ⟨Isometry.of_dist_eq fun x x' ↦
      sub_eq_zero.1 (abs_nonpos_iff.1 (hf.abs_dist_sub_le x x')),
    fun y ↦ (hf.exists_dist_le y).imp fun _ hx ↦ dist_le_zero.1 hx⟩,
    fun hf ↦ hf.1.isApproxIsometry hf.2⟩

/-- The inclusion of a set `s` such that every point is at distance at most `ε` from `s`. -/
theorem isApproxIsometry_subtype_val {s : Set X} (hε : 0 ≤ ε) (hs : ∀ x, ∃ y ∈ s, dist y x ≤ ε) :
    IsApproxIsometry ε ((↑) : s → X) :=
  ⟨fun x x' ↦ by simpa [Subtype.dist_eq] using hε, fun x ↦
    let ⟨y, hy, h⟩ := hs x; ⟨⟨y, hy⟩, h⟩⟩

theorem mapEDistortion_le_ofReal_iff (hε : 0 ≤ ε) :
    mapEDistortion f ≤ ENNReal.ofReal ε ↔ ∀ x x', |dist (f x) (f x') - dist x x'| ≤ ε := by
  rw [mapEDistortion_le_iff]
  refine forall₂_congr fun x x' ↦ ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hε, abs_sub_comm]

/-- An `ε`-isometry in terms of the distortion of the map and of covers. -/
theorem isApproxIsometry_iff_mapEDistortion (hε : 0 ≤ ε) :
    IsApproxIsometry ε f ↔
      mapEDistortion f ≤ ENNReal.ofReal ε ∧ IsCover ε.toNNReal univ (range f) := by
  rw [mapEDistortion_le_ofReal_iff hε, isCover_iff_subset_iUnion_closedBall,
    Real.coe_toNNReal ε hε]
  refine ⟨fun h ↦ ⟨h.1, fun y _ ↦ ?_⟩, fun h ↦ ⟨h.1, fun y ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.2 y
    exact mem_iUnion₂.2 ⟨f x, mem_range_self x, by rwa [mem_closedBall']⟩
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := mem_iUnion₂.1 (h.2 (mem_univ y))
    exact ⟨x, by rwa [mem_closedBall'] at hx⟩

/-- An `ε`-isometry is a `(1, ε)`-quasi-isometry, and conversely. -/
theorem isApproxIsometry_iff_isQuasiIsometry (hε : 0 ≤ ε) :
    IsApproxIsometry ε f ↔ IsQuasiIsometry 1 ε f := by
  rw [isQuasiIsometry_iff, isQuasiIsometricEmbedding_iff]
  refine ⟨fun h ↦ ⟨⟨le_rfl, hε, fun x x' ↦ ⟨?_, ?_⟩⟩, h.2⟩, fun h ↦ ⟨fun x x' ↦ ?_, h.2⟩⟩
  · linarith [h.dist_le' x x']
  · linarith [h.dist_le x x']
  · have := h.1.2.2 x x'
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### Composition, perturbation, approximate inverse -/

namespace IsApproxIsometry

/-- **Composition of approximate isometries.** If `f` is an `ε`-isometry and `g` is a `δ`-isometry,
then `g ∘ f` is an `(ε + 2δ)`-isometry. -/
theorem comp (hg : IsApproxIsometry δ g) (hf : IsApproxIsometry ε f) :
    IsApproxIsometry (ε + 2 * δ) (g ∘ f) where
  abs_dist_sub_le x x' := by
    have h1 := abs_le.1 (hg.abs_dist_sub_le (f x) (f x'))
    have h2 := abs_le.1 (hf.abs_dist_sub_le x x')
    have := (abs_nonneg _).trans (hg.abs_dist_sub_le (f x) (f x'))
    exact abs_le.2 ⟨by simp only [Function.comp]; linarith, by simp only [Function.comp]; linarith⟩
  exists_dist_le z := by
    obtain ⟨y, hy⟩ := hg.exists_dist_le z
    obtain ⟨x, hx⟩ := hf.exists_dist_le y
    refine ⟨x, ?_⟩
    simp only [Function.comp]
    linarith [dist_triangle (g (f x)) (g y) z, hg.dist_le (f x) y]

/-- A map at distance at most `δ` from an `ε`-isometry is an `(ε + 2δ)`-isometry. -/
theorem of_dist_le (hf : IsApproxIsometry ε f) (h : ∀ x, dist (f x) (f' x) ≤ δ) :
    IsApproxIsometry (ε + 2 * δ) f' where
  abs_dist_sub_le x x' := by
    have h1 := abs_le.1 (hf.abs_dist_sub_le x x')
    have h2 := abs_le.1 (_root_.abs_dist_sub_le (f x) (f' x) (f x'))
    have h3 := abs_le.1 (_root_.abs_dist_sub_le (f x') (f' x') (f' x))
    rw [dist_comm (f x') (f' x), dist_comm (f' x') (f' x)] at h3
    have := h x
    have := h x'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exists_dist_le y := by
    obtain ⟨x, hx⟩ := hf.exists_dist_le y
    have := (dist_nonneg (x := f x) (y := f' x)).trans (h x)
    exact ⟨x, by linarith [dist_triangle (f' x) (f x) y, h x, dist_comm (f x) (f' x)]⟩

/-- **Approximate inverse.** An `ε`-isometry `f : X → Y` has a `3ε`-isometry `g : Y → X` such that
`f ∘ g` is `ε`-close and `g ∘ f` is `2ε`-close to the identity. -/
theorem exists_approxInverse (hf : IsApproxIsometry ε f) :
    ∃ g : Y → X, IsApproxIsometry (3 * ε) g ∧ (∀ y, dist (f (g y)) y ≤ ε) ∧
      ∀ x, dist (g (f x)) x ≤ 2 * ε := by
  choose g hg using hf.exists_dist_le
  have h2 (x : X) : dist (g (f x)) x ≤ 2 * ε := by
    linarith [hf.dist_le' (g (f x)) x, hg (f x)]
  refine ⟨g, ⟨fun y y' ↦ ?_, fun x ↦ ⟨f x, (h2 x).trans ?_⟩⟩, hg, h2⟩
  · have h1 := abs_le.1 (hf.abs_dist_sub_le (g y) (g y'))
    have h2 := abs_le.1 (_root_.abs_dist_sub_le (f (g y)) y (f (g y')))
    have h3 := abs_le.1 (_root_.abs_dist_sub_le (f (g y')) y' y)
    rw [dist_comm (f (g y')) y, dist_comm y' y] at h3
    have := hg y
    have := hg y'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · linarith [dist_nonneg.trans (hg (f x))]

/-! ### Balls, bounded sets and nets -/

theorem mapsTo_closedBall (hf : IsApproxIsometry ε f) (x : X) (r : ℝ) :
    MapsTo f (closedBall x r) (closedBall (f x) (r + ε)) := fun x' hx' ↦
  mem_closedBall.2 (by linarith [hf.dist_le x' x, mem_closedBall.1 hx'])

/-- A point of the ball of radius `r` about `f x` is `ε`-close to the image of a point of the ball
of radius `r + 2ε` about `x`. -/
theorem exists_mem_closedBall (hf : IsApproxIsometry ε f) {x : X} {y : Y} {r : ℝ}
    (hy : y ∈ closedBall (f x) r) : ∃ x' ∈ closedBall x (r + 2 * ε), dist (f x') y ≤ ε := by
  obtain ⟨x', hx'⟩ := hf.exists_dist_le y
  refine ⟨x', mem_closedBall.2 ?_, hx'⟩
  linarith [hf.dist_le' x' x, dist_triangle (f x') y (f x), mem_closedBall.1 hy]

/-- The image of a set that is `δ`-dense is `(δ + 2ε)`-dense. -/
theorem exists_mem_dist_le (hf : IsApproxIsometry ε f) {s : Set X} (hs : ∀ x, ∃ y ∈ s, dist y x ≤ δ)
    (y : Y) : ∃ z ∈ f '' s, dist z y ≤ δ + 2 * ε := by
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  obtain ⟨x', hx's, hx'⟩ := hs x
  exact ⟨f x', mem_image_of_mem f hx's, by
    linarith [dist_triangle (f x') (f x) y, hf.dist_le x' x]⟩

/-- The preimages under `f` of points of `Y`, one for each point of a `δ`-dense set, are
`(δ + 2ε)`-dense. -/
theorem exists_dist_le_of_dist_le (hf : IsApproxIsometry ε f) {s : Set X}
    (hs : ∀ y, ∃ x ∈ s, dist (f x) y ≤ δ) (x : X) : ∃ x' ∈ s, dist x' x ≤ δ + ε := by
  obtain ⟨x', hx's, hx'⟩ := hs (f x)
  exact ⟨x', hx's, by linarith [hf.dist_le' x' x]⟩

/-- If `s` is mapped to `t` and every point of `t` is `δ`-close to the image of a point of `s`, then
the restriction `s → t` is a `max ε δ`-isometry. -/
theorem restrict (hf : IsApproxIsometry ε f) {s : Set X} {t : Set Y} (h : MapsTo f s t)
    (hst : ∀ y ∈ t, ∃ x ∈ s, dist (f x) y ≤ δ) : IsApproxIsometry (max ε δ) (h.restrict f s t) :=
  ⟨fun x x' ↦ (hf.abs_dist_sub_le x x').trans (le_max_left _ _), fun y ↦
    let ⟨x, hx, hd⟩ := hst y y.2; ⟨⟨x, hx⟩, hd.trans (le_max_right _ _)⟩⟩

/-- The restriction to a subset, as a map to its image. -/
theorem imageFactorization (hf : IsApproxIsometry ε f) (hε : 0 ≤ ε) (s : Set X) :
    IsApproxIsometry ε (s.imageFactorization f) :=
  imageFactorization_surjective.isApproxIsometry hε fun x x' ↦ hf.abs_dist_sub_le x x'

theorem boundedSpace (hf : IsApproxIsometry ε f) [BoundedSpace X] : BoundedSpace Y := by
  refine ⟨isBounded_iff.2 ⟨diam (univ : Set X) + 3 * ε, fun y _ y' _ ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  obtain ⟨x', hx'⟩ := hf.exists_dist_le y'
  linarith [dist_triangle4 y (f x) (f x') y', dist_comm y (f x), hf.dist_le x x',
    dist_le_diam_of_mem (Bornology.IsBounded.all univ) (mem_univ x) (mem_univ x')]

theorem boundedSpace_iff (hf : IsApproxIsometry ε f) : BoundedSpace X ↔ BoundedSpace Y :=
  ⟨fun _ ↦ hf.boundedSpace, fun _ ↦ let ⟨_, hg, _⟩ := hf.exists_approxInverse; hg.boundedSpace⟩

end IsApproxIsometry

/-! ### The Gromov–Hausdorff distance -/

theorem edistortion_le_ofReal_iff {R : Set (X × Y)} (hε : 0 ≤ ε) :
    edistortion R ≤ ENNReal.ofReal ε ↔
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ ε := by
  rw [edistortion_le_iff]
  refine forall₂_congr fun p _ ↦ forall₂_congr fun q _ ↦ ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hε]

/-- The distance is less than `r` if and only if there is a correspondence whose distortion is less
than `2r`. -/
theorem correspondenceEGHDist_lt_iff {r : ℝ≥0∞} :
    correspondenceEGHDist X Y < r ↔
      ∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < 2 * r := by
  rw [correspondenceEGHDist_def, ENNReal.div_lt_iff (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
    mul_comm r]
  simp only [iInf_lt_iff, exists_prop]

/-- A correspondence whose distances differ by at most `2r` bounds the distance by `r`. -/
theorem _root_.Metric.IsCorrespondence.correspondenceEGHDist_le {R : Set (X × Y)}
    (hR : IsCorrespondence R) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * r) :
    correspondenceEGHDist X Y ≤ ENNReal.ofReal r := by
  rw [correspondenceEGHDist_def]
  refine ENNReal.div_le_of_le_mul ((iInf₂_le R hR).trans ?_)
  rw [mul_comm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  exact (edistortion_le_ofReal_iff (by positivity)).2 h

/-- If `d_GH(X, Y) < ε`, there is a correspondence whose distances differ by less than `2ε`,
uniformly. -/
theorem exists_isCorrespondence_of_lt (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    ∃ R : Set (X × Y), IsCorrespondence R ∧ ∃ c, 0 ≤ c ∧ c < 2 * ε ∧
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ c := by
  obtain ⟨R, hR, hlt⟩ := correspondenceEGHDist_lt_iff.1 h
  have hR0 : edistortion R ≠ ⊤ := ne_top_of_lt hlt
  refine ⟨R, hR, distortion R, distortion_nonneg R, ?_,
    fun p hp q hq ↦ abs_dist_sub_le_distortion hR0 hp hq⟩
  rw [← ofReal_distortion hR0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul zero_le_two] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1

/-- **Small distance gives approximate isometries**: if `d_GH(X, Y) < ε`, then there is a
`2ε`-isometry from `X` to `Y`, and even an `ε'`-isometry with `ε' < 2ε` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Corollary 7.3.28 (1)). -/
theorem exists_isApproxIsometry_lt_of_correspondenceEGHDist_lt
    (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    ∃ ε' < 2 * ε, 0 ≤ ε' ∧ ∃ f : X → Y, IsApproxIsometry ε' f := by
  obtain ⟨R, hR, c, hc, hcε, hd⟩ := exists_isCorrespondence_of_lt h
  choose f hf using hR.1
  refine ⟨c, hcε, hc, f, fun x x' ↦ ?_, fun y ↦ ?_⟩
  · rw [abs_sub_comm]
    exact hd _ (hf x) _ (hf x')
  · obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨x, by simpa using hd _ (hf x) _ hx⟩

/-- If `d_GH(X, Y) < ε`, then there is a `2ε`-isometry from `X` to `Y` (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Corollary 7.3.28 (1)). -/
theorem exists_isApproxIsometry_of_correspondenceEGHDist_lt
    (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) : ∃ f : X → Y, IsApproxIsometry (2 * ε) f :=
  let ⟨_, h, _, f, hf⟩ := exists_isApproxIsometry_lt_of_correspondenceEGHDist_lt h
  ⟨f, hf.mono h.le⟩

/-- **Approximate isometries bound the distance**: if there is an `ε`-isometry from `X` to `Y`, then
`d_GH(X, Y) ≤ 3ε / 2` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), proof
of Corollary 7.3.28 (2)). -/
theorem IsApproxIsometry.correspondenceEGHDist_le (hf : IsApproxIsometry ε f) :
    correspondenceEGHDist X Y ≤ ENNReal.ofReal (3 / 2 * ε) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hY : IsEmpty Y := by
      rw [← not_nonempty_iff, ← hf.nonempty_iff, not_nonempty_iff]; exact hX
    refine (Metric.IsCorrespondence.correspondenceEGHDist_le (R := (∅ : Set (X × Y)))
      (isCorrespondence_empty_iff.2 ⟨hX, hY⟩) (r := 0) le_rfl (by simp)).trans (by simp)
  have hε := hf.nonneg
  refine Metric.IsCorrespondence.correspondenceEGHDist_le (R := {p | dist (f p.1) p.2 ≤ ε})
    ⟨fun x ↦ ⟨f x, by simpa using hε⟩, hf.exists_dist_le⟩ (by positivity) ?_
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
  simp only [mem_ofPred_eq] at hp hq
  have h1 := abs_le.1 (hf.abs_dist_sub_le x x')
  have h2 := abs_le.1 (_root_.abs_dist_sub_le (f x) y (f x'))
  have h3 := abs_le.1 (_root_.abs_dist_sub_le (f x') y' y)
  rw [dist_comm (f x') y, dist_comm y' y] at h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If there is an `ε`-isometry from `X` to `Y` and `ε > 0`, then `d_GH(X, Y) < 2ε` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Corollary 7.3.28 (2)). -/
theorem IsApproxIsometry.correspondenceEGHDist_lt (hf : IsApproxIsometry ε f) (hε : 0 < ε) :
    correspondenceEGHDist X Y < ENNReal.ofReal (2 * ε) :=
  hf.correspondenceEGHDist_le.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))

/-- If the distortion of `f` is at most `ε` and the distance of every point from the image is at
most `ε`, not necessarily attained, then `f` is an `ε'`-isometry for all `ε' > ε`, and
conversely. -/
theorem forall_isApproxIsometry_iff (hε : 0 ≤ ε) : (∀ ε' > ε, IsApproxIsometry ε' f) ↔
    mapEDistortion f ≤ ENNReal.ofReal ε ∧ ∀ y, infEDist y (range f) ≤ ENNReal.ofReal ε := by
  rw [mapEDistortion_le_ofReal_iff hε]
  refine ⟨fun h ↦ ⟨fun x x' ↦ le_of_forall_gt_imp_ge_of_dense fun ε' h' ↦
    (h ε' h').abs_dist_sub_le x x', fun y ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_⟩,
    fun h ε' hε' ↦ ⟨fun x x' ↦ (h.1 x x').trans hε'.le, fun y ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := (h (ε + η) (lt_add_of_pos_right _ hη)).exists_dist_le y
    refine (infEDist_le_edist_of_mem (mem_range_self x)).trans ?_
    rw [edist_comm, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hε η.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hx
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := infEDist_lt_iff.1 ((h.2 y).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt hε')).2 hε'))
    rw [edist_comm, edist_lt_ofReal] at hx
    exact ⟨x, hx.le⟩

/-! ### Convergence -/

section Convergence

variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  {Y : Type*} [PseudoMetricSpace Y]

/-- **Convergence by approximate isometries.** The spaces `X i` converge to `Y` in the sense of
Gromov and Hausdorff, along a filter, if and only if for every `ε > 0` there are eventually
`ε`-isometries from `X i` to `Y` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001), Section 7.4.1). -/
theorem tendsto_correspondenceEGHDist_iff :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∃ f : X i → Y, IsApproxIsometry ε f := by
  rw [ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (ENNReal.ofReal (ε / 4)) (by positivity)] with i hi
    obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (ε := ε / 2)
      (hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
    exact ⟨f, hf.mono (by linarith)⟩
  · obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      exact ⟨r, by simpa using hr0, by simpa using hr.le⟩
    filter_upwards [h (r / 2) (by positivity)] with i ⟨f, hf⟩
    refine hf.correspondenceEGHDist_le.trans ((ENNReal.ofReal_le_ofReal ?_).trans hr)
    linarith

/-- The spaces `X i` converge to `Y` if and only if for every `ε > 0` there are eventually
`ε`-isometries from `Y` to `X i`. -/
theorem tendsto_correspondenceEGHDist_iff' :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ i in l, ∃ f : Y → X i, IsApproxIsometry ε f := by
  rw [tendsto_correspondenceEGHDist_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩ <;>
  · filter_upwards [h (ε / 3) (by positivity)] with i ⟨f, hf⟩
    obtain ⟨g, hg, -⟩ := hf.exists_approxInverse
    exact ⟨g, hg.mono (by linarith)⟩

/-- Approximate isometries `f i : X i → Y` with constants `ε i` that converge to zero imply
convergence. -/
theorem tendsto_correspondenceEGHDist_of_isApproxIsometry {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ f : X i → Y, IsApproxIsometry (ε i) f) :
    Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) :=
  tendsto_correspondenceEGHDist_iff.2 fun δ hδ ↦ by
    filter_upwards [h, hε.eventually_le_const hδ] with i ⟨f, hf⟩ hi using ⟨f, hf.mono hi⟩

/-- For a sequence of spaces there are constants `ε n` that converge to zero, and `ε n`-isometries
`X n → Y` for all large `n`. -/
theorem tendsto_correspondenceEGHDist_atTop_iff {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ↔
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ f : X n → Y, IsApproxIsometry (ε n) f := by
  refine ⟨fun h ↦ ?_, fun ⟨ε, hε, h⟩ ↦ tendsto_correspondenceEGHDist_of_isApproxIsometry hε h⟩
  refine ⟨fun n ↦ 2 * ((correspondenceEGHDist (X n) Y).toReal + 1 / ((n : ℝ) + 1)), ?_, ?_⟩
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa using (h1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul 2
  · filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with n hn
    refine exists_isApproxIsometry_of_correspondenceEGHDist_lt ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hn.ne]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

end Convergence

end TopComb.MetricConvergence
