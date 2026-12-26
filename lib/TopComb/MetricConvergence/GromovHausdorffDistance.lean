module

public import TopComb.GromovHausdorff.Gluing
public import TopComb.GromovHausdorff.Hausdorff
public import TopComb.MetricConvergence.LipschitzDistance

/-!
# The Gromov–Hausdorff distance of arbitrary metric spaces

The distance `Metric.correspondenceEGHDist X Y` of two metric spaces, with values in `[0, ∞]`, is
defined by correspondences. This file contains its description by isometric embeddings into a common
space and by metrics on the disjoint union, the comparison of diameters, the distortion of
correspondences that come from maps, and the case of distance zero.

## Main results

* `correspondenceEGHDist_lt_iff_exists_isometry`,
  `correspondenceEGHDist_lt_iff_exists_metricSpace_sum`: `d_GH(X, Y) < r` if and only if `X` and `Y`
  have isometric copies with Hausdorff distance less than `r` in some metric space, or in the
  disjoint union `X ⊕ Y` with a metric that extends those of `X` and `Y`.
* `correspondenceEGHDist_ne_top`, `ediam_le_ediam_add_correspondenceEGHDist`: finiteness for bounded
  spaces; `diam X ≤ diam Y + 2 d_GH(X, Y)`.
* `edistortion_range_prodMk`, `edistortion_range_graph`, `IsCorrespondence.exists_surjective`:
  correspondences given by two surjective maps.
* `edistortion_eq_zero_iff`: a correspondence has distortion zero if and only if it is the graph of
  an isometry.
* `nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero`: a compact and a complete metric space
  with distance zero are isometric.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

universe u v

/-! ### Isometric embeddings into a common space -/

section Embedding

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

omit [MetricSpace X] [MetricSpace Y] in
/-- If the points of a correspondence are at distance at most `r` in a common space, then the
Hausdorff distance of the images is at most `r`. -/
theorem hausdorffEDist_range_le_of_isCorrespondence {Z : Type*} [PseudoMetricSpace Z] {φ : X → Z}
    {ψ : Y → Z} {R : Set (X × Y)} (hR : IsCorrespondence R) {r : ℝ}
    (h : ∀ p ∈ R, dist (φ p.1) (ψ p.2) ≤ r) :
    hausdorffEDist (range φ) (range ψ) ≤ ENNReal.ofReal r := by
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hR.1 x
    exact ⟨_, ⟨y, rfl⟩, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h _ hy)⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨_, ⟨x, rfl⟩, by
      rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (h _ hx)⟩

/-- **The Gromov–Hausdorff distance by isometric copies in a common space**: `d_GH(X, Y) < r` if and
only if `X` and `Y` have isometric embeddings into a metric space such that the Hausdorff distance
of the images is less than `r` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001), Definition 7.3.10 and Theorem 7.3.25). -/
theorem correspondenceEGHDist_lt_iff_exists_isometry {r : ℝ} :
    correspondenceEGHDist X Y < ENNReal.ofReal r ↔
      ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (φ : X → Z) (ψ : Y → Z),
        Isometry φ ∧ Isometry ψ ∧ hausdorffEDist (range φ) (range ψ) < ENNReal.ofReal r := by
  refine ⟨fun h ↦ ?_, fun ⟨Z, _, φ, ψ, hφ, hψ, h⟩ ↦
    (correspondenceEGHDist_le_hausdorffEDist_range hφ hψ).trans_lt h⟩
  obtain ⟨s, hs, hsr⟩ := exists_between h
  lift s to ℝ≥0 using ne_top_of_lt hsr
  have hs0 : 0 < (s : ℝ) := by simpa using hs.bot_lt
  rw [← ENNReal.ofReal_coe_nnreal] at hs hsr
  obtain ⟨Z, _, φ, ψ, R, hφ, hψ, hR, hd⟩ := exists_isometry_of_correspondenceEGHDist_lt hs0 hs
  exact ⟨Z, _, φ, ψ, hφ, hψ, (hausdorffEDist_range_le_of_isCorrespondence hR hd).trans_lt hsr⟩

/-- **The Gromov–Hausdorff distance by metrics on the disjoint union**: `d_GH(X, Y) < r` if and only
if `X ⊕ Y` has a metric that extends those of `X` and `Y` and for which the Hausdorff distance of
`X` and `Y` is less than `r` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Remark 7.3.12). -/
theorem correspondenceEGHDist_lt_iff_exists_metricSpace_sum {r : ℝ} :
    correspondenceEGHDist X Y < ENNReal.ofReal r ↔
      ∃ _ : MetricSpace (X ⊕ Y), Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
        hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) < ENNReal.ofReal r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hφ, hψ, h⟩ ↦
    (correspondenceEGHDist_le_hausdorffEDist_range hφ hψ).trans_lt h⟩
  obtain ⟨s, hs, hsr⟩ := exists_between h
  lift s to ℝ≥0 using ne_top_of_lt hsr
  have hs0 : 0 < (s : ℝ) := by simpa using hs.bot_lt
  rw [← ENNReal.ofReal_coe_nnreal] at hs hsr
  obtain ⟨R, hR, c, hc0, hc, hd⟩ := exists_isCorrespondence_of_lt hs
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · let := Metric.metricSpaceSum (X := X) (Y := Y)
    refine ⟨inferInstance, Metric.isometry_inl, Metric.isometry_inr, ?_⟩
    exact (hausdorffEDist_range_le_of_isCorrespondence hR
      fun p _ ↦ isEmptyElim p.1).trans_lt hsr
  · obtain ⟨y, hxy⟩ := hR.1 x
    have : Nonempty R := ⟨⟨(x, y), hxy⟩⟩
    have hd' : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * (s : ℝ) :=
      fun p hp q hq ↦ (hd p hp q hq).trans hc.le
    let := correspondenceGlueMetric R hs0 hd'
    refine ⟨this, isometry_inl_correspondenceGlue R hs0 hd',
      isometry_inr_correspondenceGlue R hs0 hd', ?_⟩
    exact (hausdorffEDist_range_le_of_isCorrespondence hR
      fun p hp ↦ (dist_inl_inr_correspondenceGlue R hs0 hd' hp).le).trans_lt hsr

/-- It suffices to have a pseudometric on `X ⊕ Y`. -/
theorem correspondenceEGHDist_lt_iff_exists_pseudoMetricSpace_sum {r : ℝ} :
    correspondenceEGHDist X Y < ENNReal.ofReal r ↔
      ∃ _ : PseudoMetricSpace (X ⊕ Y),
        Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
          hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) < ENNReal.ofReal r :=
  ⟨fun h ↦ let ⟨m, h⟩ := correspondenceEGHDist_lt_iff_exists_metricSpace_sum.1 h
    ⟨m.toPseudoMetricSpace, h⟩, fun ⟨_, hφ, hψ, h⟩ ↦
    (correspondenceEGHDist_le_hausdorffEDist_range hφ hψ).trans_lt h⟩

end Embedding

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-! ### Diameters -/

/-- The distance of two nonempty bounded spaces is at most half the larger diameter. -/
theorem correspondenceEGHDist_le_max_diam [Nonempty X] [Nonempty Y] [BoundedSpace X]
    [BoundedSpace Y] : correspondenceEGHDist X Y ≤
      ENNReal.ofReal (max (diam (univ : Set X)) (diam (univ : Set Y)) / 2) := by
  refine Metric.IsCorrespondence.correspondenceEGHDist_le (R := univ)
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩, fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩
    (by positivity) fun p _ q _ ↦ ?_
  have h1 : dist p.1 q.1 ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem (Bornology.IsBounded.all univ) (mem_univ _) (mem_univ _)
  have h2 : dist p.2 q.2 ≤ diam (univ : Set Y) :=
    dist_le_diam_of_mem (Bornology.IsBounded.all univ) (mem_univ _) (mem_univ _)
  have h3 := le_max_left (diam (univ : Set X)) (diam (univ : Set Y))
  have h4 := le_max_right (diam (univ : Set X)) (diam (univ : Set Y))
  have h5 := dist_nonneg (x := p.1) (y := q.1)
  have h6 := dist_nonneg (x := p.2) (y := q.2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The distance of two nonempty bounded spaces is finite (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry* (2001), Exercise 7.3.13). -/
theorem correspondenceEGHDist_ne_top [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y] :
    correspondenceEGHDist X Y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top correspondenceEGHDist_le_max_diam

/-- **The diameter is Lipschitz with constant two** for the Gromov–Hausdorff distance (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.3.14). -/
theorem ediam_le_ediam_add_correspondenceEGHDist :
    ediam (univ : Set X) ≤ ediam (univ : Set Y) + 2 * correspondenceEGHDist X Y := by
  rw [correspondenceEGHDist_def, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.add_iInf]
  refine le_iInf₂ fun R hR ↦ ediam_le fun x _ x' _ ↦ ?_
  obtain ⟨y, hy⟩ := hR.1 x
  obtain ⟨y', hy'⟩ := hR.1 x'
  have h1 := edist_dist_le_edistortion hy hy'
  have h2 : edist y y' ≤ ediam (univ : Set Y) := edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  refine le_trans ?_ (add_le_add h2 h1)
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq]
  linarith [le_abs_self (dist x x' - dist y y')]

theorem diam_le_diam_add [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y] :
    diam (univ : Set X) ≤ diam (univ : Set Y) + 2 * (correspondenceEGHDist X Y).toReal := by
  have h1 : ediam (univ : Set Y) ≠ ⊤ := (Bornology.IsBounded.all univ).ediam_ne_top
  have h2 := correspondenceEGHDist_ne_top (X := X) (Y := Y)
  have h3 := ENNReal.toReal_mono (by finiteness)
    (ediam_le_ediam_add_correspondenceEGHDist (X := X) (Y := Y))
  rwa [ENNReal.toReal_add h1 (by finiteness), ENNReal.toReal_mul] at h3

/-- For nonempty bounded spaces, `|diam X - diam Y| ≤ 2 d_GH(X, Y)`. -/
theorem abs_diam_sub_diam_le [Nonempty X] [Nonempty Y] [BoundedSpace X] [BoundedSpace Y] :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 2 * (correspondenceEGHDist X Y).toReal := by
  have h1 := diam_le_diam_add (X := X) (Y := Y)
  have h2 := diam_le_diam_add (X := Y) (Y := X)
  rw [correspondenceEGHDist_comm] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Correspondences given by maps -/

/-- The distortion of the correspondence `{(f z, g z)}` is `sup |d(f z, f z') - d(g z, g z')|`. -/
theorem edistortion_range_prodMk {I : Type*} (f : I → X) (g : I → Y) :
    edistortion (range fun z ↦ (f z, g z)) =
      ⨆ (z) (z'), edist (dist (f z) (f z')) (dist (g z) (g z')) := by
  simp only [edistortion_def, iSup_range]

/-- The graph of a map has the distortion of the map. -/
theorem edistortion_range_graph (f : X → Y) :
    edistortion (range fun x ↦ (x, f x)) = mapEDistortion f :=
  edistortion_range_prodMk id f

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
/-- Two surjective maps from a set give a correspondence. -/
theorem isCorrespondence_range_prodMk {I : Type*} {f : I → X} {g : I → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsCorrespondence (range fun z ↦ (f z, g z)) :=
  ⟨fun x ↦ let ⟨z, hz⟩ := hf x; ⟨g z, z, by simp [hz]⟩,
    fun y ↦ let ⟨z, hz⟩ := hg y; ⟨f z, z, by simp [hz]⟩⟩

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
/-- Every correspondence is given by two surjective maps. -/
theorem _root_.Metric.IsCorrespondence.exists_surjective {R : Set (X × Y)}
    (hR : IsCorrespondence R) : ∃ (f : R → X) (g : R → Y), Function.Surjective f ∧
      Function.Surjective g ∧ R = range fun z ↦ (f z, g z) :=
  ⟨fun z ↦ z.1.1, fun z ↦ z.1.2, fun x ↦ let ⟨y, hy⟩ := hR.1 x; ⟨⟨_, hy⟩, rfl⟩,
    fun y ↦ let ⟨x, hx⟩ := hR.2 y; ⟨⟨_, hx⟩, rfl⟩, by simp⟩

/-- A correspondence of metric spaces has distortion zero if and only if it is the graph of an
isometry (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.3.24). -/
theorem edistortion_eq_zero_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)}
    (hR : IsCorrespondence R) :
    edistortion R = 0 ↔ ∃ e : X ≃ᵢ Y, R = range fun x ↦ (x, e x) := by
  constructor
  · intro h
    have hd (p) (hp : p ∈ R) (q) (hq : q ∈ R) : dist p.1 q.1 = dist p.2 q.2 := by
      have := (edistortion_le_ofReal_iff le_rfl).1 (h.trans_le (zero_le (a := ENNReal.ofReal 0)))
        p hp q hq
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    choose f hf using hR.1
    choose g hg using hR.2
    have hu (p) (hp : p ∈ R) : p.2 = f p.1 := by
      simpa using hd p hp _ (hf p.1)
    refine ⟨IsometryEquiv.mk' f g (fun y ↦ (hu _ (hg y)).symm)
      (.of_dist_eq fun x x' ↦ (hd _ (hf x) _ (hf x')).symm), ?_⟩
    ext p
    refine ⟨fun hp ↦ ⟨p.1, Prod.ext rfl (hu p hp).symm⟩, ?_⟩
    rintro ⟨x, rfl⟩
    exact hf x
  · rintro ⟨e, rfl⟩
    rw [edistortion_range_graph]
    exact mapEDistortion_eq_zero_iff.2 e.isometry

/-! ### Distance zero -/

/-- A space with approximate isometries from totally bounded spaces for all `ε > 0` is totally
bounded. -/
theorem totallyBounded_univ_of_isApproxIsometry
    (h : ∀ ε > 0, ∃ (X : Type u) (_ : PseudoMetricSpace X) (f : X → Y),
      TotallyBounded (univ : Set X) ∧ IsApproxIsometry ε f) : TotallyBounded (univ : Set Y) := by
  refine totallyBounded_iff.2 fun ε hε ↦ ?_
  obtain ⟨X, _, f, hX, hf⟩ := h (ε / 4) (by positivity)
  obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 hX (ε / 4) (by positivity)
  refine ⟨f '' t, ht.image f, fun y _ ↦ ?_⟩
  have hs (x : X) : ∃ z ∈ t, dist z x ≤ ε / 4 := by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
    exact ⟨z, hz, by rw [dist_comm]; exact (mem_ball.1 hxz).le⟩
  obtain ⟨z, hz, hd⟩ := hf.exists_mem_dist_le hs y
  exact mem_iUnion₂.2 ⟨z, hz, by rw [mem_ball, dist_comm]; linarith⟩

/-- **Distance zero**: a compact and a complete metric space with Gromov–Hausdorff distance zero are
isometric (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.3.31). -/
theorem nonempty_isometryEquiv_of_correspondenceEGHDist_eq_zero {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompleteSpace Y]
    (h : correspondenceEGHDist X Y = 0) : Nonempty (X ≃ᵢ Y) := by
  have hY : TotallyBounded (univ : Set Y) := by
    refine totallyBounded_univ_of_isApproxIsometry.{u} fun ε hε ↦ ?_
    obtain ⟨f, hf⟩ := exists_isApproxIsometry_of_correspondenceEGHDist_lt (ε := ε / 2)
      (h.trans_lt (by positivity))
    exact ⟨X, inferInstance, f, isCompact_univ.totallyBounded, hf.mono (by linarith)⟩
  have : CompactSpace Y := ⟨isCompact_iff_totallyBounded_isComplete.2 ⟨hY, isComplete_univ⟩⟩
  exact correspondenceEGHDist_eq_zero_iff.1 h

end TopComb.MetricConvergence
