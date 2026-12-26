module

public import TopComb.GromovHyperbolic.Segments
public import PaperLib.Topology.MetricSpace.GromovHyperbolic

/-!
# Real trees, and the embedding of a `0`-hyperbolic space into a real tree

A **real tree** is a geodesic metric space that is `0`-hyperbolic, that is,
`min (x | y)_p (y | z)_p ≤ (x | z)_p` for the Gromov products of any four points (`IsRealTree`).

Every `0`-hyperbolic (pseudo)metric space `X` has an isometric embedding into a real tree
(`exists_isometry_isRealTree`). For the proof take a base point `o` and glue the intervals
`[0, dist o x]`, for `x ∈ X`, such that those of `x` and `y` agree on `[0, (x | y)_o]`: the distance
of the points `s` and `t` of the intervals of `x` and `y` is `s + t - 2 min (s, t, (x | y)_o)`.

This theorem is due to several authors; see I. Chiswell, *Introduction to Λ-trees* (2001), §2.2, and
A. Dress, *Trees, tight extensions of metric spaces, and the cohomological dimension of certain
groups* (1984).
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

universe u

/-- A **real tree**: a geodesic metric space that satisfies the condition on four points with
`δ = 0`. -/
structure IsRealTree (T : Type*) [MetricSpace T] : Prop where
  /-- Any two points are joined by a shortest path. -/
  isGeodesicSpace : IsGeodesicSpace T
  /-- The condition on four points holds without an error term. -/
  isGromovHyperbolicWith : IsGromovHyperbolicWith 0 T

section Construction

variable {X : Type u} [PseudoMetricSpace X] {o : X}

/-- The disjoint union of the intervals `[0, dist o x]`, `x ∈ X`. -/
structure TreeInterval (o : X) : Type u where
  /-- The upper end of the interval. -/
  tip : X
  /-- The height of the point in the interval. -/
  height : ℝ
  /-- The height is a number between `0` and the distance of `o` and the upper end. -/
  height_mem : height ∈ Icc 0 (dist o tip)

namespace TreeInterval

/-- The height above `o` at which two points of the intervals separate: the minimum of their heights
and the Gromov product of the endpoints of their intervals. -/
noncomputable def meet (p q : TreeInterval o) : ℝ :=
  min (min p.height q.height) (gromovProduct o p.tip q.tip)

theorem meet_comm (p q : TreeInterval o) : meet p q = meet q p := by
  rw [meet, meet, min_comm p.height, gromovProduct_comm]

theorem meet_self (p : TreeInterval o) : meet p p = p.height := by
  rw [meet, min_self, gromovProduct_self]
  exact min_eq_left p.height_mem.2

theorem meet_le_left (p q : TreeInterval o) : meet p q ≤ p.height :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem meet_le_right (p q : TreeInterval o) : meet p q ≤ q.height :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem meet_nonneg (p q : TreeInterval o) : 0 ≤ meet p q :=
  le_min (le_min p.height_mem.1 q.height_mem.1) (gromovProduct_nonneg _ _ _)

theorem min_meet_le (h : IsGromovHyperbolicWith 0 X) (p q r : TreeInterval o) :
    min (meet p q) (meet q r) ≤ meet p r := by
  refine le_min (le_min ?_ ?_) ?_
  · exact (min_le_left _ _).trans (meet_le_left p q)
  · exact (min_le_right _ _).trans (meet_le_right q r)
  · refine le_trans ?_ (h.le_gromovProduct o p.tip q.tip r.tip)
    rw [sub_zero]
    exact min_le_min (min_le_right _ _) (min_le_right _ _)

/-- The pseudometric of the glued intervals. -/
@[implicit_reducible]
noncomputable def pseudoMetricSpace (h : IsGromovHyperbolicWith 0 X) (o : X) :
    PseudoMetricSpace (TreeInterval o) where
  dist p q := p.height + q.height - 2 * meet p q
  dist_self p := by rw [meet_self]; ring
  dist_comm p q := by rw [meet_comm, add_comm]
  dist_triangle p q r := by
    have h1 := min_meet_le h p q r
    rcases min_le_iff.1 h1 with h2 | h2
    · linarith [meet_le_left q r]
    · linarith [meet_le_right p q]

end TreeInterval

end Construction

/-- **Every `0`-hyperbolic space has an isometric embedding into a real tree.** The tree `T` is the
union of the segments from the image of a given point `o` to the images of the points of `X`. -/
theorem exists_isometry_isRealTree {X : Type u} [PseudoMetricSpace X]
    (h : IsGromovHyperbolicWith 0 X) (o : X) :
    ∃ (T : Type u) (_ : MetricSpace T) (f : X → T), IsRealTree T ∧ Isometry f ∧
      ∀ t : T, ∃ (x : X) (S : Set T), IsSegment S (f o) (f x) ∧ t ∈ S := by
  let _ := TreeInterval.pseudoMetricSpace h o
  have hdist (p q : TreeInterval o) :
      dist p q = p.height + q.height - 2 * TreeInterval.meet p q := rfl
  let T := SeparationQuotient (TreeInterval o)
  -- The point at height `s` of the interval of `x`.
  let pt (x : X) (s : ℝ) (hs : s ∈ Icc 0 (dist o x)) : T :=
    SeparationQuotient.mk (⟨x, s, hs⟩ : TreeInterval o)
  have hpt {x y : X} {s t : ℝ} (hs : s ∈ Icc 0 (dist o x)) (ht : t ∈ Icc 0 (dist o y)) :
      dist (pt x s hs) (pt y t ht) = s + t - 2 * min (min s t) (gromovProduct o x y) := by
    change dist (SeparationQuotient.mk _) (SeparationQuotient.mk _) = _
    rw [SeparationQuotient.dist_mk, hdist]
    rfl
  have hsurj (t : T) : ∃ (x : X) (s : ℝ) (hs : s ∈ Icc 0 (dist o x)), pt x s hs = t := by
    obtain ⟨⟨x, s, hs⟩, rfl⟩ := SeparationQuotient.surjective_mk t
    exact ⟨x, s, hs, rfl⟩
  have hline {x : X} {s t : ℝ} (hs : s ∈ Icc 0 (dist o x)) (ht : t ∈ Icc 0 (dist o x)) :
      dist (pt x s hs) (pt x t ht) = |s - t| := by
    rw [hpt, gromovProduct_self, min_eq_left ((min_le_left _ _).trans hs.2)]
    rcases le_total s t with h' | h'
    · rw [min_eq_left h', abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h', abs_of_nonneg (by linarith)]
      ring
  -- The part `[s, t]` of the interval of `x` is a segment.
  have hseg {x : X} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ dist o x) :
      IsSegment (range fun r : Icc s t ↦ pt x r ⟨hs.trans r.2.1, r.2.2.trans ht⟩)
        (pt x s ⟨hs, hst.trans ht⟩) (pt x t ⟨hs.trans hst, ht⟩) := by
    have hr (r : Icc s t) : |s - r| = r - s := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 r.2.1)]
    refine isSegment_iff.2 ⟨?_, ?_, ⟨⟨s, le_rfl, hst⟩, rfl⟩, ⟨⟨t, hst, le_rfl⟩, rfl⟩, ?_⟩
    · rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩
      simp only [hline, hr]
      congr 1
      ring
    · rintro _ ⟨r, rfl⟩
      simp only [hline, hr]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      linarith [r.2.2]
    · rintro r ⟨h0, h1⟩
      rw [hline, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)] at h1
      have hmem : s + r ∈ Icc s t := ⟨by linarith, by linarith⟩
      refine ⟨_, ⟨⟨s + r, hmem⟩, rfl⟩, ?_⟩
      rw [hline, hr ⟨s + r, hmem⟩]
      ring
  have hroot {x : X} (h0 : (0 : ℝ) ∈ Icc 0 (dist o x)) :
      pt x 0 h0 = pt o 0 ⟨le_rfl, dist_nonneg⟩ := by
    rw [← dist_eq_zero, hpt]
    simp
  refine ⟨T, inferInstance, fun x ↦ pt x (dist o x) ⟨dist_nonneg, le_rfl⟩, ⟨⟨fun t t' ↦ ?_⟩, ?_⟩,
    Isometry.of_dist_eq fun x y ↦ ?_, fun t ↦ ?_⟩
  · -- Go down from `t` to the height where the intervals separate, and up to `t'`.
    obtain ⟨x, s, hs, rfl⟩ := hsurj t
    obtain ⟨y, r, hr, rfl⟩ := hsurj t'
    set m := min (min s r) (gromovProduct o x y) with hm
    have hms : m ≤ s := (min_le_left _ _).trans (min_le_left _ _)
    have hmr : m ≤ r := (min_le_left _ _).trans (min_le_right _ _)
    have hm0 : 0 ≤ m := le_min (le_min hs.1 hr.1) (gromovProduct_nonneg _ _ _)
    have h1 := (hseg hm0 hms hs.2).symm
    have h2 := hseg hm0 hmr hr.2
    have heq : pt x m ⟨hm0, hms.trans hs.2⟩ = pt y m ⟨hm0, hmr.trans hr.2⟩ := by
      rw [← dist_eq_zero, hpt, min_self, min_eq_left (min_le_right _ _)]
      ring
    rw [heq] at h1
    obtain ⟨γ, hγ, -⟩ := h1.union h2 (by
      rw [← heq, hline, heq, hline, hpt, ← hm, abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      ring)
    exact ⟨γ, hγ⟩
  · rw [← mul_zero (2 : ℝ)]
    refine IsGromovHyperbolicWith.of_basepoint le_rfl (pt o 0 ⟨le_rfl, dist_nonneg⟩)
      fun t₁ t₂ t₃ ↦ ?_
    have hgp {x y : X} {s t : ℝ} (hs : s ∈ Icc 0 (dist o x)) (ht : t ∈ Icc 0 (dist o y)) :
        gromovProduct (pt o 0 ⟨le_rfl, dist_nonneg⟩) (pt x s hs) (pt y t ht) =
          min (min s t) (gromovProduct o x y) := by
      rw [gromovProduct_eq, hpt, hpt, hpt, gromovProduct_self_left, gromovProduct_self_left,
        min_eq_left hs.1, min_eq_left ht.1, min_self]
      ring
    obtain ⟨x, s, hs, rfl⟩ := hsurj t₁
    obtain ⟨y, r, hr, rfl⟩ := hsurj t₂
    obtain ⟨z, t, ht, rfl⟩ := hsurj t₃
    rw [hgp, hgp, hgp, sub_zero]
    exact TreeInterval.min_meet_le h ⟨x, s, hs⟩ ⟨y, r, hr⟩ ⟨z, t, ht⟩
  · rw [hpt, min_eq_right (le_min (gromovProduct_le_dist_left _ _ _)
      (gromovProduct_le_dist_right _ _ _)), gromovProduct_eq]
    ring
  · obtain ⟨x, s, hs, rfl⟩ := hsurj t
    refine ⟨x, range fun r : Icc (0 : ℝ) (dist o x) ↦ pt x r r.2, ?_, ⟨⟨s, hs⟩, rfl⟩⟩
    convert hseg le_rfl dist_nonneg le_rfl using 1
    rw [hroot]
    exact (by rw [← dist_eq_zero, hline]; simp :
      pt o (dist o o) ⟨dist_nonneg, le_rfl⟩ = pt o 0 ⟨le_rfl, dist_nonneg⟩)

end TopComb.GromovHyperbolic
