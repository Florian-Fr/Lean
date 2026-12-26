module

public import TauCeti.Topology.MetricSpace.Length
public import Mathlib.Topology.MetricSpace.GromovProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Segments: the images of shortest paths

A subset `S` of a (pseudo)metric space is a *segment* from `a` to `b` if it is the image of a
shortest path from `a` to `b` (`IsSegment S a b`). A shortest path is a geodesic segment in the
sense of `TauCeti.IsGeodesicSegment`. This is the set `[ab]` in statements on geodesic triangles. In
a space that is not uniquely geodesic there may be many segments from `a` to `b`.

## Main results

* `IsSegment.dist_add_dist`, `IsSegment.dist_eq`, `IsSegment.exists_dist_eq`: a segment is isometric
  to an interval by the distance from `a`.
* `IsSegment.gromovProduct_le_dist`: the Gromov product of `a` and `b` at `p` is at most the
  distance from `p` to a point of a segment from `a` to `b`.
* `isSegment_iff`: in a metric space, `S` is a segment if and only if the distance from `a` is an
  isometry of `S` onto `[0, dist a b]`; `IsSegment.union`: the union of two segments.
* `IsSegment.exists_subsegments`: a point of a segment cuts it into two segments.
-/

@[expose] public section

open Set Metric TauCeti

namespace TopComb.GromovHyperbolic

variable {X : Type*} [PseudoMetricSpace X] {S T : Set X} {a b c p q : X}

/-- The set `S` is a **segment** from `a` to `b`: the image of a shortest path from `a` to `b`. -/
def IsSegment (S : Set X) (a b : X) : Prop :=
  ∃ γ : ℝ → X, IsGeodesicSegment γ a b ∧ γ '' Icc 0 1 = S

theorem _root_.TauCeti.IsGeodesicSegment.isSegment {γ : ℝ → X} (h : IsGeodesicSegment γ a b) :
    IsSegment (γ '' Icc 0 1) a b := ⟨γ, h, rfl⟩

variable (a b) in
/-- In a geodesic space any two points are joined by a segment. -/
theorem exists_isSegment [IsGeodesicSpace X] : ∃ S : Set X, IsSegment S a b :=
  let ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  ⟨_, γ, hγ, rfl⟩

/-- The segment from a point to itself. -/
theorem isSegment_singleton (a : X) : IsSegment {a} a a :=
  ⟨fun _ ↦ a, isGeodesicSegment_const a, by simp⟩

namespace IsSegment

theorem symm (h : IsSegment S a b) : IsSegment S b a := by
  obtain ⟨γ, hγ, rfl⟩ := h
  refine ⟨_, hγ.reverse, ?_⟩
  ext x
  constructor <;> rintro ⟨t, ht, rfl⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

theorem left_mem (h : IsSegment S a b) : a ∈ S := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨0, left_mem_Icc.2 zero_le_one, hγ.source⟩

theorem right_mem (h : IsSegment S a b) : b ∈ S := h.symm.left_mem

theorem nonempty (h : IsSegment S a b) : S.Nonempty := ⟨a, h.left_mem⟩

/-- A segment is compact. -/
theorem isCompact (h : IsSegment S a b) : IsCompact S := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn hγ.continuousOn

/-- A segment is connected. -/
theorem isPreconnected (h : IsSegment S a b) : IsPreconnected S := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact isPreconnected_Icc.image _ hγ.continuousOn

/-- A point of a segment lies between its endpoints. -/
theorem dist_add_dist (h : IsSegment S a b) (hp : p ∈ S) : dist a p + dist p b = dist a b := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hp
  rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
  ring

/-- Two points of a segment have distance `|dist a p - dist a q|`. -/
theorem dist_eq (h : IsSegment S a b) (hp : p ∈ S) (hq : q ∈ S) :
    dist p q = |dist a p - dist a q| := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨s, hs, rfl⟩ := hq
  rw [hγ.dist_source_apply ht, hγ.dist_source_apply hs, hγ.dist_eq t ht s hs, ← sub_mul, abs_mul,
    abs_of_nonneg dist_nonneg]

/-- A segment contains a point at every distance `r ≤ dist a b` from `a`. -/
theorem exists_dist_eq (h : IsSegment S a b) {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ dist a b) :
    ∃ p ∈ S, dist a p = r ∧ dist p b = dist a b - r := by
  suffices ∃ p ∈ S, dist a p = r by
    obtain ⟨p, hp, hpr⟩ := this
    exact ⟨p, hp, hpr, by linarith [h.dist_add_dist hp]⟩
  obtain ⟨γ, hγ, rfl⟩ := h
  rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with hd | hd
  · exact ⟨a, ⟨0, left_mem_Icc.2 zero_le_one, hγ.source⟩, by rw [dist_self]; linarith⟩
  have ht : r / dist a b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hd).2 hr⟩
  exact ⟨_, ⟨_, ht, rfl⟩, by rw [hγ.dist_source_apply ht, div_mul_cancel₀ _ hd.ne']⟩

/-- The Gromov product of `a` and `b` at a point of a segment from `a` to `b` is zero. -/
theorem gromovProduct_eq_zero (h : IsSegment S a b) (hp : p ∈ S) : gromovProduct p a b = 0 := by
  rw [gromovProduct_eq, dist_comm p a, h.dist_add_dist hp, sub_self, zero_div]

/-- **The Gromov product is at most the distance to a segment**: the left inequality of (8.4) in
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001). -/
theorem gromovProduct_le_dist (h : IsSegment S a b) (hq : q ∈ S) (p : X) :
    gromovProduct p a b ≤ dist p q := by
  rw [gromovProduct_eq]
  have h1 := h.dist_add_dist hq
  have h2 := dist_triangle_right p a q
  have h3 := dist_triangle p q b
  linarith

theorem gromovProduct_le_infDist (h : IsSegment S a b) (p : X) :
    gromovProduct p a b ≤ infDist p S :=
  (le_infDist h.nonempty).2 fun _ hq ↦ h.gromovProduct_le_dist hq p

/-- The image of a segment under an isometry is a segment. -/
theorem image {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (h : IsSegment S a b) : IsSegment (f '' S) (f a) (f b) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨_, hγ.comp_isometry hf, image_comp _ _ _⟩

/-- A point of a segment cuts it into two segments. -/
theorem exists_subsegments (h : IsSegment S a b) (hp : p ∈ S) :
    ∃ S₁ S₂ : Set X, IsSegment S₁ a p ∧ IsSegment S₂ p b ∧ S₁ ∪ S₂ = S := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hp
  have h1 := hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) ht
  have h2 := hγ.comp_lineMap ht (right_mem_Icc.2 zero_le_one)
  rw [hγ.source] at h1
  rw [hγ.target] at h2
  refine ⟨_, _, h1.isSegment, h2.isSegment, ?_⟩
  have key {u v : ℝ} (huv : u ≤ v) :
      (fun s : ℝ ↦ γ (AffineMap.lineMap u v s)) '' Icc 0 1 = γ '' Icc u v := by
    rw [← segment_eq_Icc huv, segment_eq_image_lineMap, image_image]
  rw [key ht.1, key ht.2, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]

end IsSegment

/-! ### Segments in metric spaces -/

section MetricSpace

variable {X : Type*} [MetricSpace X] {S T : Set X} {a b w : X}

/-- In a metric space a set is a segment from `a` to `b` if and only if the distance from `a` is an
isometry from the set onto the interval `[0, dist a b]`. -/
theorem isSegment_iff : IsSegment S a b ↔
    (∀ p ∈ S, ∀ q ∈ S, dist p q = |dist a p - dist a q|) ∧
      (∀ p ∈ S, dist a p ≤ dist a b) ∧ a ∈ S ∧ b ∈ S ∧
      ∀ r ∈ Icc 0 (dist a b), ∃ p ∈ S, dist a p = r := by
  refine ⟨fun h ↦ ⟨fun p hp q hq ↦ h.dist_eq hp hq, fun p hp ↦ ?_, h.left_mem, h.right_mem,
    fun r hr ↦ ?_⟩, fun ⟨h1, h2, ha, hb, h3⟩ ↦ ?_⟩
  · linarith [h.dist_add_dist hp, dist_nonneg (x := p) (y := b)]
  · obtain ⟨p, hp, h', -⟩ := h.exists_dist_eq hr.1 hr.2
    exact ⟨p, hp, h'⟩
  · have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * dist a b ∈ Icc 0 (dist a b) :=
      ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩
    have hinj {p q : X} (hp : p ∈ S) (hq : q ∈ S) (h : dist a p = dist a q) : p = q := by
      rw [← dist_eq_zero, h1 p hp q hq, h, sub_self, abs_zero]
    have : Nonempty X := ⟨a⟩
    choose! f hfS hf using h3
    refine ⟨fun t ↦ f (t * dist a b), ⟨?_, ?_, fun s hs t ht ↦ ?_⟩, ?_⟩
    · refine hinj (hfS _ (hI (left_mem_Icc.2 zero_le_one))) ha ?_
      rw [hf _ (hI (left_mem_Icc.2 zero_le_one)), zero_mul, dist_self]
    · refine hinj (hfS _ (hI (right_mem_Icc.2 zero_le_one))) hb ?_
      rw [hf _ (hI (right_mem_Icc.2 zero_le_one)), one_mul]
    · rw [h1 _ (hfS _ (hI hs)) _ (hfS _ (hI ht)), hf _ (hI hs), hf _ (hI ht), ← sub_mul, abs_mul,
        abs_of_nonneg dist_nonneg]
    · refine Subset.antisymm (image_subset_iff.2 fun t ht ↦ hfS _ (hI ht)) fun p hp ↦ ?_
      rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with hd | hd
      · refine ⟨0, left_mem_Icc.2 zero_le_one, hinj (hfS _ (hI (left_mem_Icc.2 zero_le_one))) hp ?_⟩
        rw [hf _ (hI (left_mem_Icc.2 zero_le_one)), zero_mul]
        exact le_antisymm dist_nonneg (hd ▸ h2 p hp)
      · have ht : dist a p / dist a b ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hd).2 (h2 p hp)⟩
        refine ⟨_, ht, hinj (hfS _ (hI ht)) hp ?_⟩
        rw [hf _ (hI ht), div_mul_cancel₀ _ hd.ne']

/-- Two segments from `a` to `w` and from `w` to `b` form a segment if `w` lies between `a` and
`b`. -/
theorem IsSegment.union (hS : IsSegment S a w) (hT : IsSegment T w b)
    (h : dist a w + dist w b = dist a b) : IsSegment (S ∪ T) a b := by
  have hT' {q : X} (hq : q ∈ T) : dist a q = dist a w + dist w q := by
    linarith [hT.dist_add_dist hq, dist_triangle a w q, dist_triangle a q b]
  have hS' {p : X} (hp : p ∈ S) : dist a p ≤ dist a w := by
    linarith [hS.dist_add_dist hp, dist_nonneg (x := p) (y := w)]
  have key {p q : X} (hp : p ∈ S) (hq : q ∈ T) : dist p q = |dist a p - dist a q| := by
    rw [hT' hq, abs_sub_comm, abs_of_nonneg (by linarith [hS' hp, dist_nonneg (x := w) (y := q)])]
    linarith [hS.dist_add_dist hp, hT.dist_add_dist hq, dist_triangle p w q, dist_triangle p q b,
      dist_triangle a p b]
  refine isSegment_iff.2 ⟨?_, ?_, Or.inl hS.left_mem, Or.inr hT.right_mem, fun r hr ↦ ?_⟩
  · rintro p (hp | hp) q (hq | hq)
    · exact hS.dist_eq hp hq
    · exact key hp hq
    · rw [dist_comm, abs_sub_comm, key hq hp]
    · rw [hT.dist_eq hp hq, hT' hp, hT' hq]
      congr 1
      ring
  · rintro p (hp | hp)
    · linarith [hS' hp, dist_nonneg (x := w) (y := b)]
    · linarith [hT' hp, hT.dist_add_dist hp, dist_nonneg (x := p) (y := b)]
  · rcases le_total r (dist a w) with h' | h'
    · obtain ⟨p, hp, hpr, -⟩ := hS.exists_dist_eq hr.1 h'
      exact ⟨p, Or.inl hp, hpr⟩
    · obtain ⟨p, hp, hpr, -⟩ := hT.exists_dist_eq (r := r - dist a w) (by linarith)
        (by linarith [hr.2])
      exact ⟨p, Or.inr hp, by rw [hT' hp, hpr]; ring⟩

/-- The points of a segment at distance at most `dist a w` from `a`, where `w` is a point of the
segment, form a segment. -/
theorem IsSegment.sep_le (h : IsSegment S a b) (hw : w ∈ S) :
    IsSegment {p ∈ S | dist a p ≤ dist a w} a w := by
  refine isSegment_iff.2 ⟨fun p hp q hq ↦ h.dist_eq hp.1 hq.1, fun p hp ↦ hp.2,
    ⟨h.left_mem, by simp⟩, ⟨hw, le_rfl⟩, fun r hr ↦ ?_⟩
  obtain ⟨p, hp, hpr, -⟩ := h.exists_dist_eq hr.1
    (hr.2.trans (by linarith [h.dist_add_dist hw, dist_nonneg (x := w) (y := b)]))
  exact ⟨p, ⟨hp, hpr.trans_le hr.2⟩, hpr⟩

end MetricSpace

end TopComb.GromovHyperbolic
