module

public import TopComb.SpacesWithCenters.PathComparison
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Shortcuts at a right-angle branch point

Let `G` be the union of a segment `v + [-a, a'] u` and a segment `v + [0, b] w` in a real inner
product space, for orthogonal unit vectors `u` and `w`. Then `ν_R^ε(G) ≤ 2ε` for all `ε > 0` and
all `R` (`largestShortcut_branchPoint_le`): Example 3.10, first statement, of R. Komendarczyk,
*Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*, arXiv:2612.46767.
-/

@[expose] public section

noncomputable section

open Set Metric TauCeti
open scoped ENNReal RealInnerProductSpace

namespace TopComb.SpacesWithCenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The segment of the points `v + t u` with `t ∈ [a, b]`. -/
def lineSegment (v u : E) (a b : ℝ) : Set E :=
  (fun t : ℝ => v + t • u) '' Icc a b

theorem convex_lineSegment (v u : E) (a b : ℝ) : Convex ℝ (lineSegment v u a b) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ p q hp hq hpq
  refine ⟨p • s + q • t, convex_Icc a b hs ht hp hq hpq, ?_⟩
  simp only [smul_add, smul_smul, add_smul, smul_eq_mul]
  rw [show p • v + (p * s) • u + (q • v + (q * t) • u) =
    (p + q) • v + ((p * s) • u + (q * t) • u) by rw [add_smul]; abel, hpq, one_smul]

/-- A point of the thickening of a segment in direction `u` has a small coordinate in every
direction orthogonal to `u`. -/
theorem abs_inner_lt_of_mem_thickening {v u w z : E} {a b ε : ℝ} (huw : ⟪u, w⟫ = 0)
    (hw : ‖w‖ = 1) (hz : z ∈ thickening ε (lineSegment v u a b)) : |⟪z - v, w⟫| < ε := by
  obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := mem_thickening_iff.1 hz
  have h1 : ⟪z - v, w⟫ = ⟪z - (v + t • u), w⟫ := by
    rw [← sub_sub, inner_sub_left (z - v), real_inner_smul_left, huw, mul_zero, sub_zero]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans_lt ?_
  rwa [hw, mul_one, ← dist_eq_norm]

theorem inner_sub_inner_le_dist {v w x z : E} (hw : ‖w‖ = 1) :
    ⟪x - v, w⟫ - ⟪z - v, w⟫ ≤ dist x z := by
  rw [← inner_sub_left, sub_sub_sub_cancel_right, dist_eq_norm]
  simpa [hw] using real_inner_le_norm (x - z) w

/-- The estimate of Example 3.10 for a point `v + p w` of one segment and a point `v + q u` of the
other one. -/
theorem ofReal_le_lengthEDist_thickening {v u w : E} {a a' b b' p q ε : ℝ} (huw : ⟪u, w⟫ = 0)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hε : 0 < ε) (hp : p ∈ Icc b b') (hq : q ∈ Icc a a') :
    ENNReal.ofReal (|p| + |q|) ≤
      lengthEDist (thickening ε (lineSegment v u a a' ∪ lineSegment v w b b')) (v + p • w)
        (v + q • u) + ENNReal.ofReal (2 * ε) := by
  rw [lengthEDist, ← tsub_le_iff_right]
  refine le_iInf₂ fun γ hγ => ?_
  rw [tsub_le_iff_right]
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
  -- the path meets the intersection of the two thickenings
  have hcov : γ '' Icc 0 1 ⊆
      thickening ε (lineSegment v u a a') ∪ thickening ε (lineSegment v w b b') := by
    rw [← thickening_union]
    exact hγ.2.image_subset
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hz₁, hz₂⟩ := (isPreconnected_Icc.image γ hγ.1.continuousOn) _ _
    isOpen_thickening isOpen_thickening hcov
    ⟨γ 1, mem_image_of_mem γ (right_mem_Icc.2 zero_le_one), by
      rw [hγ.1.target]
      exact self_subset_thickening hε _ (mem_image_of_mem _ hq)⟩
    ⟨γ 0, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), by
      rw [hγ.1.source]
      exact self_subset_thickening hε _ (mem_image_of_mem _ hp)⟩
  have h1 := abs_inner_lt_of_mem_thickening huw hw hz₁
  have h2 := abs_inner_lt_of_mem_thickening hwu hu hz₂
  have key : ∀ {e : E} {r : ℝ}, ‖e‖ = 1 → |⟪γ τ - v, e⟫| < ε →
      |r| ≤ dist (v + r • e) (γ τ) + ε := fun {e r} he hz => by
    have h3 : ⟪v + r • e - v, e⟫ = r := by
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    have h4 := inner_sub_inner_le_dist (v := v) (x := v + r • e) (z := γ τ) he
    have h5 := inner_sub_inner_le_dist (v := v) (x := γ τ) (z := v + r • e) he
    rw [h3] at h4 h5
    rw [dist_comm] at h5
    have := abs_lt.1 hz
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := key (r := p) hw h1
  have h4 := key (r := q) hu h2
  have h5 := LengthStructures.edist_add_edist_le_eVariationOn (γ := γ) hτ
  rw [hγ.1.source, hγ.1.target, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at h5
  calc ENNReal.ofReal (|p| + |q|)
      ≤ ENNReal.ofReal (dist (v + p • w) (γ τ) + dist (γ τ) (v + q • u) + 2 * ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_comm (γ τ)]
        linarith
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr

/-- **Example 3.10 of arXiv:2612.46767, first statement.** Let `G` be the union of the segments
`v + [-a, a'] u` and `v + [0, b] w`, for orthogonal unit vectors `u`, `w` and `a, a', b ≥ 0`. Then
`ν_R^ε(G) ≤ 2ε` for all `ε > 0` and all `R`. -/
theorem largestShortcut_branchPoint_le {v u w : E} {a a' b ε : ℝ} (huw : ⟪u, w⟫ = 0)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hε : 0 < ε) (R : ℝ) :
    largestShortcut ε R (lineSegment v u (-a) a' ∪ lineSegment v w 0 b) ≤
      ENNReal.ofReal (2 * ε) := by
  set G := lineSegment v u (-a) a' ∪ lineSegment v w 0 b with hG
  -- two points of the same segment
  have hsame : ∀ C ⊆ G, Convex ℝ C → ∀ x ∈ C, ∀ y ∈ C, lengthEDist G x y ≤
      lengthEDist (thickening ε G) x y + ENNReal.ofReal (2 * ε) := fun C hC hconv x hx y hy =>
    ((lengthEDist_le_edist_of_segment_subset ((hconv.segment_subset hx hy).trans hC)).trans
      (edist_le_lengthEDist _ x y)).trans le_self_add
  have hv₁ : v ∈ lineSegment v u (-a) a' := ⟨0, ⟨by linarith, ha'⟩, by simp⟩
  have hv₂ : v ∈ lineSegment v w 0 b := ⟨0, ⟨le_rfl, hb⟩, by simp⟩
  -- the length of the path through the branch point
  have hleg : ∀ e : E, ‖e‖ = 1 → ∀ r : ℝ, edist (v + r • e) v = ENNReal.ofReal |r| :=
    fun e he r => by
      rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hdiff : ∀ x ∈ lineSegment v w 0 b, ∀ y ∈ lineSegment v u (-a) a', lengthEDist G x y ≤
      lengthEDist (thickening ε G) x y + ENNReal.ofReal (2 * ε) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    refine le_trans ?_ (ofReal_le_lengthEDist_thickening huw hu hw hε hp hq)
    refine (lengthEDist_triangle _ v _).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← hleg w hw p, ← hleg u hu q,
      edist_comm (v + q • u)]
    refine add_le_add (lengthEDist_le_edist_of_segment_subset ?_)
      (lengthEDist_le_edist_of_segment_subset ?_)
    · exact ((convex_lineSegment v w 0 b).segment_subset (mem_image_of_mem _ hp) hv₂).trans
        subset_union_right
    · exact ((convex_lineSegment v u (-a) a').segment_subset hv₁ (mem_image_of_mem _ hq)).trans
        subset_union_left
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun _ => tsub_le_iff_left.2 ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hsame _ subset_union_left (convex_lineSegment _ _ _ _) x hx y hy
  · rw [lengthEDist_comm, lengthEDist_comm (A := thickening ε G)]
    exact hdiff y hy x hx
  · exact hdiff x hx y hy
  · exact hsame _ subset_union_right (convex_lineSegment _ _ _ _) x hx y hy

end TopComb.SpacesWithCenters
