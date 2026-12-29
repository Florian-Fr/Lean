module

public import TopComb.DissectedWheel.Hull

/-!
# The common quadrilateral of a diagonally dissected wheel

Each of the four walls supports the convex hull of all four vertices.
At the midpoint of the diagonal all four inequalities are strict.
-/

@[expose] public section
noncomputable section

open Topology MeasureTheory Set TopComb.NestedPartitions

namespace TopComb.DissectedWheel

variable {t d w a h s : ℝ}

/-- The two supporting half-planes at one tip. -/
def wedge (t d w a h : ℝ) := {p | wall t d w a h 1 p ≤ 0 ∧ wall t d w a h (-1) p ≤ 0}

theorem core_wedge : core t d w a h ⊆ wedge t d w a h := fun _ hp => hp.2

theorem wedge_convex (t d w a h : ℝ) : Convex ℝ (wedge t d w a h) :=
  (convex_wall ..).inter (convex_wall ..)

theorem hub_interior (hw : 0 < w) (hh : 0 < h) : hub t ∈ interior (wedge t d w a h) := by
  have H (s : ℝ) : {p | wall t d w a h s p ≤ 0} ∈ nhds (hub t) := by
    have c : Continuous (wall t d w a h s) := by unfold wall q y; fun_prop
    have e : wall t d w a h s (hub t) < 0 := by
      simpa [wall,hub,q,y] using mul_pos hw hh
    exact c.continuousAt.eventually (ge_mem_nhds e)
  exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (H 1) (H (-1)))

variable {b k : ℝ}

theorem tip_wedge (hh : 0 < h) (ha : |a*h| < w) (hb : |b*k| < w)
    (hk : 0 < k) (hd : d*d = 1) : tip t (-d) b k ∈ wedge t d w a h := by
  have he : y t d (tip t (-d) b k) = -k := by
    simp [tip,y,← mul_assoc,hd]
  obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  simp only [wedge,mem_ofPred_eq,wall,q,he]
  change w * (-k-h) + h * 1 * (b*k - a * -k) ≤ 0 ∧
    w * (-k-h) + h * -1 * (b*k - a * -k) ≤ 0
  constructor
  · linarith [mul_lt_mul_of_pos_right ha₂ hk, mul_lt_mul_of_pos_left hb₂ hh]
  · linarith [mul_lt_mul_of_pos_right ha₁ hk, mul_lt_mul_of_pos_left hb₁ hh]

theorem opposite_subset (hw : 0 < w) (hh : 0 < h) (ha : |a*h| < w)
    (hk : 0 < k) (hb : |b*k| < w) (hd : d*d = 1) :
    vertices t (-d) w b k ⊆ wedge t d w a h := by
  have hs : vertices t d w a h ⊆ wedge t d w a h :=
    (vertices_subset hd hw hh).trans core_wedge
  simp only [vertices,insert_subset_iff,singleton_subset_iff] at hs ⊢
  exact ⟨hs.1,hs.2.1,tip_wedge hh ha hb hk hd⟩

theorem quadrilateral (hw : 0 < w) (hh : 0 < h) (ha : |a*h| < w)
    (hk : 0 < k) (hb : |b*k| < w) :
    core t 1 w a h ∪ core t (-1) w b k =
      convexHull ℝ (vertices t 1 w a h ∪ vertices t (-1) w b k) ∧
    hub t ∈ interior (core t 1 w a h ∪ core t (-1) w b k) := by
  have hd : (-1:ℝ)*(-1) = 1 := by norm_num
  have hu : convexHull ℝ (vertices t 1 w a h ∪ vertices t (-1) w b k) ⊆
      wedge t 1 w a h ∩ wedge t (-1) w b k := by
    apply convexHull_min _ ((wedge_convex ..).inter (wedge_convex ..))
    refine union_subset (subset_inter ((vertices_subset (one_mul _) hw hh).trans core_wedge) ?_)
      (subset_inter (opposite_subset hw hh ha hk hb (one_mul _))
        ((vertices_subset hd hw hk).trans core_wedge))
    simpa using opposite_subset (t := t) hw hk hb hh ha hd
  have he : wedge t 1 w a h ∩ wedge t (-1) w b k ⊆
      core t 1 w a h ∪ core t (-1) w b k := by
    rintro p ⟨h₁,h₂⟩
    rcases le_total t (p 1) with hp | hp
    · exact .inl ⟨by simpa [y] using hp,h₁⟩
    · exact .inr ⟨by simpa [y] using hp,h₂⟩
  refine ⟨Subset.antisymm ?_ (hu.trans he), interior_mono he ?_⟩
  · rw [core_hull (one_mul _) hw hh, core_hull hd hw hk]
    exact union_subset (convexHull_mono subset_union_left) (convexHull_mono subset_union_right)
  · rw [interior_inter]
    exact ⟨hub_interior hw hh, hub_interior hw hk⟩

end TopComb.DissectedWheel
