module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TopComb.AlexandrovSpaces.Nonbranching
import Mathlib.Tactic.Linarith

/-!
# Spaces with a one-dimensional point

Let `X` be a geodesic space of curvature bounded below, in the local sense. If a small ball about a
point `c` consists of two shortest paths that start at `c` in opposite directions, then `X` is
one-dimensional: it is isometric to an interval of the line or to a circle
(`exists_isometry_or_addCircle`). The reason is that shortest paths do not branch
(`dist_eq_sub_of_common_start`), so every point of `X` lies on a continuation of one of the two
paths.

This is the part of the proof of Theorem 10.4.1 in D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, in which the exceptional one-dimensional spaces occur. The interval may be
open, half-open or closed; it is closed if `X` is complete.
-/

public section

open Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Globalization

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {κ : ℝ}

variable (κ) in
/-- **Shortest paths do not branch**, in terms of distances: if two shortest paths from `c` begin
with a common segment `[c, e]`, then one is a part of the other. -/
theorem dist_eq_sub_of_common_start [CurvatureGE κ X] {c e x y : X} (he : 0 < dist c e)
    (hx : dist c e + dist e x = dist c x) (hy : dist c e + dist e y = dist c y)
    (hxy : dist c x ≤ dist c y) : dist x y = dist c y - dist c x := by
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment c e
  obtain ⟨g₁, hg₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment e x
  obtain ⟨g₂, hg₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment e y
  obtain ⟨γ, γ1, γ0, γe, -⟩ := exists_isShortestOn hg
  obtain ⟨σ, σ1, σ0, σx, -⟩ := exists_isShortestOn hg₁
  obtain ⟨τ, τ1, τ0, τy, -⟩ := exists_isShortestOn hg₂
  have H1 := γ1.append dist_nonneg dist_nonneg σ1 (γe.trans σ0.symm) (by rw [γ0, σx, hx])
  have H2 := γ1.append dist_nonneg dist_nonneg τ1 (γe.trans τ0.symm) (by rw [γ0, τy, hy])
  rw [hx] at H1
  rw [hy] at H2
  set α : ℝ → X := fun t => if t ≤ dist c e then γ t else σ (t - dist c e)
  set β : ℝ → X := fun t => if t ≤ dist c e then γ t else τ (t - dist c e)
  have hle : dist c e ≤ dist c x := by linarith [dist_nonneg (x := e) (y := x)]
  have αx : α (dist c x) = x := by
    simp only [α]
    split_ifs with h
    · have h1 : dist e x = 0 := le_antisymm (by linarith) dist_nonneg
      rw [← dist_eq_zero.1 h1, γe]
    · rw [show dist c x - dist c e = dist e x by linarith, σx]
  have βy : β (dist c y) = y := by
    simp only [β]
    split_ifs with h
    · have h1 : dist e y = 0 := le_antisymm (by linarith) dist_nonneg
      rw [← dist_eq_zero.1 h1, γe]
    · rw [show dist c y - dist c e = dist e y by linarith, τy]
  have h1 := eqOn_of_eqOn_Icc (κ := κ) ordConnected_Icc H1.isLocalGeodesicOn
    (H2.mono (Icc_subset_Icc_right hxy)).isLocalGeodesicOn he ⟨le_rfl, dist_nonneg⟩
    ⟨he.le, hle⟩ (fun t ht => (ite_eq_left ht.2).trans (ite_eq_left ht.2).symm)
    (show dist c x ∈ Icc 0 (dist c x) from ⟨dist_nonneg, le_rfl⟩)
  rw [αx] at h1
  conv_lhs => rw [h1, ← βy]
  rw [H2 _ ⟨dist_nonneg, hxy⟩ _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hxy)]

section Classification

variable {c e e' x y w : X} {l : ℝ}

/-- The points on the continuations of the segment `[c, e]` of length `l` from `c`, and on the
segment. -/
private def side (c e : X) (l : ℝ) : Set X := {x | dist x e = |dist c x - l|}

omit [IsGeodesicSpace X] in
private theorem isClosed_side : IsClosed (side c e l) :=
  isClosed_eq (continuous_id.dist continuous_const)
    ((continuous_const.dist continuous_id).sub continuous_const).abs

omit [IsGeodesicSpace X] in
private theorem self_mem_side (hl : 0 ≤ l) (he : dist c e = l) : c ∈ side c e l := by
  rw [side, mem_ofPred_eq, dist_self, zero_sub, abs_neg, abs_of_nonneg hl, he]

private theorem mem_or_mem_side (hl : 0 < l)
    (H : ∀ x, dist c x ≤ l → dist x e = l - dist c x ∨ dist x e' = l - dist c x) (x : X) :
    x ∈ side c e l ∨ x ∈ side c e' l := by
  simp only [side, mem_ofPred_eq]
  rcases le_total (dist c x) l with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact H x h
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment c x
  obtain ⟨γ, γ1, γ0, γx, -⟩ := exists_isShortestOn hg
  have h1 : dist c (γ l) = l := by rw [← γ0]; exact γ1.dist_zero ⟨hl.le, h⟩
  have h2 : dist x (γ l) = |dist c x - l| := by
    conv_lhs => rw [← γx]
    exact γ1 _ ⟨dist_nonneg, le_rfl⟩ _ ⟨hl.le, h⟩
  refine (H _ h1.le).imp (fun h3 => ?_) (fun h3 => ?_) <;>
  · rw [h1, sub_self, dist_eq_zero] at h3
    rw [← h3, h2]

variable (κ) in
private theorem dist_side [CurvatureGE κ X] (hl : 0 < l) (he : dist c e = l) (he' : dist c e' = l)
    (hee : dist e e' = 2 * l) (hx : x ∈ side c e l) (hy : y ∈ side c e l) :
    dist x y = |dist c x - dist c y| := by
  wlog hxy : dist c x ≤ dist c y generalizing x y
  · rw [dist_comm, abs_sub_comm]; exact this hy hx (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  rw [side, mem_ofPred_eq] at hx hy
  rcases le_total l (dist c x) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at hx
    rw [abs_of_nonneg (sub_nonneg.2 (h.trans hxy))] at hy
    exact dist_eq_sub_of_common_start κ (e := e) (by rwa [he]) (by rw [he, dist_comm e, hx]; ring)
      (by rw [he, dist_comm e, hy]; ring) hxy
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hx
  rcases le_total l (dist c y) with h' | h'
  · rw [abs_of_nonneg (sub_nonneg.2 h')] at hy
    refine le_antisymm ?_ ?_
    · linarith [dist_triangle_right x y e]
    · linarith [dist_triangle c x y]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h')] at hy
    have key {z : X} (h1 : dist z e = l - dist c z) : dist e' c + dist c z = dist e' z := by
      refine le_antisymm ?_ (dist_triangle _ _ _)
      rw [dist_comm e' c, he']
      linarith [dist_triangle_left e e' z, dist_comm z e']
    have h3 := key hx
    have h4 := key hy
    rw [dist_comm e' c, he'] at h3 h4
    rw [dist_eq_sub_of_common_start κ (c := e') (e := c) (by rwa [dist_comm, he'])
      (by rw [dist_comm e' c, he', h3]) (by rw [dist_comm e' c, he', h4]) (by linarith)]
    linarith

private theorem exists_mem_side (hl : 0 < l) (he : dist c e = l) (hx : x ∈ side c e l) {t : ℝ}
    (ht : 0 ≤ t) (htx : t ≤ dist c x) : ∃ z ∈ side c e l, dist c z = t := by
  have aux {u : X} (hu : dist c e + dist e u = dist c u) (ht' : t ≤ dist c u) :
      ∃ z ∈ side c e l, dist c z = t := by
    obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment c e
    obtain ⟨g₁, hg₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment e u
    obtain ⟨σ, s1, s0, sc, su⟩ := exists_isShortestOn_through hg hg₁ hu
    have e0 : (0 : ℝ) ∈ Icc (-dist c e) (dist e u) := ⟨by linarith, dist_nonneg⟩
    have et : t - dist c e ∈ Icc (-dist c e) (dist e u) := ⟨by linarith, by linarith⟩
    have h1 : dist c (σ (t - dist c e)) = t := by
      have := s1 _ ⟨le_rfl, by linarith [e0.2]⟩ _ et
      rw [sc, abs_sub_comm, abs_of_nonneg (by linarith)] at this
      linarith
    refine ⟨_, ?_, h1⟩
    have h2 := s1 _ et _ e0
    rw [s0, sub_zero] at h2
    rw [side, mem_ofPred_eq, h1, h2, he]
  rcases le_total (dist c x) l with h | h
  · exact aux (u := e) (by simp) (htx.trans (h.trans he.ge))
  · refine aux (u := x) ?_ htx
    rw [side, mem_ofPred_eq, abs_of_nonneg (sub_nonneg.2 h)] at hx
    rw [he, dist_comm e x, hx]; ring

variable (κ) in
/-- A point different from `c` on both sides is a farthest point from `c`. -/
private theorem dist_le_of_mem_both [CurvatureGE κ X] (hl : 0 < l) (he : dist c e = l)
    (he' : dist c e' = l) (hee : dist e e' = 2 * l) (hw : w ∈ side c e l) (hw' : w ∈ side c e' l)
    (hwc : w ≠ c) (hx : x ∈ side c e l) : dist c x ≤ dist c w := by
  by_contra! hlt
  have h1 := dist_side κ hl he he' hee hw hx
  have hwx := dist_comm x w
  rw [abs_sub_comm, abs_of_pos (by linarith)] at h1
  have hw0 : 0 < dist c w := dist_pos.2 hwc.symm
  rw [side, mem_ofPred_eq] at hw hw'
  have h2 : l ≤ dist c w := by
    by_contra! h
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hw hw'
    linarith [dist_triangle_left e e' w]
  rw [abs_of_nonneg (by linarith)] at hw hw'
  -- the shortest path from `x` through `w` could be continued to `e` and to `e'`
  have aux {u : X} (hu : dist c u = l) (h3 : dist w u = dist c w - l) :
      dist x w + dist w u = dist x u ∧ dist x u = dist c x - l := by
    have h4 : dist x w + dist w u ≤ dist x u := by
      rw [hwx, h1, h3]
      linarith [dist_triangle_right c x u]
    have h5 := h4.antisymm (dist_triangle x w u)
    exact ⟨h5, by rw [← h5, hwx, h1, h3]; ring⟩
  obtain ⟨a1, a2⟩ := aux he hw
  obtain ⟨a3, a4⟩ := aux he' hw'
  have := dist_eq_sub_of_common_start κ (by rw [hwx, h1]; linarith) a1 a3 (by rw [a2, a4])
  rw [a2, a4, hee] at this
  linarith

/-- A point between a point of one side and a point of the other. -/
private theorem exists_mem_both (hc : ∀ x, x ∈ side c e l ∨ x ∈ side c e' l)
    (hx : x ∈ side c e l) (hy : y ∈ side c e' l) :
    ∃ w ∈ side c e l ∩ side c e' l, dist x w + dist w y = dist x y := by
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK : IsPreconnected (g '' Icc 0 1) := isPreconnected_Icc.image g hg.continuousOn
  obtain ⟨w, ⟨t, ht, rfl⟩, hw⟩ := isPreconnected_closed_iff.1 hK _ _ isClosed_side isClosed_side
    (fun z _ => hc z) ⟨x, ⟨0, h0, hg.source⟩, hx⟩ ⟨y, ⟨1, h1, hg.target⟩, hy⟩
  exact ⟨_, hw, hg.dist_add_dist ht⟩

open Classical in
/-- The coordinate on `X`: the distance from `c` with a sign. -/
private noncomputable def coord (c e : X) (l : ℝ) (x : X) : ℝ :=
  if x ∈ side c e l then dist c x else -dist c x

variable (κ) in
/-- **A space with a one-dimensional point.** Let `X` be a geodesic space of curvature at least `κ`
(in the local sense, for some `κ`), and let `c`, `e`, `e'` be points such that `c` is the midpoint
of `e` and `e'`, at distance `l > 0` from both. If every point of the ball of radius `l` about `c`
lies on a segment `[c, e]` or on a segment `[c, e']`, then `X` is isometric to an interval of the
line, or to a circle. -/
theorem exists_isometry_or_addCircle [CurvatureGE κ X] (hl : 0 < l) (he : dist c e = l)
    (he' : dist c e' = l) (hee : dist e e' = 2 * l)
    (H : ∀ x, dist c x ≤ l → dist x e = l - dist c x ∨ dist x e' = l - dist c x) :
    (∃ f : X → ℝ, Isometry f ∧ (range f).OrdConnected) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ) := by
  have hc := mem_or_mem_side hl H
  have hc' (x : X) (hx : x ∉ side c e l) : x ∈ side c e' l := (hc x).resolve_left hx
  have hee' : dist e' e = 2 * l := by rwa [dist_comm]
  have D1 {x y : X} := dist_side (x := x) (y := y) κ hl he he' hee
  have D2 {x y : X} := dist_side (x := x) (y := y) κ hl he' he hee'
  by_cases hw : ∃ w ∈ side c e l ∩ side c e' l, w ≠ c
  · -- the two sides meet again: a circle
    right
    obtain ⟨w, ⟨hw, hw'⟩, hwc⟩ := hw
    set r := dist c w
    have hr : 0 < r := dist_pos.2 hwc.symm
    have M (x : X) : dist c x ≤ r := (hc x).elim
      (dist_le_of_mem_both κ hl he he' hee hw hw' hwc)
      (dist_le_of_mem_both κ hl he' he hee' hw' hw hwc)
    have huniq {v : X} (hv : v ∈ side c e l) (hv' : v ∈ side c e' l) (hvc : v ≠ c) : v = w := by
      have h1 := dist_le_of_mem_both κ hl he he' hee hv hv' hvc hw
      have h2 : dist c v = dist c w := le_antisymm (M v) h1
      rw [← dist_eq_zero, D1 hv hw, h2, sub_self, abs_zero]
    refine ⟨2 * r, by positivity, ?_⟩
    have hr2 : (2 * r : ℝ) ≠ 0 := by positivity
    have norm_le {t : ℝ} (ht : |t| ≤ r) : ‖(t : AddCircle (2 * r))‖ = |t| :=
      (AddCircle.norm_coe_eq_abs_iff _ hr2).2 (by
        rwa [abs_of_pos (by linarith : (0 : ℝ) < 2 * r), mul_div_cancel_left₀ _ two_ne_zero])
    have mixed {x y : X} (hx : x ∈ side c e l) (hy : y ∈ side c e' l) :
        dist x y = ‖((dist c x + dist c y : ℝ) : AddCircle (2 * r))‖ := by
      have h0 := add_nonneg (dist_nonneg (x := c) (y := x)) (dist_nonneg (x := c) (y := y))
      have h1 : dist x y ≤ dist c x + dist c y := dist_triangle_left x y c
      have h2 : dist x y ≤ 2 * r - (dist c x + dist c y) := by
        have := dist_triangle_right x y w
        rw [D1 hx hw, D2 hy hw', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (M x)), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (M y))] at this
        linarith
      have h3 : dist x y = dist c x + dist c y ∨ dist x y = 2 * r - (dist c x + dist c y) := by
        obtain ⟨v, ⟨hv, hv'⟩, hv2⟩ := exists_mem_both hc hx hy
        by_cases hvc : v = c
        · left; rw [← hv2, hvc, dist_comm x c]
        · right
          rw [huniq hv hv' hvc] at hv2
          rw [← hv2, dist_comm w y, D1 hx hw, D2 hy hw', abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (M x)), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (M y))]
          ring
      rcases le_total (dist c x + dist c y) r with h4 | h4
      · rw [norm_le (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
        rcases h3 with h3 | h3 <;> linarith
      · rw [show ((dist c x + dist c y : ℝ) : AddCircle (2 * r)) =
          ((dist c x + dist c y - 2 * r : ℝ) : AddCircle (2 * r)) by
            rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]]
        have h5 : |dist c x + dist c y - 2 * r| = 2 * r - (dist c x + dist c y) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [M x, M y])]
        rw [norm_le (by rw [h5]; linarith), h5]
        rcases h3 with h3 | h3 <;> linarith
    have same {x y : X} : ‖((dist c x - dist c y : ℝ) : AddCircle (2 * r))‖ =
        |dist c x - dist c y| := norm_le (by
      rw [abs_le]; constructor <;> linarith [M x, M y, dist_nonneg (x := c) (y := x),
        dist_nonneg (x := c) (y := y)])
    have hiso : Isometry fun x => ((coord c e l x : ℝ) : AddCircle (2 * r)) := by
      refine Isometry.of_dist_eq fun x y => ?_
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      by_cases hx : x ∈ side c e l <;> by_cases hy : y ∈ side c e l <;>
        simp only [coord, hx, hy, ite_true, ite_false]
      · rw [same, D1 hx hy]
      · rw [sub_neg_eq_add, mixed hx (hc' y hy)]
      · rw [dist_comm x y, mixed hy (hc' x hx), ← norm_neg, ← AddCircle.coe_neg]
        congr 2; ring
      · rw [neg_sub_neg, same, D2 (hc' x hx) (hc' y hy), abs_sub_comm]
    have hsurj : Function.Surjective fun x => ((coord c e l x : ℝ) : AddCircle (2 * r)) := by
      intro q
      have : Fact (0 < 2 * r) := ⟨by positivity⟩
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioc (-r) (-r + 2 * r), (t : AddCircle (2 * r)) = q := by
        have := (AddCircle.coe_image_Ioc_eq (2 * r) (-r)).ge (mem_univ q)
        exact this
      rcases le_or_gt 0 t with h0 | h0
      · obtain ⟨z, hz, hzt⟩ := exists_mem_side hl he hw h0 (by
          change t ≤ r; linarith [ht.2])
        exact ⟨z, by simp only [coord, hz, ite_true, hzt]⟩
      · obtain ⟨z, hz, hzt⟩ := exists_mem_side hl he' hw' (neg_nonneg.2 h0.le) (by
          change -t ≤ r; linarith [ht.1])
        have hz' : z ∉ side c e l := fun h => by
          by_cases hzc : z = c
          · rw [hzc, dist_self] at hzt; linarith
          · have h1 : dist c z = r := by rw [huniq h hz hzc]
            linarith [ht.1]
        exact ⟨z, by simp only [coord, hz', ite_false, hzt, neg_neg]⟩
    exact ⟨⟨Equiv.ofBijective _ ⟨hiso.injective, hsurj⟩, hiso⟩⟩
  · -- the two sides meet only at `c`: an interval
    left
    push Not at hw
    have hiso : Isometry (coord c e l) := by
      refine Isometry.of_dist_eq fun x y => ?_
      have mixed {x y : X} (hx : x ∈ side c e l) (hy : y ∈ side c e' l) :
          dist x y = dist c x + dist c y := by
        obtain ⟨v, hv, hv2⟩ := exists_mem_both hc hx hy
        rw [← hv2, hw v hv, dist_comm x c]
      rw [Real.dist_eq]
      by_cases hx : x ∈ side c e l <;> by_cases hy : y ∈ side c e l <;>
        simp only [coord, hx, hy, ite_true, ite_false]
      · rw [D1 hx hy]
      · rw [sub_neg_eq_add, mixed hx (hc' y hy), abs_of_nonneg (by positivity)]
      · rw [dist_comm x y, mixed hy (hc' x hx), ← abs_neg,
          show -(-dist c x - dist c y) = dist c y + dist c x by ring,
          abs_of_nonneg (by positivity)]
      · rw [neg_sub_neg, D2 (hc' x hx) (hc' y hy), abs_sub_comm]
    have : Nonempty X := ⟨c⟩
    have : PathConnectedSpace X := IsLengthSpace.pathConnectedSpace
    exact ⟨_, hiso, (isPreconnected_range hiso.continuous).ordConnected⟩

end Classification

end TopComb.Globalization
