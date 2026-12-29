module

public import TopComb.Arrangement.FaceCounts.CellBoundaries
public import TopComb.Arrangement.PlaneSegments.BoundarySides

@[expose] public section

/-!
# Corners and faces on the boundary of a cell

For a finite family `S` of segments in `ℂ` that are graphs, and a cell `C`, this file compares the
faces of the arrangement on the boundary of `C` with a system `W` of sides of `C`
(`TopComb.GraphSegment.IsSideSystem`) and with the corners in the closure of `C`. The faces are the
components of the classes of points that lie in the same segments (`TopComb.SetArrangement`).

## Main results

* `TopComb.GraphSegment.subset_closure_of_mem`: a face that contains a point of the closure of `C`
  is contained in the closure.
* `TopComb.GraphSegment.ncard_corners_inter_closure_le`: at most `2 n + 2 |W|` corners are in the
  closure of `C`.
* `TopComb.GraphSegment.ncard_boundaryFaces_le_of_isSideSystem`: at most `2 n + 3 |W|` faces are on
  the boundary of `C`.
* `TopComb.GraphSegment.ncard_boundaryFaces_le`: **at most `3 λ₃(4 n) + 38 n` faces are on the
  boundary of `C`.**
-/

noncomputable section

open Set Metric Topology Complex Filter

namespace TopComb.GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z v w : ℂ} {C F : Set ℂ} {b : Bool}

variable (S) in
/-- The segments as sets of points. -/
abbrev sets (i : ι) : Set ℂ := (S i).toSet

/-- The cells of the arrangement are the components of the complement of the segments. -/
theorem isCell_iff_mem_cells : IsCell S C ↔ C ∈ SetArrangement.cells (sets S) :=
  SetArrangement.mem_cells_iff.symm

/-! ### Faces and lines -/

theorem Faces.mem_closure (h : Faces C b x) : x ∈ closure C := by
  rw [faces_iff_eventually] at h
  have h1 : Tendsto (fun t : ℝ => x + ((side b * t : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 x) := by
    have h2 : Continuous fun t : ℝ => x + ((side b * t : ℝ) : ℂ) * I := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h1 h

theorem mem_segment_of_re_mem_uIcc (hx : x ∈ (S i).toSet) (hy : y ∈ (S i).toSet)
    (hz : z ∈ (S i).toSet) (h : z.re ∈ uIcc x.re y.re) : z ∈ segment ℝ x y := by
  rw [← segment_eq_uIcc] at h
  obtain ⟨a, b, ha, hb, hab, h⟩ := h
  have h1 : a • x + b • y ∈ segment ℝ x y := ⟨a, b, ha, hb, hab, rfl⟩
  have h2 : z.re = (a • x + b • y).re := by simpa using h.symm
  rwa [eq_of_re_eq hz ((convex_toSet _).segment_subset hx hy h1) h2]

/-- The part of a segment between two points of a face is in the face. -/
theorem segment_subset_of_mem_faces (hF : F ∈ SetArrangement.faces (sets S)) (hx : x ∈ F)
    (hy : y ∈ F) (hi : x ∈ (S i).toSet) : segment ℝ x y ⊆ F := by
  have hF' := SetArrangement.eq_face_of_mem hF hx
  have hFi : F ⊆ (S i).toSet := by
    rw [hF']
    exact fun z hz => (SetArrangement.face_subset hz i).2 hi
  have hconn : IsPreconnected F := by
    rw [hF']
    exact SetArrangement.isConnected_face.isPreconnected
  have hord := (hconn.image re continuous_re.continuousOn).ordConnected
  intro u hu
  have h1 := CellOrder.re_mem_uIcc_of_mem_segment hu
  obtain ⟨u', hu', h2⟩ := hord.uIcc_subset (mem_image_of_mem re hx) (mem_image_of_mem re hy) h1
  rwa [← eq_of_re_eq (hFi hu') ((convex_toSet _).segment_subset hi (hFi hy) hu) h2]

variable [Finite ι]

/-- Let all segments that meet the segment from `x` to `y` be on one line with it. If `x` is in the
closure of the cell `C`, then `y` faces `C`. -/
private theorem exists_faces_of_segment (hC : IsCell S C) (hy : y ∈ (S i).toSet)
    (hxC : x ∈ closure C)
    (h : ∀ k, ∀ u ∈ segment ℝ x y, u ∈ (S k).toSet → ∀ t, (S k).eval t = (S i).eval t) :
    ∃ b, Faces C b y := by
  let K : Set ℂ := ⋃ k : {k // Disjoint (segment ℝ x y) (S k).toSet}, (S k).toSet
  have hK : IsClosed K := isClosed_iUnion_of_finite fun _ => isClosed_toSet _
  have hcomp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hd⟩ := (disjoint_iUnion_right.2 fun k => k.2 :
    Disjoint (segment ℝ x y) K).exists_thickenings hcomp hK
  let N : Set ℂ := thickening δ (segment ℝ x y)
  have hNo : IsOpen N := isOpen_thickening
  have hNc : Convex ℝ N := (convex_segment x y).thickening δ
  have hsub : segment ℝ x y ⊆ N := self_subset_thickening hδ _
  have hNS : ∀ z ∈ N, z ∈ carrier S → z.im = (S i).eval z.re := by
    intro z hz hzS
    obtain ⟨k, hk⟩ := mem_carrier.1 hzS
    by_cases hkd : Disjoint (segment ℝ x y) (S k).toSet
    · exact (disjoint_left.1 hd hz (self_subset_thickening hδ _
        (mem_iUnion.2 ⟨⟨k, hkd⟩, hk⟩))).elim
    · obtain ⟨u, hu, huk⟩ := not_disjoint_iff.1 hkd
      rw [hk.2.2, h k u hu huk]
  -- a point of the cell in the neighbourhood and not on the line
  obtain ⟨b, z, hzC, hzN, hz⟩ : ∃ b, ∃ z ∈ C, z ∈ N ∧ 0 < side b * (z.im - (S i).eval z.re) := by
    obtain ⟨z, hzN, hzC⟩ := mem_closure_iff.1 hxC N hNo (hsub (left_mem_segment ℝ x y))
    rcases lt_trichotomy z.im ((S i).eval z.re) with h1 | h1 | h1
    · exact ⟨false, z, hzC, hzN, by simp only [side, Bool.cond_false]; linarith⟩
    · have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + ((side true * t : ℝ) : ℂ) * I ∈ C ∩ N := by
        have h3 : Continuous fun t : ℝ => z + ((side true * t : ℝ) : ℂ) * I := by fun_prop
        refine ((h3.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
          ((hC.isOpen.inter hNo).mem_nhds ?_)
        simpa using ⟨hzC, hzN⟩
      obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
      refine ⟨true, _, ht.1, ht.2, ?_⟩
      have ht0 : 0 < t := ht0
      simp [side, h1, ht0]
    · exact ⟨true, z, hzC, hzN, by simp only [side, Bool.cond_true]; linarith⟩
  have hsubC : {z : ℂ | 0 < side b * (z.im - (S i).eval z.re)} ∩ N ⊆ C := by
    refine hC.subset ((convex_above _ _).inter hNc).isPreconnected ?_ ⟨z, ⟨hz, hzN⟩, hzC⟩
    rintro u ⟨hu, huN⟩ huS
    rw [mem_ofPred_eq, hNS u huN huS, sub_self, mul_zero] at hu
    exact lt_irrefl _ hu
  refine ⟨b, faces_iff_eventually.2 ?_⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, y + ((side b * t : ℝ) : ℂ) * I ∈ N := by
    have h3 : Continuous fun t : ℝ => y + ((side b * t : ℝ) : ℂ) * I := by fun_prop
    refine ((h3.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (hNo.mem_nhds ?_)
    simpa using hsub (right_mem_segment ℝ x y)
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  refine hsubC ⟨?_, ht⟩
  have ht0 : 0 < t := ht0
  have := hy.2.2
  simp only [mem_ofPred_eq, add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero,
    mul_one, add_zero, ← this, add_sub_cancel_left, ← mul_assoc, side_mul_side, one_mul, ht0]

/-- A regular point in the closure of a cell faces the cell. -/
theorem IsRegular.exists_faces (hx : IsRegular S x) (hC : IsCell S C) (hxC : x ∈ closure C) :
    ∃ b, Faces C b x := by
  obtain ⟨i, hi⟩ := mem_carrier.1 hx.1
  refine exists_faces_of_segment hC hi hxC fun k u hu huk => ?_
  rw [segment_same, mem_singleton_iff] at hu
  exact hx.eval_eq (hu ▸ huk) hi

/-- **A face that contains a point of the closure of a cell** is contained in the closure. -/
theorem subset_closure_of_mem (hC : IsCell S C) (hF : F ∈ SetArrangement.faces (sets S))
    (hx : x ∈ F) (hxS : x ∈ carrier S) (hxC : x ∈ closure C) : F ⊆ closure C := by
  intro y hy
  by_cases hxy : x = y
  · exact hxy ▸ hxC
  obtain ⟨i, hi⟩ := mem_carrier.1 hxS
  have hF' := SetArrangement.eq_face_of_mem hF hx
  have hclass {u : ℂ} (hu : u ∈ F) (k : ι) : u ∈ (S k).toSet ↔ x ∈ (S k).toSet := by
    rw [hF'] at hu
    exact SetArrangement.face_subset hu k
  have hre : x.re ≠ y.re := fun h => hxy (eq_of_re_eq hi ((hclass hy i).2 hi) h)
  obtain ⟨b, hb⟩ := exists_faces_of_segment hC ((hclass hy i).2 hi) hxC fun k u hu huk t => by
    have hxk := (hclass (segment_subset_of_mem_faces hF hx hy hi hu) k).1 huk
    have hs : (S k).slope = (S i).slope := by
      by_contra hne
      exact hxy (eq_of_mem_of_slope_ne hxk hi ((hclass hy k).2 hxk) ((hclass hy i).2 hi) hne)
    exact eval_eq_of_slope_eq hxk hi hs t
  exact hb.mem_closure

omit [Finite ι] in
/-- Linked points are in one face. -/
theorem Linked.mem_face (h : Linked S z w) (hw : IsRegular S w) :
    z ∈ SetArrangement.face (sets S) w := by
  obtain ⟨j, hz, hj, -⟩ := id h
  have hsub : (S j).point '' uIcc z.re w.re ⊆ SetArrangement.face (sets S) w := by
    refine SetArrangement.subset_face (isPreconnected_uIcc.image _
      (S j).continuous_point.continuousOn) ⟨w.re, right_mem_uIcc, (eq_point hj).symm⟩ ?_
    rintro _ ⟨t, ht, rfl⟩ k
    have hut : (S j).point t ∈ (S j).toSet := by
      rcases mem_uIcc.1 ht with h' | h'
      exacts [point_mem (hz.1.trans h'.1) (h'.2.trans hj.2.1),
        point_mem (hj.1.trans h'.1) (h'.2.trans hz.2.1)]
    obtain ⟨h1, h2⟩ := h.of_mem_uIcc hw hj hut ht
    exact ⟨h2.symm.mem_toSet h1, h2.mem_toSet hw⟩
  exact hsub ⟨z.re, left_mem_uIcc, (eq_point hz).symm⟩

/-! ### Corners in the closure of a cell -/

variable {W : Finset (ℂ × Bool)}

/-- A corner in the closure of a cell that is no end of a segment is the next corner for a pair of
the system of sides. -/
private theorem exists_pair_of_corner (hW : IsSideSystem S C W) (hC : IsCell S C)
    (hv : v ∈ corners S) (hve : v ∉ ends S) (hvC : v ∈ closure C) :
    ∃ p ∈ W, ∃ j, p.1 ∈ (S j).toSet ∧ v ∈ (S j).toSet ∧ p.1.re ≠ v.re ∧
      ∀ v' ∈ corners S, v' ∈ (S j).toSet → v'.re ∈ uIcc v.re p.1.re → v' = v := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem (S := S) v).and (eventually_eq_of_mem_corners (S := S) v))
  have hnear : ∀ᶠ z in 𝓝 v, z ∈ ball v ρ ∧ ∀ j, v ∈ (S j).toSet →
      (S j).point z.re ∈ ball v ρ ∧ (S j).point z.re ∈ (S j).toSet := by
    refine Eventually.and (ball_mem_nhds v hρ) (eventually_all.2 fun j => ?_)
    by_cases hj : v ∈ (S j).toSet
    · have h1 : Tendsto (fun z : ℂ => (S j).point z.re) (𝓝 v) (𝓝 v) := by
        have h2 := ((S j).continuous_point.comp continuous_re).tendsto v
        rwa [Function.comp_apply, ← eq_point hj] at h2
      have h3 := left_lt_re_and_re_lt_right hj hve
      filter_upwards [h1.eventually (ball_mem_nhds v hρ),
        (continuous_re.tendsto v).eventually (Ioo_mem_nhds h3.1 h3.2)] with z h4 h5 _
      exact ⟨h4, point_mem h5.1.le h5.2.le⟩
    · exact Eventually.of_forall fun _ h => (hj h).elim
  obtain ⟨U, hU, hUo, hvU⟩ := _root_.eventually_nhds_iff.1 hnear
  -- a point of the cell near the corner
  obtain ⟨z, hzC, hzU, hzre⟩ : ∃ z ∈ C, z ∈ U ∧ z.re ≠ v.re := by
    obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.1 hvC U hUo hvU
    by_cases h : z.re = v.re
    · have h1 : Continuous fun t : ℝ => z + (t : ℂ) := by fun_prop
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + (t : ℂ) ∈ C ∩ U :=
        ((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
          ((hC.isOpen.inter hUo).mem_nhds (by simpa using ⟨hzC, hzU⟩))
      obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
      have ht0 : 0 < t := ht0
      exact ⟨_, ht.1, ht.2, by simp [h, ht0.ne']⟩
    · exact ⟨z, hzC, hzU, h⟩
  obtain ⟨hzball, hzS⟩ := hU z hzU
  -- the nearest segment above or below the point
  obtain ⟨j, hj, hmin⟩ := exists_min_image {j | v ∈ (S j).toSet}
    (fun j => |z.im - (S j).eval z.re|) (toFinite _) (mem_carrier.1 (corners_subset_carrier hv))
  obtain ⟨hyball, hyj⟩ := hzS j hj
  set y := (S j).point z.re with hy
  have hzy : z.im - y.im ≠ 0 := fun h => hC.subset_compl hzC
    (mem_carrier.2 ⟨j, by rwa [show z = y from Complex.ext rfl (by linarith)]⟩)
  obtain ⟨b, hb⟩ : ∃ b, 0 < side b * (z.im - y.im) := by
    rcases hzy.lt_or_gt with h | h
    exacts [⟨false, by simp only [side, Bool.cond_false]; linarith⟩,
      ⟨true, by simp only [side, Bool.cond_true]; linarith⟩]
  have hzH : z ∈ openHair (side b * (z.im - y.im)) (y, b) := ⟨rfl, hb, le_rfl⟩
  have hyH : y ∈ hair (side b * (z.im - y.im)) (y, b) := mem_hair_self (p := (y, b)) hb.le
  have hHC : openHair (side b * (z.im - y.im)) (y, b) ⊆ C := by
    refine hC.subset (convex_openHair _ _).isPreconnected (fun u hu huS => ?_) ⟨z, hzH, hzC⟩
    obtain ⟨k, hk⟩ := mem_carrier.1 huS
    have hu1 : u.re = z.re := hu.1
    have huball : u ∈ ball v ρ := by
      refine (convex_ball v ρ).segment_subset hyball hzball ?_
      have h1 : side b * (u.im - y.im) / (side b * (z.im - y.im)) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.2.1.le hb.le, (div_le_one hb).2 hu.2.2⟩
      rw [segment_eq_image']
      refine ⟨_, h1, ?_⟩
      have h2 : side b * (u.im - y.im) / (side b * (z.im - y.im)) * (z.im - y.im) =
          u.im - y.im := by
        rw [mul_div_mul_left _ _ (side_ne_zero b), div_mul_cancel₀ _ hzy]
      apply Complex.ext
      · simp only [add_re, real_smul, re_ofReal_mul, sub_re, hu1]
        simp [hy]
      · simp only [add_im, real_smul, im_ofReal_mul, sub_im, h2]
        ring
    have h1 := hmin k ((hball u huball).1 k hk)
    rw [← hu1, ← hk.2.2, hu1] at h1
    have h2 : |z.im - (S j).eval z.re| = side b * (z.im - y.im) := by
      rw [← abs_side_mul b, ← abs_of_pos hb]
      rfl
    have h3 : side b * (z.im - u.im) = side b * (z.im - y.im) - side b * (u.im - y.im) := by ring
    have h4 : 0 ≤ side b * (z.im - u.im) := by rw [h3]; linarith [hu.2.2]
    have h5 := hu.2.1
    rw [h2, ← abs_side_mul b, abs_of_nonneg h4, h3] at h1
    linarith
  have hyf : Faces C b y := ⟨_, hb, fun t ht0 ht => hHC ⟨by simp, by
    simp [← mul_assoc, side_mul_side, ht0], by
    simp [← mul_assoc, side_mul_side, ht.le]⟩⟩
  have hyr : IsRegular S y := ⟨mem_carrier.2 ⟨j, hyj⟩, fun h => hzre
    (show y.re = v.re from congrArg re ((hball y hyball).2 h))⟩
  obtain ⟨p, hp, -, hpy⟩ := hW.exists_linked y b hyr hyf
  refine ⟨p, hp, j, hpy.mem_toSet hyr hyj, hj, fun h => ?_, fun v' hv' hvj' hm => ?_⟩
  · exact hpy.notMem_uIcc hyr hyj hv hj (h ▸ left_mem_uIcc)
  · rcases uIcc_subset_uIcc_union_uIcc (b := y.re) hm with h | h
    · exact (hball v' ((convex_ball v ρ).segment_subset (mem_ball_self hρ) hyball
        (mem_segment_of_re_mem_uIcc hj hyj hvj' h))).2 hv'
    · rw [uIcc_comm] at h
      exact (hpy.notMem_uIcc hyr hyj hv' hvj' h).elim

/-- The point `v` is a corner on a segment through `x`, on the left (`b = true`) or on the right
(`b = false`) of `x`, and there is no other corner between them. -/
def IsAdjacentCorner (S : ι → GraphSegment) (x : ℂ) (b : Bool) (v : ℂ) : Prop :=
  ∃ j, x ∈ (S j).toSet ∧ v ∈ (S j).toSet ∧ v ∈ corners S ∧ 0 < side b * (x.re - v.re) ∧
    ∀ v' ∈ corners S, v' ∈ (S j).toSet → v'.re ∈ uIcc v.re x.re → v' = v

omit [Finite ι] in
/-- The adjacent corner on a side of a regular point is unique. -/
theorem IsAdjacentCorner.eq (hx : IsRegular S x) (h : IsAdjacentCorner S x b v)
    (h' : IsAdjacentCorner S x b w) : v = w := by
  have key {v w : ℂ} (h : IsAdjacentCorner S x b v) (h' : IsAdjacentCorner S x b w)
      (hm : v.re ∈ uIcc w.re x.re) : v = w := by
    obtain ⟨i, hxi, hvi, hv, -, -⟩ := h
    obtain ⟨j, hxj, hwj, -, -, hj⟩ := h'
    refine hj v hv ⟨?_, ?_, hvi.2.2.trans (hx.eval_eq hxi hxj _)⟩ hm
    · rcases mem_uIcc.1 hm with h | h
      exacts [hwj.1.trans h.1, hxj.1.trans h.1]
    · rcases mem_uIcc.1 hm with h | h
      exacts [h.2.trans hxj.2.1, h.2.trans hwj.2.1]
  obtain ⟨-, -, -, -, h1, -⟩ := id h
  obtain ⟨-, -, -, -, h2, -⟩ := id h'
  rw [mul_sub] at h1 h2
  have hcase : v.re ∈ uIcc w.re x.re ∨ w.re ∈ uIcc v.re x.re := by
    simp only [mem_uIcc]
    cases b <;> simp only [side, Bool.cond_false, Bool.cond_true] at h1 h2 <;>
      rcases le_total v.re w.re with h3 | h3
    · exact Or.inl (Or.inr ⟨by linarith, h3⟩)
    · exact Or.inr (Or.inr ⟨by linarith, h3⟩)
    · exact Or.inr (Or.inl ⟨h3, by linarith⟩)
    · exact Or.inl (Or.inl ⟨h3, by linarith⟩)
  rcases hcase with h3 | h3
  exacts [key h h' h3, (key h' h h3).symm]

omit [Finite ι] in
theorem ncard_ends_le [Fintype ι] (S : ι → GraphSegment) :
    (ends S).ncard ≤ 2 * Fintype.card ι := by
  rw [ends, ← image_univ]
  refine (ncard_image_le finite_univ).trans ?_
  rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- **The number of corners in the closure of a cell** of `n` segments is at most `2 n + 2 |W|`. -/
theorem ncard_corners_inter_closure_le [Fintype ι] (hW : IsSideSystem S C W) (hC : IsCell S C) :
    (corners S ∩ closure C).ncard ≤ 2 * Fintype.card ι + 2 * W.card := by
  classical
  have hends := ncard_ends_le S
  let V : Set ℂ := {v | ∃ q ∈ W ×ˢ (Finset.univ : Finset Bool), IsAdjacentCorner S q.1.1 q.2 v}
  have hsub : corners S ∩ closure C ⊆ ends S ∪ V := by
    rintro v ⟨hv, hvC⟩
    by_cases hve : v ∈ ends S
    · exact Or.inl hve
    · obtain ⟨p, hp, j, h1, h2, h3, h4⟩ := exists_pair_of_corner hW hC hv hve hvC
      right
      rcases h3.lt_or_gt with h | h
      · exact ⟨(p, false), by simp [hp], j, h1, h2, hv,
          by simp only [side, Bool.cond_false]; linarith, h4⟩
      · exact ⟨(p, true), by simp [hp], j, h1, h2, hv,
          by simp only [side, Bool.cond_true]; linarith, h4⟩
  have hV : V ⊆ ((W ×ˢ (Finset.univ : Finset Bool)).image fun q =>
      if h : ∃ v, IsAdjacentCorner S q.1.1 q.2 v then h.choose else 0 : Finset ℂ) := by
    rintro v ⟨q, hq, hv⟩
    have hex : ∃ v, IsAdjacentCorner S q.1.1 q.2 v := ⟨v, hv⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨q, hq, ?_⟩)
    rw [dite_eq_left hex]
    exact IsAdjacentCorner.eq (hW.isRegular q.1 (Finset.mem_product.1 hq).1) hex.choose_spec hv
  have hVcard : V.ncard ≤ 2 * W.card := by
    refine (ncard_le_ncard hV (Finset.finite_toSet _)).trans ?_
    rw [ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  calc (corners S ∩ closure C).ncard ≤ (ends S ∪ V).ncard :=
        ncard_le_ncard hsub (finite_ends.union ((Finset.finite_toSet _).subset hV))
    _ ≤ (ends S).ncard + V.ncard := ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hends hVcard

/-! ### Faces on the boundary -/

/-- The face of a regular point has more than one point. -/
theorem IsRegular.nontrivial_face (hx : IsRegular S x) :
    (SetArrangement.face (sets S) x).Nontrivial := by
  obtain ⟨i, hi⟩ := mem_carrier.1 hx.1
  obtain ⟨v, hv⟩ := exists_isNextCorner hx hi
  obtain ⟨t, ht1, ht2⟩ := exists_between hv.2.2.1
  have hy : (S i).point t ∈ (S i).toSet :=
    point_mem (hi.1.trans ht1.le) (ht2.le.trans hv.2.1.2.1)
  exact ⟨_, SetArrangement.mem_face_self, _, (hv.linked hx hi hy ht1.le ht2).2.mem_face hx,
    fun h => ht1.ne (congrArg re h)⟩

/-- A face on the boundary contains a corner, or it contains the point of a pair of the system. -/
theorem exists_mem_of_mem_boundaryFaces (hW : IsSideSystem S C W) (hC : IsCell S C)
    (hF : F ∈ SetArrangement.boundaryFaces (sets S) C) :
    (∃ x ∈ F, x ∈ corners S ∩ closure C) ∨ ∃ p ∈ W, p.1 ∈ F := by
  have hC' := isCell_iff_mem_cells.1 hC
  have hcl (i : ι) : IsClosed (sets S i) := isClosed_toSet _
  have hFC := ((SetArrangement.mem_boundaryFaces_iff hcl hC' hF.1).1 hF).2
  have hFS := SetArrangement.subset_iUnion_of_notMem_cells hF.1
    (SetArrangement.notMem_cells_of_mem_boundaryFaces hcl hC' hF)
  obtain ⟨x, hx⟩ := SetArrangement.nonempty_of_mem_faces hF.1
  by_cases hxc : x ∈ corners S
  · exact Or.inl ⟨x, hx, hxc, hFC hx⟩
  · have hr : IsRegular S x := ⟨hFS hx, hxc⟩
    obtain ⟨b, hb⟩ := hr.exists_faces hC (hFC hx)
    obtain ⟨p, hp, -, hpx⟩ := hW.exists_linked x b hr hb
    exact Or.inr ⟨p, hp, SetArrangement.eq_face_of_mem hF.1 hx ▸ hpx.mem_face hr⟩

/-- **The number of faces on the boundary of a cell** of `n` segments is at most `2 n + 3 |W|`. -/
theorem ncard_boundaryFaces_le_of_isSideSystem [Fintype ι] (hW : IsSideSystem S C W)
    (hC : IsCell S C) : (SetArrangement.boundaryFaces (sets S) C).Finite ∧
      (SetArrangement.boundaryFaces (sets S) C).ncard ≤ 2 * Fintype.card ι + 3 * W.card := by
  classical
  have hex : ∀ F ∈ SetArrangement.boundaryFaces (sets S) C,
      ∃ x ∈ F, x ∈ corners S ∩ closure C ∪ Prod.fst '' (W : Set (ℂ × Bool)) := by
    intro F hF
    rcases exists_mem_of_mem_boundaryFaces hW hC hF with ⟨x, hx, h⟩ | ⟨p, hp, h⟩
    exacts [⟨x, hx, Or.inl h⟩, ⟨p.1, h, Or.inr ⟨p, hp, rfl⟩⟩]
  choose! f hf1 hf2 using hex
  have hinj : InjOn f (SetArrangement.boundaryFaces (sets S) C) := fun F hF G hG h =>
    SetArrangement.eq_of_mem_of_mem hF.1 hG.1 (hf1 F hF) (h ▸ hf1 G hG)
  have hfin : (corners S ∩ closure C ∪ Prod.fst '' (W : Set (ℂ × Bool))).Finite :=
    (finite_corners.inter_of_left _).union (W.finite_toSet.image _)
  refine ⟨Finite.of_injOn hf2 hinj hfin, (ncard_le_ncard_of_injOn f hf2 hinj hfin).trans ?_⟩
  have h1 := ncard_corners_inter_closure_le hW hC
  have h2 : (Prod.fst '' (W : Set (ℂ × Bool))).ncard ≤ W.card :=
    (ncard_image_le W.finite_toSet).trans_eq (ncard_coe_finset W)
  have h3 := ncard_union_le (corners S ∩ closure C) (Prod.fst '' (W : Set (ℂ × Bool)))
  omega

/-- **The complexity of a cell of `n` segments** is at most `3 λ₃(4 n) + 38 n`. -/
theorem ncard_boundaryFaces_le [Fintype ι] (hC : IsCell S C) :
    (SetArrangement.boundaryFaces (sets S) C).Finite ∧
      (SetArrangement.boundaryFaces (sets S) C).ncard ≤
        3 * DavenportSchinzel.maxLength 3 (4 * Fintype.card ι) + 38 * Fintype.card ι := by
  obtain ⟨W, hW⟩ := exists_isSideSystem S C
  obtain ⟨h1, h2⟩ := ncard_boundaryFaces_le_of_isSideSystem hW hC
  have := hW.card_le hC
  exact ⟨h1, by omega⟩

end TopComb.GraphSegment
