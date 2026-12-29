module

public import TopComb.Arrangement.PlaneSegments.GraphSegments

@[expose] public section

/-!
# The boundary of a cell at a corner of the segments

Let `x` be a regular point of a segment `S i` that faces the cell `C` on one side, and let `v` be
the first corner on the right of `x`. If a segment leaves `v` on this side of the line of `S i`,
then the next segment at `v`, in the order around `v`, also has regular points near `v` that face
the cell `C` (`TopComb.GraphSegment.exists_faces_of_not_isFlat`). Otherwise the corner `v` is an end
of a segment (`TopComb.GraphSegment.IsFlat.mem_ends`).

## Main definitions

* `TopComb.GraphSegment.IsFlat S b i v`: no segment leaves `v` on the side `b` of the line of `S i`.
* `TopComb.GraphSegment.IsNextCorner S i x v`: the corner `v` is the first one on the right of `x`
  on the segment `S i`.
-/

noncomputable section

open Set Metric Topology Complex Filter

namespace TopComb.GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z w v : ℂ} {C : Set ℂ} {b : Bool}

variable (S) in
/-- No segment leaves the point `v` on the side `b` of the line of the segment `S i`. -/
def IsFlat (b : Bool) (i : ι) (v : ℂ) : Prop :=
  ∀ j, v ∈ (S j).toSet →
    ((S j).left < v.re → side b * (S i).slope ≤ side b * (S j).slope) ∧
    (v.re < (S j).right → side b * (S j).slope ≤ side b * (S i).slope)

variable (S) in
/-- The point `v` is the first corner on the right of `x` on the segment `S i`. -/
def IsNextCorner (i : ι) (x v : ℂ) : Prop :=
  v ∈ corners S ∧ v ∈ (S i).toSet ∧ x.re < v.re ∧
    ∀ v' ∈ corners S, v' ∈ (S i).toSet → x.re < v'.re → v.re ≤ v'.re

theorem exists_isNextCorner [Finite ι] (hx : IsRegular S x) (hi : x ∈ (S i).toSet) :
    ∃ v, IsNextCorner S i x v := by
  have hfin : {v | v ∈ corners S ∧ v ∈ (S i).toSet ∧ x.re < v.re}.Finite :=
    finite_corners.subset fun v hv => hv.1
  obtain ⟨v, hv, hmin⟩ := hfin.exists_minimalFor re _ ⟨(S i).point (S i).right,
    point_right_mem_corners i, point_mem (S i).left_le_right le_rfl, (hx.lt_re hi).2⟩
  refine ⟨v, hv.1, hv.2.1, hv.2.2, fun v' h1 h2 h3 => ?_⟩
  by_contra! h
  exact h.not_ge (hmin ⟨h1, h2, h3⟩ h.le)

/-- The points between a regular point and the next corner are regular and linked to the point. -/
theorem IsNextCorner.linked (h : IsNextCorner S i x v) (hx : IsRegular S x)
    (hi : x ∈ (S i).toSet) (hy : y ∈ (S i).toSet) (h1 : x.re ≤ y.re) (h2 : y.re < v.re) :
    IsRegular S y ∧ Linked S y x := by
  have key : ∀ v' ∈ corners S, v' ∈ (S i).toSet → v'.re ∉ uIcc y.re x.re := by
    intro v' hv' hvi hm
    rw [uIcc_of_ge h1] at hm
    have h3 : x.re < v'.re := lt_of_le_of_ne hm.1 fun h3 => hx.2 (eq_of_re_eq hi hvi h3 ▸ hv')
    exact (h.2.2.2 v' hv' hvi h3).not_gt (hm.2.trans_lt h2)
  exact ⟨⟨mem_carrier.2 ⟨i, hy⟩, fun h' => key y h' hy left_mem_uIcc⟩, i, hy, hi, key⟩

/-- **A flat corner is an end of a segment.** -/
theorem IsFlat.mem_ends (h : IsFlat S b i v) (hv : v ∈ corners S) : v ∈ ends S := by
  by_contra hve
  obtain ⟨j, hj, hne⟩ := exists_slope_ne hv hve i
  have h1 := left_lt_re_and_re_lt_right hj hve
  have h2 := h j hj
  exact hne (mul_left_cancel₀ (side_ne_zero b) ((h2.2 h1.2).antisymm (h2.1 h1.1)))

/-! ### The next segment around a corner -/

theorem convex_above (T : GraphSegment) (a : ℝ) :
    Convex ℝ {z : ℂ | 0 < a * (z.im - T.eval z.re)} := by
  intro z hz w hw s t hs ht hst
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [mem_ofPred_eq, eval, add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul] at *
  rcases hs.eq_or_lt with rfl | hs
  · simpa using hw
  · nlinarith [mul_pos hs hz, mul_nonneg ht hw.le]

theorem tendsto_point_add (T : GraphSegment) (x a : ℝ) :
    Tendsto (fun t : ℝ => T.point x + ((a * t : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 (T.point x)) := by
  have h : Continuous fun t : ℝ => T.point x + ((a * t : ℝ) : ℂ) * I := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem faces_iff_eventually :
    Faces C b x ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, x + ((side b * t : ℝ) : ℂ) * I ∈ C := by
  rw [(nhdsGT_basis (0 : ℝ)).eventually_iff]
  exact ⟨fun ⟨δ, h1, h2⟩ => ⟨δ, h1, fun t ht => h2 t ht.1 ht.2⟩,
    fun ⟨δ, h1, h2⟩ => ⟨δ, h1, fun t h3 h4 => h2 ⟨h3, h4⟩⟩⟩

variable [Finite ι]

/-- A convex set `T` that has no points of the segments near `v` and contains points that face `C`
near `v`, and a segment `S j` through `v` that borders `T`. -/
private theorem exists_faces_aux (hC : IsCell S C) (hj : v ∈ (S j).toSet) {T : Set ℂ}
    (hT : Convex ℝ T) {c : Bool} {l l' : Filter ℝ} [l.NeBot] [l'.NeBot]
    (hl : l ≤ 𝓝 v.re) (hl' : l' ≤ 𝓝 v.re)
    (hTS : ∀ z ∈ T, ∀ k, z ∈ (S k).toSet → v ∈ (S k).toSet → False) {T₀ : GraphSegment}
    (hT₀ : T₀.point v.re = v)
    (h1 : ∀ᶠ t in l, Faces C b (T₀.point t) ∧ ∀ᶠ s in 𝓝[>] 0,
      T₀.point t + ((side b * s : ℝ) : ℂ) * I ∈ T)
    (h2 : ∀ᶠ t in l', ((S j).left ≤ t ∧ t ≤ (S j).right ∧ t ≠ v.re) ∧ ∀ᶠ s in 𝓝[>] 0,
      (S j).point t + ((side c * s : ℝ) : ℂ) * I ∈ T) :
    ∃ᶠ t in l', (S j).point t ∈ (S j).toSet ∧ IsRegular S ((S j).point t) ∧
      Faces C c ((S j).point t) ∧ ∀ v' ∈ corners S, v' ∈ (S j).toSet →
        v'.re ∈ uIcc v.re t → v' = v := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem (S := S) v).and (eventually_eq_of_mem_corners (S := S) v))
  have hBv : ball v r ∈ 𝓝 v := ball_mem_nhds v hr
  have hTB : T ∩ ball v r ⊆ (carrier S)ᶜ := by
    rintro z ⟨hzT, hzB⟩ hz
    obtain ⟨k, hk⟩ := mem_carrier.1 hz
    exact hTS z hzT k hk ((hB z hzB).1 k hk)
  have hTC : T ∩ ball v r ⊆ C := by
    refine hC.subset (hT.inter (convex_ball v r)).isPreconnected hTB ?_
    have h3 : ∀ᶠ t in l, T₀.point t ∈ ball v r :=
      hl ((T₀.continuous_point.tendsto' v.re v hT₀).eventually hBv)
    obtain ⟨t, ⟨h4, h5⟩, h6⟩ := (h1.and h3).exists
    obtain ⟨s, h7, h8, h9⟩ := ((faces_iff_eventually.1 h4).and (h5.and
      ((tendsto_point_add T₀ t (side b)).eventually (isOpen_ball.mem_nhds h6)))).exists
    exact ⟨_, ⟨h8, h9⟩, h7⟩
  have hjv : (S j).point v.re = v := (eq_point hj).symm
  have h3 : ∀ᶠ t in 𝓝 v.re, (S j).point t ∈ ball v r :=
    ((S j).continuous_point.tendsto' v.re v hjv).eventually hBv
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine Eventually.frequently ?_
  filter_upwards [h2, hl' (ball_mem_nhds v.re hε)] with t ⟨⟨h5, h6, h7⟩, h8⟩ h9
  have h10 := h4 t h9
  have hjt : (S j).point t ∈ (S j).toSet := point_mem h5 h6
  refine ⟨hjt, ⟨mem_carrier.2 ⟨j, hjt⟩, fun h => h7 (congrArg re ((hB _ h10).2 h))⟩, ?_, ?_⟩
  · refine faces_iff_eventually.2 ?_
    filter_upwards [h8, (tendsto_point_add (S j) t (side c)).eventually
      (isOpen_ball.mem_nhds h10)] with s h11 h12
    exact hTC ⟨h11, h12⟩
  · intro v' h11 h12 h13
    refine (hB v' ?_).2 h11
    rw [eq_point h12]
    refine h4 _ ((convex_ball v.re ε).segment_subset (mem_ball_self hε) h9 ?_)
    rwa [segment_eq_uIcc]

omit [Finite ι] in
theorem isOpen_above (T : GraphSegment) (a : ℝ) :
    IsOpen {z : ℂ | 0 < a * (z.im - T.eval z.re)} :=
  isOpen_lt continuous_const (continuous_const.mul
    (continuous_im.sub (T.continuous_eval.comp continuous_re)))

/-- **The next segment around a corner.** Let the regular point `x` of the segment `S i` face the
cell `C` on the side `b`, and let `v` be the next corner on the right. If a segment leaves `v` on
this side of the line of `S i`, then there is a segment `S j` through `v` and a regular point `w` of
it on this side of the line of `S i` that faces `C`, with no other corner between `v` and `w`. -/
theorem exists_faces_of_not_isFlat (hC : IsCell S C) (hx : IsRegular S x) (hi : x ∈ (S i).toSet)
    (hf : Faces C b x) (hv : IsNextCorner S i x v) (hflat : ¬ IsFlat S b i v) :
    ∃ j c w, v ∈ (S j).toSet ∧ w ∈ (S j).toSet ∧ IsRegular S w ∧ Faces C c w ∧
      0 < side b * (w.im - (S i).eval w.re) ∧
      ∀ v' ∈ corners S, v' ∈ (S j).toSet → v'.re ∈ uIcc v.re w.re → v' = v := by
  have hvi := hv.2.1
  have hxv := hv.2.2.1
  have hss := side_mul_side b
  -- the points of `S i` on the left of `v` face the cell
  have hleft : ∀ᶠ t in 𝓝[<] v.re, t < v.re ∧ Faces C b ((S i).point t) := by
    filter_upwards [Ioo_mem_nhdsLT hxv] with t ht
    have h1 : (S i).point t ∈ (S i).toSet := point_mem (hi.1.trans ht.1.le) (ht.2.le.trans hvi.2.1)
    obtain ⟨-, h2⟩ := hv.linked hx hi h1 ht.1.le ht.2
    exact ⟨ht.2, h2.faces hC hx hf⟩
  have hline {k l : ι} (hk : v ∈ (S k).toSet) (hl : v ∈ (S l).toSet) (t : ℝ) :
      side b * ((S k).eval t - (S l).eval t) =
        (side b * (S k).slope - side b * (S l).slope) * (t - v.re) := by
    rw [eval_sub_eval hk hl t]
    ring
  -- a point above the line of a segment
  have habove (T T' : GraphSegment) (a a' t : ℝ) (h : 0 < a' * (T.eval t - T'.eval t)) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), T.point t + ((a * s : ℝ) : ℂ) * I ∈
        {z : ℂ | 0 < a' * (z.im - T'.eval z.re)} :=
    (tendsto_point_add T t a).eventually ((isOpen_above T' a').mem_nhds (by simpa using h))
  have habove' (T : GraphSegment) (c : Bool) (t : ℝ) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), T.point t + ((side c * s : ℝ) : ℂ) * I ∈
        {z : ℂ | 0 < side c * (z.im - T.eval z.re)} := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : side c * (side c * s) = s := by rw [← mul_assoc, side_mul_side, one_mul]
    simp [this, mem_Ioi.1 hs]
  by_cases hL : ∃ j, v ∈ (S j).toSet ∧ (S j).left < v.re ∧
      side b * (S j).slope < side b * (S i).slope
  · -- the highest segment on the left of `v` that is on this side
    obtain ⟨j, ⟨hj, hjl, hjs⟩, hmax⟩ := (toFinite {j | v ∈ (S j).toSet ∧ (S j).left < v.re ∧
      side b * (S j).slope < side b * (S i).slope}).exists_maximalFor
        (fun j => side b * (S j).slope) _ hL
    have h1 := exists_faces_aux (b := b) (c := !b) (l := 𝓝[<] v.re) (l' := 𝓝[<] v.re) hC hj
      (T := {z : ℂ | 0 < side b * (z.im - (S i).eval z.re)} ∩
        ({z : ℂ | 0 < side (!b) * (z.im - (S j).eval z.re)} ∩ {z : ℂ | z.re < v.re}))
      ((convex_above _ _).inter ((convex_above _ _).inter
        (convex_halfSpace_lt (f := re) (by constructor <;> simp) _)))
      nhdsWithin_le_nhds nhdsWithin_le_nhds ?_ (T₀ := S i) (eq_point hvi).symm ?_ ?_
    · obtain ⟨t, ⟨h2, h3, h4, h5⟩, h6⟩ := (h1.and_eventually self_mem_nhdsWithin).exists
      refine ⟨j, !b, _, hj, h2, h3, h4, ?_, h5⟩
      simp only [point_re, point_im, hline hj hvi]
      exact mul_pos_of_neg_of_neg (sub_neg.2 hjs) (sub_neg.2 h6)
    · rintro z ⟨h2, h3, h4⟩ k hk hvk
      rw [mem_ofPred_eq, hk.2.2] at h2 h3
      rw [hline hvk hvi] at h2
      rw [side_not, neg_mul, hline hvk hj] at h3
      have h4 : z.re < v.re := h4
      have h8 : side b * (S k).slope < side b * (S i).slope := by
        by_contra! h
        nlinarith
      have h9 : side b * (S j).slope < side b * (S k).slope := by
        by_contra! h
        nlinarith
      exact h9.not_ge (hmax (j := k) ⟨hvk, hk.1.trans_lt h4, h8⟩ h9.le)
    · filter_upwards [hleft] with t ht
      refine ⟨ht.2, (habove' (S i) b t).and ((habove (S i) (S j) _ _ t ?_).and ?_)⟩
      · rw [side_not, neg_mul, hline hvi hj]
        nlinarith [mul_pos (sub_pos.2 hjs) (sub_pos.2 ht.1)]
      · filter_upwards with s
        simpa [point_add_mul_I] using ht.1
    · filter_upwards [Ioo_mem_nhdsLT hjl] with t ht
      refine ⟨⟨ht.1.le, ht.2.le.trans hj.2.1, ht.2.ne⟩, (habove (S j) (S i) _ _ t ?_).and
        ((habove' (S j) (!b) t).and ?_)⟩
      · rw [hline hj hvi]
        exact mul_pos_of_neg_of_neg (sub_neg.2 hjs) (sub_neg.2 ht.2)
      · filter_upwards with s
        simpa [point_add_mul_I] using ht.2
  · push Not at hL
    -- the highest segment on the right of `v`
    have hR : ∃ j, v ∈ (S j).toSet ∧ v.re < (S j).right ∧
        side b * (S i).slope < side b * (S j).slope := by
      by_contra! hR
      exact hflat fun j hj => ⟨fun h => hL j hj h, fun h => hR j hj h⟩
    obtain ⟨j, ⟨hj, hjr, hjs⟩, hmax⟩ := (toFinite {j | v ∈ (S j).toSet ∧ v.re < (S j).right ∧
      side b * (S i).slope < side b * (S j).slope}).exists_maximalFor
        (fun j => side b * (S j).slope) _ hR
    have h1 := exists_faces_aux (b := b) (c := b) (l := 𝓝[<] v.re) (l' := 𝓝[>] v.re) hC hj
      (T := {z : ℂ | 0 < side b * (z.im - (S i).eval z.re)} ∩
        {z : ℂ | 0 < side b * (z.im - (S j).eval z.re)})
      ((convex_above _ _).inter (convex_above _ _))
      nhdsWithin_le_nhds nhdsWithin_le_nhds ?_ (T₀ := S i) (eq_point hvi).symm ?_ ?_
    · obtain ⟨t, ⟨h2, h3, h4, h5⟩, h6⟩ := (h1.and_eventually self_mem_nhdsWithin).exists
      refine ⟨j, b, _, hj, h2, h3, h4, ?_, h5⟩
      simp only [point_re, point_im, hline hj hvi]
      exact mul_pos (sub_pos.2 hjs) (sub_pos.2 h6)
    · rintro z ⟨h2, h3⟩ k hk hvk
      rw [mem_ofPred_eq, hk.2.2] at h2 h3
      rw [hline hvk hvi] at h2
      rw [hline hvk hj] at h3
      rcases lt_trichotomy z.re v.re with h4 | h4 | h4
      · have h8 := hL k hvk (hk.1.trans_lt h4)
        nlinarith
      · simp [h4] at h2
      · have h8 : side b * (S i).slope < side b * (S k).slope := by
          by_contra! h
          nlinarith
        have h9 : side b * (S j).slope < side b * (S k).slope := by
          by_contra! h
          nlinarith
        exact h9.not_ge (hmax (j := k) ⟨hvk, h4.trans_le hk.2.1, h8⟩ h9.le)
    · filter_upwards [hleft] with t ht
      refine ⟨ht.2, (habove' (S i) b t).and (habove (S i) (S j) _ _ t ?_)⟩
      rw [hline hvi hj]
      exact mul_pos_of_neg_of_neg (sub_neg.2 hjs) (sub_neg.2 ht.1)
    · filter_upwards [Ioo_mem_nhdsGT hjr] with t ht
      refine ⟨⟨hj.1.trans ht.1.le, ht.2.le, ht.1.ne'⟩, (habove (S j) (S i) _ _ t ?_).and
        (habove' (S j) b t)⟩
      rw [hline hj hvi]
      exact mul_pos (sub_pos.2 hjs) (sub_pos.2 ht.1)

end TopComb.GraphSegment
