module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-!
# Segments in the complex plane that are graphs

A segment in `ℂ` that is not vertical is the graph of an affine function on a compact interval;
single points are included. For a finite family of such segments, which may overlap, this file
describes the union of the segments near one point.

The *corners* of the family are the ends of the segments and the points in which two segments of the
family meet if they have only one common point. There are finitely many corners. A point of the
union that is not a corner is *regular*: all segments through it lie on one line and have the point
in their interiors. Two regular points are *linked* if they lie on one segment without a corner
between them.

## Main definitions

* `TopComb.GraphSegment`, `TopComb.GraphSegment.toSet`: the segments and their sets of points.
* `TopComb.GraphSegment.carrier`, `TopComb.GraphSegment.ends`, `TopComb.GraphSegment.corners`,
  `TopComb.GraphSegment.IsRegular`, `TopComb.GraphSegment.Linked`.
* `TopComb.GraphSegment.IsCell S C`: the set `C` is a component of the complement of the segments.
* `TopComb.GraphSegment.Faces C b x`: small vertical segments that begin at `x` and go up
  (`b = true`) or down (`b = false`) lie in `C`.

## Main results

* `TopComb.GraphSegment.Linked.trans`: being linked is transitive on regular points.
* `TopComb.GraphSegment.Linked.faces`: linked points face a cell on the same sides.
-/

noncomputable section

open Set Metric Topology Complex

namespace TopComb

/-- **A segment in the plane that is not vertical, or a point**: the graph of the function
`x ↦ slope * x + intercept` on the interval from `left` to `right`. -/
@[ext]
structure GraphSegment where
  /-- The real part of the left end. -/
  left : ℝ
  /-- The real part of the right end. -/
  right : ℝ
  /-- The slope. -/
  slope : ℝ
  /-- The value at `0` of the affine function. -/
  intercept : ℝ
  /-- The interval is not empty. -/
  left_le_right : left ≤ right

namespace GraphSegment

/-- The affine function whose graph contains the segment. -/
def eval (T : GraphSegment) (x : ℝ) : ℝ := T.slope * x + T.intercept

/-- The point of the line of the segment with real part `x`. -/
def point (T : GraphSegment) (x : ℝ) : ℂ := ⟨x, T.eval x⟩

/-- The segment as a set of points. -/
def toSet (T : GraphSegment) : Set ℂ := {z | T.left ≤ z.re ∧ z.re ≤ T.right ∧ z.im = T.eval z.re}

variable {T T' : GraphSegment} {x y : ℝ} {z w : ℂ}

@[simp] theorem point_re : (T.point x).re = x := rfl
@[simp] theorem point_im : (T.point x).im = T.eval x := rfl

theorem continuous_eval (T : GraphSegment) : Continuous T.eval := by
  unfold eval; fun_prop

theorem continuous_point (T : GraphSegment) : Continuous T.point := by
  have h : T.point = fun x : ℝ => (x : ℂ) + T.eval x * I := by
    ext x
    apply Complex.ext <;> simp [point]
  rw [h]
  have := T.continuous_eval
  fun_prop

theorem point_mem (h1 : T.left ≤ x) (h2 : x ≤ T.right) : T.point x ∈ T.toSet := ⟨h1, h2, rfl⟩

theorem eq_point (h : z ∈ T.toSet) : z = T.point z.re := Complex.ext rfl h.2.2

theorem eq_of_re_eq (hz : z ∈ T.toSet) (hw : w ∈ T.toSet) (h : z.re = w.re) : z = w := by
  rw [eq_point hz, eq_point hw, h]

theorem isClosed_toSet (T : GraphSegment) : IsClosed T.toSet :=
  (isClosed_le continuous_const continuous_re).inter ((isClosed_le continuous_re
    continuous_const).inter (isClosed_eq continuous_im (T.continuous_eval.comp continuous_re)))

theorem convex_toSet (T : GraphSegment) : Convex ℝ T.toSet := by
  intro z hz w hw a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨h4, h5, h6⟩ := hw
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
  · nlinarith
  · nlinarith
  · rw [h3, h6]
    simp only [eval]
    ring

/-- Two lines through one point that have the same slope are equal. -/
theorem eval_eq_of_slope_eq (hz : z ∈ T.toSet) (hw : z ∈ T'.toSet) (h : T.slope = T'.slope)
    (x : ℝ) : T.eval x = T'.eval x := by
  have h1 := hz.2.2.symm.trans hw.2.2
  simp only [eval, h] at h1 ⊢
  linarith

/-- The difference of two lines through one point. -/
theorem eval_sub_eval (hz : z ∈ T.toSet) (hw : z ∈ T'.toSet) (x : ℝ) :
    T.eval x - T'.eval x = (T.slope - T'.slope) * (x - z.re) := by
  have h1 := hz.2.2.symm.trans hw.2.2
  simp only [eval] at h1 ⊢
  linear_combination h1

theorem eq_of_mem_of_slope_ne (hz : z ∈ T.toSet) (hz' : z ∈ T'.toSet) (hw : w ∈ T.toSet)
    (hw' : w ∈ T'.toSet) (h : T.slope ≠ T'.slope) : z = w := by
  have h1 := eval_sub_eval hz hz' w.re
  rw [← hw.2.2, ← hw'.2.2, sub_self, eq_comm, mul_eq_zero, or_iff_right (sub_ne_zero.2 h)] at h1
  exact eq_of_re_eq hz hw (by linarith)

/-! ### Families of segments -/

variable {ι : Type*} (S : ι → GraphSegment)

/-- The union of the segments. -/
def carrier : Set ℂ := ⋃ i, (S i).toSet

/-- The ends of the segments. -/
def ends : Set ℂ := range fun p : ι × Bool => (S p.1).point (cond p.2 (S p.1).left (S p.1).right)

/-- **The corners**: the ends of the segments and the points that are the only common point of two
segments of the family. -/
def corners : Set ℂ := ends S ∪ {v | ∃ i j, (S i).toSet ∩ (S j).toSet = {v}}

/-- **The regular points**: the points of the segments that are not corners. -/
def IsRegular (z : ℂ) : Prop := z ∈ carrier S ∧ z ∉ corners S

/-- **Linked points** lie on one segment without a corner between them. -/
def Linked (z w : ℂ) : Prop :=
  ∃ i, z ∈ (S i).toSet ∧ w ∈ (S i).toSet ∧
    ∀ v ∈ corners S, v ∈ (S i).toSet → v.re ∉ uIcc z.re w.re

/-- The cells of the family: the connected components of the complement of the segments. -/
def IsCell (C : Set ℂ) : Prop := ∃ z ∈ (carrier S)ᶜ, C = connectedComponentIn (carrier S)ᶜ z

/-- The number `1` for `true` and `-1` for `false`. -/
def side (b : Bool) : ℝ := cond b 1 (-1)

/-- The point `x` faces `C` above (`b = true`) or below (`b = false`). -/
def Faces (C : Set ℂ) (b : Bool) (x : ℂ) : Prop :=
  ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → x + ((side b * t : ℝ) : ℂ) * I ∈ C

variable {S} {i j : ι} {u v : ℂ} {C : Set ℂ} {b : Bool}

theorem mem_carrier : z ∈ carrier S ↔ ∃ i, z ∈ (S i).toSet := mem_iUnion

theorem side_mul_side (b : Bool) : side b * side b = 1 := by cases b <;> simp [side]

theorem side_not (b : Bool) : side (!b) = -side b := by cases b <;> simp [side]

theorem side_ne_zero (b : Bool) : side b ≠ 0 := by cases b <;> simp [side]

theorem point_left_mem_corners (i : ι) : (S i).point (S i).left ∈ corners S :=
  Or.inl ⟨(i, true), rfl⟩

theorem point_right_mem_corners (i : ι) : (S i).point (S i).right ∈ corners S :=
  Or.inl ⟨(i, false), rfl⟩

theorem ends_subset_carrier : ends S ⊆ carrier S := by
  rintro _ ⟨⟨i, _ | _⟩, rfl⟩
  exacts [mem_carrier.2 ⟨i, point_mem (S i).left_le_right le_rfl⟩,
    mem_carrier.2 ⟨i, point_mem le_rfl (S i).left_le_right⟩]

theorem corners_subset_carrier : corners S ⊆ carrier S := by
  rintro v (h | ⟨i, j, h⟩)
  · exact ends_subset_carrier h
  · exact mem_carrier.2 ⟨i, (h.ge rfl : v ∈ (S i).toSet ∩ (S j).toSet).1⟩

/-- A point of a segment that is no end lies between the ends. -/
theorem left_lt_re_and_re_lt_right (hz : z ∈ (S i).toSet) (h : z ∉ ends S) :
    (S i).left < z.re ∧ z.re < (S i).right := by
  constructor
  · refine lt_of_le_of_ne hz.1 fun h' => h ⟨(i, true), ?_⟩
    rw [eq_point hz, ← h']
    rfl
  · refine lt_of_le_of_ne hz.2.1 fun h' => h ⟨(i, false), ?_⟩
    rw [eq_point hz, h']
    rfl

/-- Through a corner that is not an end there are segments with different slopes. -/
theorem exists_slope_ne (hv : v ∈ corners S) (hve : v ∉ ends S) (i : ι) :
    ∃ j, v ∈ (S j).toSet ∧ (S j).slope ≠ (S i).slope := by
  obtain ⟨j, k, hjk⟩ := hv.resolve_left hve
  obtain ⟨hj, hk⟩ : v ∈ (S j).toSet ∩ (S k).toSet := hjk.ge rfl
  by_contra! h
  have hs := (h j hj).trans (h k hk).symm
  have hj' := left_lt_re_and_re_lt_right hj hve
  have hk' := left_lt_re_and_re_lt_right hk hve
  obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hj'.2 hk'.2)
  rw [lt_min_iff] at hx2
  have h1 : (S j).point x ∈ (S j).toSet ∩ (S k).toSet := by
    refine ⟨point_mem (hj'.1.trans hx1).le hx2.1.le, (hk'.1.trans hx1).le, hx2.2.le, ?_⟩
    exact eval_eq_of_slope_eq hj hk hs x
  rw [hjk, mem_singleton_iff] at h1
  rw [← h1] at hx1
  exact lt_irrefl _ hx1

namespace IsRegular

theorem lt_re (hz : IsRegular S z) (hi : z ∈ (S i).toSet) :
    (S i).left < z.re ∧ z.re < (S i).right := left_lt_re_and_re_lt_right hi fun h => hz.2 (Or.inl h)

/-- All segments through a regular point are on one line. -/
theorem slope_eq (hz : IsRegular S z) (hi : z ∈ (S i).toSet) (hj : z ∈ (S j).toSet) :
    (S i).slope = (S j).slope := by
  by_contra h
  exact hz.2 (Or.inr ⟨i, j, Subset.antisymm
    (fun w hw => (eq_of_mem_of_slope_ne hi hj hw.1 hw.2 h).symm) (by simpa using ⟨hi, hj⟩)⟩)

theorem eval_eq (hz : IsRegular S z) (hi : z ∈ (S i).toSet) (hj : z ∈ (S j).toSet) (x : ℝ) :
    (S i).eval x = (S j).eval x := eval_eq_of_slope_eq hi hj (hz.slope_eq hi hj) x

end IsRegular

/-! ### Linked points -/

namespace Linked

theorem refl (hz : IsRegular S z) : Linked S z z := by
  obtain ⟨i, hi⟩ := mem_carrier.1 hz.1
  refine ⟨i, hi, hi, fun v hv hvi h => hz.2 ?_⟩
  rw [uIcc_self, mem_singleton_iff] at h
  rwa [← eq_of_re_eq hvi hi h]

theorem symm (h : Linked S z w) : Linked S w z := by
  obtain ⟨i, h1, h2, h3⟩ := h
  exact ⟨i, h2, h1, by simpa only [uIcc_comm w.re] using h3⟩


/-- A segment through a regular point contains all points that are linked to it. -/
theorem mem_toSet (h : Linked S z w) (hw : IsRegular S w) (hj : w ∈ (S j).toSet) :
    z ∈ (S j).toSet := by
  obtain ⟨i, h1, h2, h3⟩ := h
  have hev := hw.eval_eq h2 hj
  have hzim : z.im = (S j).eval z.re := h1.2.2.trans (hev _)
  refine ⟨?_, ?_, hzim⟩
  · by_contra! hlt
    refine h3 _ (point_left_mem_corners j) ⟨h1.1.trans hlt.le, hj.1.trans h2.2.1, ?_⟩
      (mem_uIcc.2 (Or.inl ⟨hlt.le, hj.1⟩))
    simp [hev]
  · by_contra! hlt
    refine h3 _ (point_right_mem_corners j) ⟨h2.1.trans hj.2.1, hlt.le.trans h1.2.1, ?_⟩
      (mem_uIcc.2 (Or.inr ⟨hj.2.1, hlt.le⟩))
    simp [hev]

/-- Every segment through the points shows that they are linked. -/
theorem notMem_uIcc (h : Linked S z w) (hw : IsRegular S w) (hj : w ∈ (S j).toSet)
    (hv : v ∈ corners S) (hvj : v ∈ (S j).toSet) : v.re ∉ uIcc z.re w.re := by
  obtain ⟨i, h1, h2, h3⟩ := h
  intro hvm
  refine h3 v hv ⟨?_, ?_, hvj.2.2.trans (hw.eval_eq hj h2 _)⟩ hvm
  · rcases mem_uIcc.1 hvm with h | h
    exacts [h1.1.trans h.1, h2.1.trans h.1]
  · rcases mem_uIcc.1 hvm with h | h
    exacts [h.2.trans h2.2.1, h.2.trans h1.2.1]

/-- **Being linked is transitive** on the regular points. -/
theorem trans (h : Linked S z w) (hw : IsRegular S w) (h' : Linked S w u) : Linked S z u := by
  obtain ⟨j, h1, h2, h3⟩ := h'
  refine ⟨j, h.mem_toSet hw h1, h2, fun v hv hvj hvm => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := w.re) hvm with h4 | h4
  exacts [h.notMem_uIcc hw h1 hv hvj h4, h3 v hv hvj h4]

/-- A point between linked points is regular and linked to them. -/
theorem of_mem_uIcc (h : Linked S z w) (hw : IsRegular S w) (hj : w ∈ (S j).toSet)
    (hu : u ∈ (S j).toSet) (hum : u.re ∈ uIcc z.re w.re) : IsRegular S u ∧ Linked S u w :=
  ⟨⟨mem_carrier.2 ⟨j, hu⟩, fun h' => h.notMem_uIcc hw hj h' hu hum⟩, j, hu, hj,
    fun _ hv hvj hvm => h.notMem_uIcc hw hj hv hvj (uIcc_subset_uIcc hum right_mem_uIcc hvm)⟩

end Linked

/-! ### The segments near a point -/

section Finite

variable [Finite ι]

theorem finite_ends : (ends S).Finite := finite_range _

theorem finite_corners : (corners S).Finite := by
  refine finite_ends.union ?_
  have h : {v | ∃ i j, (S i).toSet ∩ (S j).toSet = {v}} ⊆
      ⋃ p : ι × ι, {v | (S p.1).toSet ∩ (S p.2).toSet = {v}} := by
    rintro v ⟨i, j, h⟩
    exact mem_iUnion.2 ⟨(i, j), h⟩
  refine (finite_iUnion fun _ => Subsingleton.finite ?_).subset h
  intro v hv w hw
  exact singleton_injective (hv.symm.trans hw)

theorem isClosed_carrier : IsClosed (carrier S) :=
  isClosed_iUnion_of_finite fun _ => isClosed_toSet _

/-- Near a point there are only points of the segments through this point. -/
theorem eventually_mem (z : ℂ) :
    ∀ᶠ w in 𝓝 z, ∀ i, w ∈ (S i).toSet → z ∈ (S i).toSet := by
  rw [Filter.eventually_all]
  intro i
  by_cases h : z ∈ (S i).toSet
  · exact Filter.Eventually.of_forall fun _ _ => h
  · filter_upwards [(isClosed_toSet (S i)).isOpen_compl.mem_nhds h] with w hw hw'
    exact (hw hw').elim

/-- Near a point there is no other corner. -/
theorem eventually_eq_of_mem_corners (v : ℂ) : ∀ᶠ z in 𝓝 v, z ∈ corners S → z = v := by
  have h : IsClosed (corners S \ {v}) := (finite_corners.subset sdiff_subset).isClosed
  filter_upwards [h.isOpen_compl.mem_nhds (by simp)] with z hz hz'
  by_contra hne
  exact hz ⟨hz', hne⟩

/-- **A strip along linked points**: above and below the part of a segment between linked points
there are no other points of the segments nearby. -/
theorem Linked.exists_strip (h : Linked S z w) (hw : IsRegular S w) (hj : w ∈ (S j).toSet) :
    ∃ δ > 0, ∀ x ∈ uIcc z.re w.re, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      (S j).point x + (t : ℂ) * I ∉ carrier S := by
  have hz := h.mem_toSet hw hj
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ uIcc z.re w.re, t ≠ 0 →
      (S j).point x + (t : ℂ) * I ∉ carrier S := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxj : (S j).point x ∈ (S j).toSet := by
      rcases mem_uIcc.1 hx with h | h
      exacts [point_mem (hz.1.trans h.1) (h.2.trans hj.2.1),
        point_mem (hj.1.trans h.1) (h.2.trans hz.2.1)]
    have hreg := (h.of_mem_uIcc hw hj hxj hx).1
    have hcont : Continuous fun p : ℝ × ℝ => (S j).point p.2 + (p.1 : ℂ) * I :=
      ((S j).continuous_point.comp continuous_snd).add (by fun_prop)
    have h2 := (hcont.tendsto' (0, x) ((S j).point x) (by simp)).eventually
      (eventually_mem (S := S) ((S j).point x))
    filter_upwards [h2] with p hp hp0 hpc
    obtain ⟨i, hi⟩ := mem_carrier.1 hpc
    have h3 := hi.2.2
    rw [← hreg.eval_eq hxj (hp i hi)] at h3
    simp at h3
    exact hp0 h3
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨δ, hδ, fun x hx t ht0 ht => h2 (by rwa [Real.dist_eq, sub_zero]) x hx ht0⟩

end Finite

/-! ### Cells -/

namespace IsCell

theorem isPreconnected (hC : IsCell S C) : IsPreconnected C := by
  obtain ⟨z, -, rfl⟩ := hC
  exact isPreconnected_connectedComponentIn

theorem subset_compl (hC : IsCell S C) : C ⊆ (carrier S)ᶜ := by
  obtain ⟨z, -, rfl⟩ := hC
  exact connectedComponentIn_subset _ _

theorem nonempty (hC : IsCell S C) : C.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hC
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem isOpen [Finite ι] (hC : IsCell S C) : IsOpen C := by
  obtain ⟨z, -, rfl⟩ := hC
  exact isClosed_carrier.isOpen_compl.connectedComponentIn

/-- A connected set that avoids the segments and meets a cell lies in the cell. -/
theorem subset (hC : IsCell S C) {A : Set ℂ} (hA : IsPreconnected A) (hAS : A ⊆ (carrier S)ᶜ)
    (hAC : (A ∩ C).Nonempty) : A ⊆ C := by
  obtain ⟨z, -, rfl⟩ := hC
  obtain ⟨w, hwA, hwC⟩ := hAC
  rw [connectedComponentIn_eq hwC]
  exact hA.subset_connectedComponentIn hwA hAS

end IsCell

theorem abs_side_mul (b : Bool) (t : ℝ) : |side b * t| = |t| := by
  cases b <;> simp [side]

theorem point_add_mul_I (T : GraphSegment) (x t : ℝ) :
    T.point x + (t : ℂ) * I = ⟨x, T.eval x + t⟩ := by
  apply Complex.ext <;> simp

/-- **Linked points face a cell on the same sides.** -/
theorem Linked.faces [Finite ι] (hC : IsCell S C) (h : Linked S z w) (hw : IsRegular S w)
    (hf : Faces C b w) : Faces C b z := by
  obtain ⟨j, hj⟩ := mem_carrier.1 hw.1
  have hz := h.mem_toSet hw hj
  obtain ⟨δ, hδ, h1⟩ := h.exists_strip hw hj
  obtain ⟨ε, hε, h2⟩ := hf
  -- the strip on the side `b`
  have h3 : (fun p : ℝ × ℝ => (S j).point p.1 + ((side b * p.2 : ℝ) : ℂ) * I) ''
      (uIcc z.re w.re ×ˢ Ioo 0 δ) ⊆ C := by
    refine hC.subset ((isPreconnected_uIcc.prod isPreconnected_Ioo).image _
      (((S j).continuous_point.comp continuous_fst).add (by fun_prop)).continuousOn) ?_ ?_
    · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact h1 _ hp1 _ (mul_ne_zero (side_ne_zero b) hp2.1.ne')
        (by rw [abs_side_mul, abs_of_pos hp2.1]; exact hp2.2)
    · obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hδ hε)
      rw [lt_min_iff] at ht
      refine ⟨_, ⟨(w.re, t), ⟨right_mem_uIcc, ht0, ht.1⟩, rfl⟩, ?_⟩
      have := h2 t ht0 ht.2
      rwa [eq_point hj] at this
  refine ⟨δ, hδ, fun t ht0 ht => ?_⟩
  rw [eq_point hz]
  exact h3 ⟨(z.re, t), ⟨left_mem_uIcc, ht0, ht⟩, rfl⟩

end GraphSegment

end TopComb
