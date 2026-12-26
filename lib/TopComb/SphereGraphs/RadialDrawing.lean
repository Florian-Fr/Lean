module

public import TopComb.Planar.Drawing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.Algebra.Order.Group

/-!
# Drawings with straight radii near the vertices

A drawing of a multigraph in the plane with arbitrary continuous arcs is changed near the vertices.
Let every vertex `v` have a disc with radius `r v`, let the discs of different vertices be disjoint,
and let every edge have two parameters `cut e false < cut e true` at which it is on the circles of
its first and its second end, such that between these parameters it is outside all discs. The part
of the edge before the first and the part after the second parameter are replaced by radii of the
two discs. The result is again a drawing: `TopComb.GraphDrawing.RadialCut.drawing`.

* `TopComb.GraphDrawing.RadialCut.eq_or_exists_of_mem_support`: inside the disc of a vertex the new
  drawing consists of the vertex and the open radii.
* `TopComb.GraphDrawing.RadialCut.radius_mem_interior`: these radii belong to the interiors of the
  edges.
* `TopComb.GraphDrawing.RadialCut.exists_radius_of_mem_image`: the parts of the new edges near their
  ends are these radii.
-/

@[expose] public section

open Set Topology unitInterval AffineMap

noncomputable section

namespace TopComb

universe u v

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

namespace GraphDrawing

/-- The parameter of the first end (`false`) and of the second end (`true`) of an edge. -/
def endParam (d : Bool) : I := if d then 1 else 0

/-- Discs around the vertices of a drawing and, for every edge, the parameters at which it leaves
the disc of its first end and enters the disc of its second end. -/
structure RadialCut (D : GraphDrawing ends ℂ) where
  /-- The radius of the disc of a vertex. -/
  r : V → ℝ
  /-- The two parameters of an edge. -/
  cut : E → Bool → I
  r_pos : ∀ v, 0 < r v
  add_lt_dist : ∀ v w, v ≠ w → r v + r w < dist (D.point v) (D.point w)
  cut_pos : ∀ e, 0 < cut e false
  cut_lt_cut : ∀ e, cut e false < cut e true
  cut_lt_one : ∀ e, cut e true < 1
  dist_cut : ∀ e d v, D.arc e (endParam d) = D.point v →
    dist (D.arc e (cut e d)) (D.point v) = r v
  lt_dist : ∀ e, ∀ t ∈ Ioo (cut e false) (cut e true), ∀ v, r v < dist (D.arc e t) (D.point v)

namespace RadialCut

variable {D : GraphDrawing ends ℂ} (C : RadialCut D)

theorem cut_mem (e : E) (d : Bool) : C.cut e d ∈ Ioo (0 : I) 1 := by
  cases d
  · exact ⟨C.cut_pos e, (C.cut_lt_cut e).trans (C.cut_lt_one e)⟩
  · exact ⟨(C.cut_pos e).trans (C.cut_lt_cut e), C.cut_lt_one e⟩

/-- The point `s` of the radius of an end of an edge; `s = 0` is the vertex, `s = 1` the point on
the circle. -/
def radius (e : E) (d : Bool) (s : ℝ) : ℂ :=
  lineMap (D.arc e (endParam d)) (D.arc e (C.cut e d)) s

/-- The parameter of the new edge that belongs to the point `s` of the radius. -/
def param (e : E) (d : Bool) (s : ℝ) : ℝ :=
  if d then 1 - (1 - C.cut e true) * s else C.cut e false * s

/-- The new curve of an edge. -/
def arcFun (e : E) (t : I) : ℂ :=
  if t ≤ C.cut e false then C.radius e false (t / C.cut e false)
  else if C.cut e true ≤ t then C.radius e true ((1 - t) / (1 - C.cut e true))
  else D.arc e t

theorem continuous_arcFun (e : E) : Continuous (C.arcFun e) := by
  have h0 : (0 : ℝ) < C.cut e false := C.cut_pos e
  have h1 : (C.cut e true : ℝ) < 1 := C.cut_lt_one e
  have h2 : (C.cut e false : ℝ) < C.cut e true := C.cut_lt_cut e
  refine Continuous.if_le ?_ (Continuous.if_le ?_ (D.arc e).continuous continuous_const
    continuous_id ?_) continuous_id continuous_const ?_
  · unfold radius
    simp only [lineMap_apply_module']
    fun_prop
  · unfold radius
    simp only [lineMap_apply_module']
    fun_prop
  · rintro t ht
    rw [← show C.cut e true = t from ht, div_self (sub_pos.2 h1).ne', radius, lineMap_apply_one]
  · rintro t ht
    rw [show t = C.cut e false from ht, ite_eq_right (not_le.2 (C.cut_lt_cut e)), div_self h0.ne',
      radius, lineMap_apply_one]

theorem arcFun_zero (e : E) : C.arcFun e 0 = D.arc e 0 := by
  simp [arcFun, (C.cut_pos e).le, radius, endParam]

theorem arcFun_one (e : E) : C.arcFun e 1 = D.arc e 1 := by
  have h1 : ¬(1 : I) ≤ C.cut e false := not_le.2 (C.cut_mem e false).2
  simp [arcFun, h1, (C.cut_lt_one e).le, radius, endParam]

/-- A point of a new edge is on a radius or, outside of the discs, on the old edge. -/
theorem arcFun_cases (e : E) {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    (∃ d, ∃ s ∈ Ioc (0 : ℝ) 1, (t : ℝ) = C.param e d s ∧ C.arcFun e t = C.radius e d s) ∨
      t ∈ Ioo (C.cut e false) (C.cut e true) ∧ C.arcFun e t = D.arc e t := by
  have h0 : (0 : ℝ) < C.cut e false := C.cut_pos e
  have h1 : (C.cut e true : ℝ) < 1 := C.cut_lt_one e
  have h2 : (0 : ℝ) < t := ht.1
  have h3 : (t : ℝ) < 1 := ht.2
  by_cases h4 : t ≤ C.cut e false
  · refine Or.inl ⟨false, t / C.cut e false, ⟨div_pos h2 h0, (div_le_one h0).2 h4⟩, ?_, ?_⟩
    · simp only [param, Bool.false_eq_true, ite_false]
      field_simp
    · simp only [arcFun, h4, ite_true]
  · by_cases h5 : C.cut e true ≤ t
    · have h6 : (C.cut e true : ℝ) ≤ t := h5
      have h7 := sub_pos.2 h1
      refine Or.inl ⟨true, (1 - t) / (1 - C.cut e true), ⟨div_pos (sub_pos.2 h3) h7,
        (div_le_one h7).2 (by linarith)⟩, ?_, ?_⟩
      · simp only [param, ite_true]
        rw [mul_div_cancel₀ _ h7.ne', sub_sub_cancel]
      · simp only [arcFun, h4, h5, ite_true, ite_false]
    · exact Or.inr ⟨⟨not_le.1 h4, not_le.1 h5⟩, by simp only [arcFun, h4, h5, ite_false]⟩

theorem dist_radius {e : E} {d : Bool} {v : V} (hv : D.arc e (endParam d) = D.point v) {s : ℝ}
    (hs : 0 ≤ s) : dist (C.radius e d s) (D.point v) = s * C.r v := by
  rw [radius, ← hv, dist_lineMap_left, Real.norm_of_nonneg hs, hv, dist_comm, C.dist_cut e d v hv]

theorem exists_vertex (e : E) (d : Bool) : ∃ v, D.arc e (endParam d) = D.point v := by
  obtain ⟨v, -, hv⟩ := D.exists_mem_ends e (t := endParam d) (by cases d <;> simp [endParam])
  exact ⟨v, hv.symm⟩

/-- A point in the closed discs of two vertices. -/
theorem eq_of_dist_le {y : ℂ} {v w : V} (hv : dist y (D.point v) ≤ C.r v)
    (hw : dist y (D.point w) ≤ C.r w) : v = w := by
  by_contra h
  have h1 := C.add_lt_dist v w h
  have h2 := dist_triangle_left (D.point v) (D.point w) y
  linarith

theorem radius_injective {e e' : E} {d d' : Bool} {s s' : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hs' : s' ∈ Ioc (0 : ℝ) 1) (h : C.radius e d s = C.radius e' d' s') :
    e = e' ∧ d = d' ∧ s = s' := by
  obtain ⟨v, hv⟩ := exists_vertex (D := D) e d
  obtain ⟨w, hw⟩ := exists_vertex (D := D) e' d'
  have h1 := C.dist_radius hv hs.1.le
  have h2 := C.dist_radius hw hs'.1.le
  have h3 := C.r_pos v
  have h4 := C.r_pos w
  obtain rfl : v = w := C.eq_of_dist_le (y := C.radius e d s)
    (h1.trans_le (by nlinarith [hs.2])) (h ▸ h2.trans_le (by nlinarith [hs'.2]))
  have h5 : s = s' := mul_right_cancel₀ h3.ne' (h1.symm.trans (h ▸ h2))
  subst h5
  have h6 : D.arc e (C.cut e d) = D.arc e' (C.cut e' d') := by
    rw [radius, radius, hv, hw, lineMap_apply_module', lineMap_apply_module'] at h
    exact sub_left_injective (smul_right_injective ℂ hs.1.ne' (add_left_injective _ h))
  have h7 : e = e' := by
    by_contra h7
    exact D.arc_ne_arc e e' h7 _ (C.cut_mem e d) _ (C.cut_mem e' d') h6
  subst h7
  have h8 := D.arc_injOn e (C.cut_mem e d) (C.cut_mem e d') h6
  refine ⟨rfl, ?_, rfl⟩
  cases d <;> cases d'
  · rfl
  · exact absurd h8 (C.cut_lt_cut e).ne
  · exact absurd h8 (C.cut_lt_cut e).ne'
  · rfl

theorem radius_ne_arc {e e' : E} {d : Bool} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {t : I}
    (ht : t ∈ Ioo (C.cut e' false) (C.cut e' true)) : C.radius e d s ≠ D.arc e' t := by
  intro h
  obtain ⟨v, hv⟩ := exists_vertex (D := D) e d
  have h1 := C.dist_radius hv hs.1.le
  have h2 := C.lt_dist e' t ht v
  rw [h] at h1
  nlinarith [C.r_pos v, hs.2]

theorem radius_ne_point {e : E} {d : Bool} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (w : V) :
    C.radius e d s ≠ D.point w := by
  intro h
  obtain ⟨v, hv⟩ := exists_vertex (D := D) e d
  have h1 := C.dist_radius hv hs.1.le
  have h3 := C.r_pos v
  obtain rfl : v = w := C.eq_of_dist_le (y := C.radius e d s)
    (h1.trans_le (by nlinarith [hs.2])) (by rw [h, dist_self]; exact (C.r_pos w).le)
  rw [h, dist_self] at h1
  exact (mul_pos hs.1 h3).ne h1

theorem Ioo_cut_subset (e : E) : Ioo (C.cut e false) (C.cut e true) ⊆ Ioo 0 1 :=
  Ioo_subset_Ioo (C.cut_pos e).le (C.cut_lt_one e).le

theorem arcFun_injective {e e' : E} {t t' : I} (ht : t ∈ Ioo (0 : I) 1) (ht' : t' ∈ Ioo (0 : I) 1)
    (h : C.arcFun e t = C.arcFun e' t') : e = e' ∧ t = t' := by
  rcases C.arcFun_cases e ht with ⟨d, s, hs, h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases C.arcFun_cases e' ht' with ⟨d', s', hs', h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] at h
  · obtain ⟨rfl, rfl, rfl⟩ := C.radius_injective hs hs' h
    exact ⟨rfl, Subtype.ext (h1.trans h3.symm)⟩
  · exact absurd h (C.radius_ne_arc hs h3)
  · exact absurd h.symm (C.radius_ne_arc hs' h1)
  · have h5 : e = e' := by
      by_contra h5
      exact D.arc_ne_arc e e' h5 _ (C.Ioo_cut_subset e h1) _ (C.Ioo_cut_subset e' h3) h
    subst h5
    exact ⟨rfl, D.arc_injOn e (C.Ioo_cut_subset e h1) (C.Ioo_cut_subset e h3) h⟩

/-- **The drawing with straight radii near the vertices.** -/
def drawing : GraphDrawing ends ℂ where
  point := D.point
  arc e := ⟨C.arcFun e, C.continuous_arcFun e⟩
  point_injective := D.point_injective
  arc_ends e := by
    simp only [ContinuousMap.coe_mk, arcFun_zero, arcFun_one]
    exact D.arc_ends e
  arc_injOn e _ ht _ ht' h := (C.arcFun_injective ht ht' h).2
  arc_ne_point e t ht v h := by
    rcases C.arcFun_cases e ht with ⟨d, s, hs, -, h2⟩ | ⟨h1, h2⟩
    · exact C.radius_ne_point hs v (h2.symm.trans h)
    · exact D.arc_ne_point e t ht v (h2.symm.trans h)
  arc_ne_arc e e' he t ht t' ht' h := he (C.arcFun_injective ht ht' h).1

/-- Inside the disc of a vertex the new drawing consists of the vertex and the open radii. -/
theorem eq_or_exists_of_mem_support {y : ℂ} (hy : y ∈ C.drawing.support univ) {v : V}
    (hv : dist y (D.point v) < C.r v) : y = D.point v ∨
      ∃ e d, D.arc e (endParam d) = D.point v ∧ ∃ s ∈ Ioo (0 : ℝ) 1, y = C.radius e d s := by
  rw [support_eq] at hy
  rcases hy with ⟨w, rfl⟩ | hy
  · refine Or.inl (congrArg D.point ?_)
    exact C.eq_of_dist_le (y := D.point w) (by rw [dist_self]; exact (C.r_pos w).le) hv.le
  · obtain ⟨e, -, t, ht, rfl⟩ := mem_iUnion₂.1 hy
    change dist (C.arcFun e t) _ < _ at hv
    rcases C.arcFun_cases e ht with ⟨d, s, hs, -, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨w, hw⟩ := exists_vertex (D := D) e d
      have h3 := C.dist_radius hw hs.1.le
      have h4 := C.r_pos w
      rw [h2] at hv
      obtain rfl : w = v := C.eq_of_dist_le (y := C.radius e d s)
        (h3.trans_le (by nlinarith [hs.2])) hv.le
      refine Or.inr ⟨e, d, hw, s, ⟨hs.1, ?_⟩, h2⟩
      rw [h3] at hv
      by_contra! h5
      nlinarith
    · rw [h2] at hv
      exact absurd hv (C.lt_dist e t h1 v).not_gt

theorem param_mem (e : E) (d : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    C.param e d s ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) < C.cut e false := C.cut_pos e
  have h1 : (C.cut e true : ℝ) < 1 := C.cut_lt_one e
  have h2 : (C.cut e false : ℝ) < C.cut e true := C.cut_lt_cut e
  obtain ⟨h3, h4⟩ := hs
  cases d
  · simp only [param, Bool.false_eq_true, ite_false]
    exact ⟨by positivity, by nlinarith⟩
  · simp only [param, ite_true]
    exact ⟨by nlinarith, by nlinarith⟩

/-- The open radii belong to the interiors of the new edges. -/
theorem radius_mem_interior (e : E) (d : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    C.radius e d s ∈ C.drawing.interior e := by
  have h0 : (0 : ℝ) < C.cut e false := C.cut_pos e
  have h1 : (C.cut e true : ℝ) < 1 := C.cut_lt_one e
  have h2 : (C.cut e false : ℝ) < C.cut e true := C.cut_lt_cut e
  have h3 := C.param_mem e d hs
  refine ⟨⟨C.param e d s, h3.1.le, h3.2.le⟩, ⟨h3.1, h3.2⟩, ?_⟩
  change C.arcFun e _ = _
  cases d
  · have h4 : (⟨C.param e false s, h3.1.le, h3.2.le⟩ : I) ≤ C.cut e false := by
      change C.param e false s ≤ C.cut e false
      simp only [param, Bool.false_eq_true, ite_false]
      nlinarith [hs.2]
    simp only [arcFun, h4, ite_true]
    simp [param, h0.ne']
  · have h5 : (C.cut e true : ℝ) ≤ C.param e true s := by
      simp only [param, ite_true]
      nlinarith [hs.2]
    have h4 : ¬(⟨C.param e true s, h3.1.le, h3.2.le⟩ : I) ≤ C.cut e false := by
      change ¬C.param e true s ≤ C.cut e false
      linarith
    have h6 : C.cut e true ≤ (⟨C.param e true s, h3.1.le, h3.2.le⟩ : I) := h5
    simp only [arcFun, h4, h6, ite_true, ite_false]
    simp [param, (sub_pos.2 h1).ne']

/-- The part of a new edge near an end. -/
def endPart (e : E) (d : Bool) : Set I :=
  if d then Ioo (C.cut e true) 1 else Ioo 0 (C.cut e false)

/-- The parts of the new edges near their ends are open radii. -/
theorem exists_radius_of_mem_image {e : E} {d : Bool} {y : ℂ}
    (hy : y ∈ C.drawing.arc e '' C.endPart e d) : ∃ s ∈ Ioo (0 : ℝ) 1, y = C.radius e d s := by
  have h0 : (0 : ℝ) < C.cut e false := C.cut_pos e
  have h1 : (C.cut e true : ℝ) < 1 := C.cut_lt_one e
  obtain ⟨t, ht, rfl⟩ := hy
  cases d
  · replace ht : t ∈ Ioo 0 (C.cut e false) := by simpa [endPart] using ht
    have h2 : (0 : ℝ) < t := ht.1
    refine ⟨t / C.cut e false, ⟨div_pos h2 h0, (div_lt_one h0).2 ht.2⟩, ?_⟩
    change C.arcFun e t = _
    simp only [arcFun, ht.2.le, ite_true]
  · replace ht : t ∈ Ioo (C.cut e true) 1 := by simpa [endPart] using ht
    have h2 : (t : ℝ) < 1 := ht.2
    have h3 : (C.cut e true : ℝ) < t := ht.1
    have h4 := sub_pos.2 h1
    refine ⟨(1 - t) / (1 - C.cut e true), ⟨div_pos (sub_pos.2 h2) h4,
      (div_lt_one h4).2 (by linarith)⟩, ?_⟩
    change C.arcFun e t = _
    simp only [arcFun, not_le.2 ((C.cut_lt_cut e).trans ht.1), ht.1.le, ite_true, ite_false]

end RadialCut

end GraphDrawing

end TopComb
