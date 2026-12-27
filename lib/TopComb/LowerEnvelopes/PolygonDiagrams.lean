module

public import Mathlib.Analysis.Convex.KreinMilman
public import TopComb.LowerEnvelopes.VertexCharging
public import TopComb.LowerEnvelopes.VertexStars

/-!
# The projection of the lower envelope of polygons in space

The lower envelope of a family of polygons in space is described by the planar diagram of the
function that assigns to a point of the plane the set of the lowest polygons above it. The vertices,
the edges and the polygons of this diagram are determined away from the walls.

The plane is decomposed into cells: two points are in the same cell if all walls have the
same signs there and the lowest polygons are the same. The cells are convex. If a cell avoids the
walls, then it lies in one face of the diagram. The closure of a cell contains an inner vertex or a
point of a wall.

## Main definitions

* `TopComb.LowerEnvelopes.PolygonFamily.SameCell S x y`: the points `x` and `y` are in one cell.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.mem_vertices_iff`: the vertices that lie on no wall.
* `TopComb.LowerEnvelopes.PolygonFamily.sameCell_add_smul`: the cells are convex.
* `TopComb.LowerEnvelopes.PolygonFamily.face_eq_of_sameCell`: a cell that avoids the walls lies in
  one face of the diagram.
* `TopComb.LowerEnvelopes.PolygonFamily.exists_mem_cellClosure`: the points in the closure.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.LowerEnvelopes.PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι} {x y : ℝ × ℝ}

/-! ### The diagram close to a point on no wall -/

theorem isClosed_dom (F : PolygonFamily ι κ) (i : ι) : IsClosed (F.dom i) := by
  have h : F.dom i = ⋂ e, {x | 0 ≤ F.wall i e x} := by
    ext x
    simp [dom]
  rw [h]
  exact isClosed_iInter fun e => isClosed_le continuous_const (F.continuous_wall i e)

/-- Close to `x` the lowest polygons are determined by the polygons that are present and lowest
at `x`. -/
theorem eventually_dom_iff [Finite κ] (hx : F.OffWalls S x) :
    ∀ᶠ y in 𝓝 x, F.OffWalls S y ∧ ∀ i ∈ S, (y ∈ F.dom i ↔ x ∈ F.dom i) := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, ∀ e, 0 < F.wall i e x * F.wall i e y := by
    refine (Filter.eventually_all_finset S).2 fun i hi => eventually_all.2 fun e => ?_
    have h2 : Continuous fun y => F.wall i e x * F.wall i e y :=
      continuous_const.mul (F.continuous_wall i e)
    exact continuousAt_const.eventually_lt h2.continuousAt (mul_self_pos.2 (hx i hi e))
  filter_upwards [h1] with y hy
  refine ⟨fun i hi e h => ?_, fun i hi => forall_congr' fun e => ?_⟩
  · have := hy i hi e
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hy i hi e) with h | h
    · exact iff_of_true h.2.le h.1.le
    · exact iff_of_false h.2.not_ge h.1.not_ge

theorem eventually_lowest_eq [Finite κ] (hx : F.OffWalls S x) :
    ∀ᶠ y in 𝓝 x, F.lowest S y =
      {i | i ∈ F.lowest S x ∧ ∀ j ∈ F.lowest S x, F.f i y ≤ F.f j y} := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, ∀ j ∈ S, F.f i x < F.f j x → F.f i y < F.f j y := by
    refine (Filter.eventually_all_finset S).2 fun i _ =>
      (Filter.eventually_all_finset S).2 fun j _ => ?_
    by_cases h : F.f i x < F.f j x
    · exact ((F.continuous_f i).continuousAt.eventually_lt (F.continuous_f j).continuousAt
        h).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' h
  filter_upwards [eventually_dom_iff hx, h1] with y hy hy1
  ext i
  constructor
  · rintro ⟨hi, hyi, hmin⟩
    have hxi := (hy.2 i hi).1 hyi
    refine ⟨⟨hi, hxi, fun j hj hxj => not_lt.1 fun h => ?_⟩, fun j hj =>
      hmin j hj.1 ((hy.2 j hj.1).2 hj.2.1)⟩
    exact (hy1 j hj i hi h).not_ge (hmin j hj ((hy.2 j hj).2 hxj))
  · rintro ⟨hi, hmin⟩
    refine ⟨hi.1, (hy.2 i hi.1).2 hi.2.1, fun j hj hyj => ?_⟩
    have hxj := (hy.2 j hj).1 hyj
    rcases (hi.2.2 j hj hxj).lt_or_eq with h | h
    · exact (hy1 i hi.1 j hj h).le
    · exact hmin j ⟨hj, hxj, fun k hk hxk => h ▸ hi.2.2 k hk hxk⟩

/-- The lowest polygons at a point `x + s d` close to `x` are given by the slopes. -/
theorem lowest_eq_minimizers {s : ℝ} (hs : 0 < s) {d : ℝ × ℝ}
    (h : F.lowest S (x + s • d) = {i | i ∈ F.lowest S x ∧ ∀ j ∈ F.lowest S x,
      F.f i (x + s • d) ≤ F.f j (x + s • d)}) :
    F.lowest S (x + s • d) = minimizers F.slope (F.lowest S x) d := by
  rw [h]
  ext i
  refine and_congr_right fun hi => forall₂_congr fun j hj => ?_
  rw [F.f_add, F.f_add, map_smul, map_smul, eq_of_mem_lowest hi hj, add_le_add_iff_left,
    smul_eq_mul, smul_eq_mul, mul_le_mul_iff_right₀ hs]

private theorem tendsto_add_smul (x d : ℝ × ℝ) :
    Tendsto (fun s : ℝ => x + s • d) (𝓝 0) (𝓝 x) := by
  have h : Continuous fun s : ℝ => x + s • d :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using h.tendsto 0

/-- **The vertices of the diagram that lie on no wall** are the points at which the gradients of the
lowest functions do not lie on a line. -/
theorem mem_vertices_iff [Finite κ] (hx : F.OffWalls S x) :
    x ∈ PlanarDiagram.vertices (F.lowest S) ↔ Spread F.slope (F.lowest S x) := by
  constructor
  · intro h
    by_contra h1
    simp only [Spread, not_forall, not_exists, not_and, not_not] at h1
    obtain ⟨d, hd, h1⟩ := h1
    refine h d hd ⟨_, eventually_lowest_eq hx, fun y hy s hys => ?_⟩
    simp only [Set.mem_ofPred_eq] at hy hys
    rw [hys, hy]
    ext i
    refine and_congr_right fun hi => forall₂_congr fun j hj => ?_
    rw [F.f_add, F.f_add, map_smul, map_smul, h1 i hi j hj, add_le_add_iff_right]
  · rintro h d hd ⟨U, hU, h1⟩
    obtain ⟨s, hs, hs0⟩ := ((((tendsto_add_smul x d).mono_left nhdsWithin_le_nhds).eventually
      hU).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h2 := eq_of_lowest_eq h (h1 x (mem_of_mem_nhds hU) s hs).symm
    have h3 : s • d = 0 := by simpa using h2.symm
    exact (smul_ne_zero (ne_of_gt hs0) hd) h3

/-- Close to a point on no wall the lowest polygons do not change if and only if their slopes
agree. -/
theorem mem_interiors_iff [Finite κ] (hx : F.OffWalls S x) :
    x ∈ PlanarDiagram.interiors (F.lowest S) ↔
      ∀ i ∈ F.lowest S x, ∀ j ∈ F.lowest S x, F.slope i = F.slope j := by
  constructor
  · intro h i hi j hj
    refine LinearMap.ext fun d => ?_
    obtain ⟨s, hs, hs0⟩ := ((((tendsto_add_smul x d).mono_left nhdsWithin_le_nhds).eventually
      h).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h1 := eq_of_mem_lowest (hs ▸ hi) (hs ▸ hj)
    rw [F.f_add, F.f_add, map_smul, map_smul, eq_of_mem_lowest hi hj] at h1
    exact mul_left_cancel₀ (ne_of_gt hs0) (add_left_cancel h1)
  · intro h
    refine (eventually_lowest_eq hx).mono fun y hy => ?_
    rw [hy]
    ext i
    refine ⟨fun hi => hi.1, fun hi => ⟨hi, fun j hj => ?_⟩⟩
    rw [← add_sub_cancel x y, F.f_add, F.f_add, eq_of_mem_lowest hi hj, h i hi j hj]

/-! ### Cells -/

/-- The points `x` and `y` are in the same cell: every wall has the same sign at `x` and `y`, and
the lowest polygons are the same. -/
def SameCell (F : PolygonFamily ι κ) (S : Finset ι) (x y : ℝ × ℝ) : Prop :=
  (∀ i ∈ S, ∀ e, SignType.sign (F.wall i e y) = SignType.sign (F.wall i e x)) ∧
    F.lowest S y = F.lowest S x

/-- The points that satisfy the weak inequalities for the cell of `x`. -/
def cellClosure (F : PolygonFamily ι κ) (S : Finset ι) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | (∀ i ∈ S, ∀ e, (0 ≤ F.wall i e x → 0 ≤ F.wall i e z) ∧
    (F.wall i e x ≤ 0 → F.wall i e z ≤ 0)) ∧
    ∀ i ∈ F.lowest S x, ∀ j ∈ S, x ∈ F.dom j → F.f i z ≤ F.f j z}

theorem SameCell.symm (h : F.SameCell S x y) : F.SameCell S y x :=
  ⟨fun i hi e => (h.1 i hi e).symm, h.2.symm⟩

theorem SameCell.mem_dom_iff (h : F.SameCell S x y) {i : ι} (hi : i ∈ S) :
    y ∈ F.dom i ↔ x ∈ F.dom i := forall_congr' fun e => by
  rw [← sign_nonneg_iff, h.1 i hi e, sign_nonneg_iff]

theorem SameCell.offWalls (h : F.SameCell S x y) (hx : F.OffWalls S x) : F.OffWalls S y :=
  fun i hi e h0 => hx i hi e (by rw [← sign_eq_zero_iff, ← h.1 i hi e, h0, sign_zero])

theorem SameCell.mem_cellClosure (h : F.SameCell S x y) : y ∈ F.cellClosure S x := by
  refine ⟨fun i hi e => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun i hi j hj hxj => ?_⟩
  · rwa [← sign_nonneg_iff, h.1 i hi e, sign_nonneg_iff]
  · rwa [← sign_nonpos_iff, h.1 i hi e, sign_nonpos_iff]
  · rw [← h.2] at hi
    exact hi.2.2 j hj ((h.mem_dom_iff hj).2 hxj)

theorem self_mem_cellClosure : x ∈ F.cellClosure S x :=
  SameCell.mem_cellClosure ⟨fun _ _ _ => rfl, rfl⟩

theorem wall_add_smul_sub (i : ι) (e : κ) (z : ℝ × ℝ) (s : ℝ) :
    F.wall i e (z + s • (x - z)) = (1 - s) * F.wall i e z + s * F.wall i e x := by
  have h := F.wall_add i e z (x - z)
  rw [add_sub_cancel] at h
  rw [F.wall_add, map_smul, smul_eq_mul, h]
  ring

theorem f_add_smul_sub (i : ι) (z : ℝ × ℝ) (s : ℝ) :
    F.f i (z + s • (x - z)) = (1 - s) * F.f i z + s * F.f i x := by
  have h := F.f_add i z (x - z)
  rw [add_sub_cancel] at h
  rw [F.f_add, map_smul, smul_eq_mul, h]
  ring

/-- **The cells are convex**: the segment from a point in the closure to a point of the cell lies in
the cell, except possibly for its first end. -/
theorem sameCell_add_smul {z : ℝ × ℝ} (hz : z ∈ F.cellClosure S x) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) : F.SameCell S x (z + s • (x - z)) := by
  have hs2 := sub_nonneg.2 hs1
  have h1 : ∀ i ∈ S, ∀ e, SignType.sign (F.wall i e (z + s • (x - z))) =
      SignType.sign (F.wall i e x) := by
    intro i hi e
    rw [wall_add_smul_sub]
    obtain ⟨h2, h3⟩ := hz.1 i hi e
    rcases lt_trichotomy (F.wall i e x) 0 with h | h | h
    · rw [sign_neg h, sign_eq_neg_one_iff]
      nlinarith [mul_nonneg hs2 (neg_nonneg.2 (h3 h.le)), mul_pos hs (neg_pos.2 h)]
    · rw [h, le_antisymm (h3 h.le) (h2 h.ge), mul_zero, mul_zero, add_zero]
    · rw [sign_pos h, sign_eq_one_iff]
      nlinarith [mul_nonneg hs2 (h2 h.le), mul_pos hs h]
  have h2 : ∀ i ∈ S, (z + s • (x - z) ∈ F.dom i ↔ x ∈ F.dom i) := fun i hi =>
    forall_congr' fun e => by rw [← sign_nonneg_iff, h1 i hi e, sign_nonneg_iff]
  refine ⟨h1, Set.ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hxi := (h2 i hi.1).1 hi.2.1
    obtain ⟨m, hm⟩ := exists_mem_lowest hi.1 hxi
    refine ⟨hi.1, hxi, fun j hj hxj => (?_ : F.f i x ≤ F.f m x).trans (hm.2.2 j hj hxj)⟩
    have h3 := hi.2.2 m hm.1 ((h2 m hm.1).2 hm.2.1)
    have h4 := hz.2 m hm i hi.1 hxi
    rw [f_add_smul_sub, f_add_smul_sub] at h3
    by_contra h5
    nlinarith [mul_nonneg hs2 (sub_nonneg.2 h4), mul_pos hs (sub_pos.2 (not_le.1 h5))]
  · refine ⟨hi.1, (h2 i hi.1).2 hi.2.1, fun j hj hj' => ?_⟩
    have hxj := (h2 j hj).1 hj'
    rw [f_add_smul_sub, f_add_smul_sub]
    exact add_le_add (mul_le_mul_of_nonneg_left (hz.2 i hi j hj hxj) hs2)
      (mul_le_mul_of_nonneg_left (hi.2.2 j hj hxj) hs.le)

/-- A cell that avoids the walls lies in one face of the diagram. -/
theorem face_eq_of_sameCell [Finite κ] (hx : F.OffWalls S x) (h : F.SameCell S x y) :
    PlanarDiagram.face (F.lowest S) y = PlanarDiagram.face (F.lowest S) x := by
  have hc : Continuous fun s : ℝ => y + s • (x - y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine PlanarDiagram.face_eq_of_isPreconnected
    (C := (fun s : ℝ => y + s • (x - y)) '' Set.Icc 0 1)
    (isPreconnected_Icc.image _ hc.continuousOn) ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have h1 : F.SameCell S x (y + s • (x - y)) := by
    rcases hs.1.eq_or_lt with h1 | h1
    · simpa [← h1] using h
    · exact sameCell_add_smul h.mem_cellClosure h1 hs.2
  dsimp only
  rw [mem_vertices_iff (h1.offWalls hx), mem_vertices_iff hx,
    mem_interiors_iff (h1.offWalls hx), mem_interiors_iff hx, h1.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! ### Points in the closure of a cell -/

theorem exists_wall_eq_zero (F : PolygonFamily ι κ) (i : ι) (e : κ) : ∃ z, F.wall i e z = 0 := by
  obtain ⟨q, v, w, -, -, h, -⟩ := exists_line_coordinates (F.linear_wall_ne_zero i e)
  exact ⟨_, h 0 0⟩

/-- The closure of a cell with no polygon above it contains a point of a wall. -/
private theorem exists_mem_wall_of_lowest_eq_empty [Finite κ] [Nonempty κ] (hS : S.Nonempty)
    (h0 : F.lowest S x = ∅) : ∃ y ∈ F.cellClosure S x, ∃ i ∈ S, ∃ e, F.wall i e y = 0 := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨l, hl⟩ := hS
  obtain ⟨e₀⟩ := ‹Nonempty κ›
  obtain ⟨z, hz⟩ := F.exists_wall_eq_zero l e₀
  by_cases hx : ∃ i ∈ S, ∃ e, F.wall i e x = 0
  · exact ⟨x, self_mem_cellClosure, hx⟩
  simp only [not_exists, not_and] at hx
  set T : Finset (ι × κ) := (S ×ˢ Finset.univ).filter fun q =>
    F.wall q.1 q.2 x * F.wall q.1 q.2 z ≤ 0 with hT
  let τ : ι × κ → ℝ := fun q => F.wall q.1 q.2 x / (F.wall q.1 q.2 x - F.wall q.1 q.2 z)
  obtain ⟨q, hq, hmin⟩ := T.exists_min_image τ ⟨(l, e₀), by simp [hT, hl, hz]⟩
  have hTm : ∀ q, q ∈ T ↔ q.1 ∈ S ∧ F.wall q.1 q.2 x * F.wall q.1 q.2 z ≤ 0 := by
    intro q
    simp [hT]
  -- the crossing times
  have hτ : ∀ q ∈ T, 0 < τ q ∧ τ q ≤ 1 ∧
      F.wall q.1 q.2 x - τ q * (F.wall q.1 q.2 x - F.wall q.1 q.2 z) = 0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := (hTm q).1 hq
    rcases lt_or_gt_of_ne (hx q.1 h1 q.2) with h3 | h3
    · have h4 : 0 ≤ F.wall q.1 q.2 z := by
        by_contra h4
        exact h2.not_gt (mul_pos_of_neg_of_neg h3 (not_le.1 h4))
      have h5 : F.wall q.1 q.2 x - F.wall q.1 q.2 z < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg h3 h5, (div_le_one_of_neg h5).2 (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ h5.ne, sub_self]
    · have h4 : F.wall q.1 q.2 z ≤ 0 := by
        by_contra h4
        exact h2.not_gt (mul_pos h3 (not_le.1 h4))
      have h5 : 0 < F.wall q.1 q.2 x - F.wall q.1 q.2 z := by linarith
      refine ⟨div_pos h3 h5, (div_le_one h5).2 (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ h5.ne', sub_self]
  obtain ⟨t0, t1, t2⟩ := hτ q hq
  have hval : ∀ i e, F.wall i e (x + τ q • (z - x)) =
      (1 - τ q) * F.wall i e x + τ q * F.wall i e z := fun i e => wall_add_smul_sub i e x (τ q)
  refine ⟨x + τ q • (z - x), ⟨fun i hi e => ?_, fun i hi => by simp [h0] at hi⟩, q.1,
    ((hTm q).1 hq).1, q.2, by rw [hval]; linarith⟩
  rw [hval]
  have h1 := sub_nonneg.2 t1
  by_cases h2 : (i, e) ∈ T
  · obtain ⟨-, -, h3⟩ := hτ _ h2
    have h4 := hmin _ h2
    dsimp only at h3
    have h5 := (hTm _).1 h2
    dsimp only at h5
    constructor
    · intro h6
      have h7 : 0 < F.wall i e x := h6.lt_of_ne (Ne.symm (hx i hi e))
      have h8 : F.wall i e z ≤ 0 := by
        by_contra h8
        exact h5.2.not_gt (mul_pos h7 (not_le.1 h8))
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (h8.trans h7.le))]
    · intro h6
      have h7 : F.wall i e x < 0 := h6.lt_of_ne (hx i hi e)
      have h8 : 0 ≤ F.wall i e z := by
        by_contra h8
        exact h5.2.not_gt (mul_pos_of_neg_of_neg h7 (not_le.1 h8))
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (h7.le.trans h8))]
  · have h3 : 0 < F.wall i e x * F.wall i e z := by
      by_contra h3
      exact h2 ((hTm _).2 ⟨hi, not_lt.1 h3⟩)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with h4 | h4
    · exact ⟨fun _ => add_nonneg (mul_nonneg h1 h4.1.le) (mul_nonneg t0.le h4.2.le),
        fun h5 => absurd h5 h4.1.not_ge⟩
    · exact ⟨fun h5 => absurd h5 h4.1.not_ge, fun _ => by
        nlinarith [mul_nonneg h1 (neg_nonneg.2 h4.1.le), mul_nonneg t0.le (neg_nonneg.2 h4.2.le)]⟩

theorem isClosed_cellClosure : IsClosed (F.cellClosure S x) := by
  have h : F.cellClosure S x =
      (⋂ i ∈ S, ⋂ e, ({z | 0 ≤ F.wall i e x → 0 ≤ F.wall i e z} ∩
        {z | F.wall i e x ≤ 0 → F.wall i e z ≤ 0})) ∩
      ⋂ i ∈ F.lowest S x, ⋂ j ∈ S, {z | x ∈ F.dom j → F.f i z ≤ F.f j z} := by
    ext z
    simp only [cellClosure, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine IsClosed.inter (isClosed_biInter fun i _ => isClosed_iInter fun e => IsClosed.inter ?_ ?_)
    (isClosed_biInter fun i _ => isClosed_biInter fun j _ => ?_)
  · by_cases h1 : 0 ≤ F.wall i e x
    · simpa [h1] using isClosed_le continuous_const (F.continuous_wall i e)
    · simp [h1]
  · by_cases h1 : F.wall i e x ≤ 0
    · simpa [h1] using isClosed_le (F.continuous_wall i e) continuous_const
    · simp [h1]
  · by_cases h1 : x ∈ F.dom j
    · simpa [h1] using isClosed_le (F.continuous_f i) (F.continuous_f j)
    · simp [h1]

/-- An extreme point of the closure of a cell that lies on no wall is a vertex. -/
private theorem spread_of_mem_extremePoints [Finite κ]
    (hy : y ∈ (F.cellClosure S x).extremePoints ℝ) (hyw : F.OffWalls S y) :
    Spread F.slope (F.lowest S y) := by
  obtain ⟨hyc, hye⟩ := mem_extremePoints.1 hy
  by_contra h1
  simp only [Spread, not_forall, not_exists, not_and, not_not] at h1
  obtain ⟨d, hd, h1⟩ := h1
  -- the signs of the walls at `x` and `y` agree
  have hdom : ∀ i ∈ S, (y ∈ F.dom i ↔ x ∈ F.dom i) := by
    refine fun i hi => forall_congr' fun e => ⟨fun h2 => ?_, (hyc.1 i hi e).1⟩
    by_contra h3
    exact hyw i hi e (le_antisymm ((hyc.1 i hi e).2 (not_le.1 h3).le) h2)
  have hlow : ∀ i ∈ F.lowest S x, i ∈ F.lowest S y := fun i hi =>
    ⟨hi.1, (hdom i hi.1).2 hi.2.1, fun j hj hyj => hyc.2 i hi j hj ((hdom j hj).1 hyj)⟩
  have h2 : ∀ d' : ℝ × ℝ, (∀ i ∈ F.lowest S y, ∀ j ∈ F.lowest S y,
      F.slope i d' = F.slope j d') → ∀ᶠ s in 𝓝 (0 : ℝ), y + s • d' ∈ F.cellClosure S x := by
    intro d' hd'
    have h3 : ∀ᶠ z in 𝓝 y, ∀ i ∈ S, ∀ e, 0 < F.wall i e y * F.wall i e z := by
      refine (Filter.eventually_all_finset S).2 fun i hi => eventually_all.2 fun e => ?_
      have h2 : Continuous fun z => F.wall i e y * F.wall i e z :=
        continuous_const.mul (F.continuous_wall i e)
      exact continuousAt_const.eventually_lt h2.continuousAt (mul_self_pos.2 (hyw i hi e))
    filter_upwards [(tendsto_add_smul y d').eventually (h3.and ((eventually_dom_iff hyw).and
      (eventually_lowest_eq hyw)))] with s hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    refine ⟨fun i hi e => ⟨fun h4 => ?_, fun h4 => ?_⟩, fun i hi j hj hxj => ?_⟩
    · have h5 : 0 < F.wall i e y := ((hyc.1 i hi e).1 h4).lt_of_ne (Ne.symm (hyw i hi e))
      exact (pos_of_mul_pos_right (hs1 i hi e) h5.le).le
    · have h5 : F.wall i e y < 0 := ((hyc.1 i hi e).2 h4).lt_of_ne (hyw i hi e)
      have h6 := hs1 i hi e
      by_contra h7
      nlinarith [not_le.1 h7]
    · have h5 : i ∈ F.lowest S (y + s • d') := by
        rw [hs3]
        refine ⟨hlow i hi, fun k hk => ?_⟩
        rw [F.f_add, F.f_add, map_smul, map_smul, eq_of_mem_lowest (hlow i hi) hk,
          hd' i (hlow i hi) k hk]
      exact h5.2.2 j hj ((hs2.2 j hj).2 ((hdom j hj).2 hxj))
  have h3 := h2 (-d) fun i hi j hj => by rw [map_neg, map_neg, h1 i hi j hj]
  obtain ⟨s, ⟨hs, hs'⟩, hs0⟩ := ((((h2 d h1).and h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have h4 := hye _ hs _ hs' ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext <;> simp <;> ring⟩
  have h5 : s • d = 0 := by simpa using h4
  exact (smul_ne_zero (ne_of_gt hs0) hd) h5

/-- **The closure of a cell** contains a point of a wall or an inner
vertex. -/
theorem exists_mem_cellClosure [Finite κ] [Nonempty κ] (hS : S.Nonempty) :
    ∃ y ∈ F.cellClosure S x, (∃ i ∈ S, ∃ e, F.wall i e y = 0) ∨
      (F.OffWalls S y ∧ Spread F.slope (F.lowest S y)) := by
  rcases (F.lowest S x).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · obtain ⟨y, hy, h⟩ := exists_mem_wall_of_lowest_eq_empty hS h0
    exact ⟨y, hy, Or.inl h⟩
  · have h1 : F.cellClosure S x ⊆ F.dom i := fun z hz e => (hz.1 i hi.1 e).1 (hi.2.1 e)
    have h2 : IsCompact (F.cellClosure S x) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_cellClosure ((F.isBounded_dom i).subset h1)
    obtain ⟨y, hy⟩ := h2.extremePoints_nonempty ⟨x, self_mem_cellClosure⟩
    refine ⟨y, hy.1, ?_⟩
    by_cases hyw : ∃ i ∈ S, ∃ e, F.wall i e y = 0
    · exact Or.inl hyw
    · simp only [not_exists, not_and] at hyw
      exact Or.inr ⟨hyw, spread_of_mem_extremePoints hy hyw⟩

end TopComb.LowerEnvelopes.PolygonFamily
