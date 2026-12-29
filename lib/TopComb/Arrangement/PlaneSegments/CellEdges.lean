module

public import Mathlib.Topology.Separation.Connected
public import TopComb.Arrangement.PlaneSegments.CellFaces
public import TopComb.Planar.FiveColorPlane
public import TopComb.Planar.StraightLineDrawings

@[expose] public section

/-!
# Edges and vertices on the boundary of a cell

Let `C` be a cell of `n` segments in `ℂ` that are graphs. The corners in the closure of `C` and the
pieces of the segments between consecutive corners form a graph with a straight drawing in the
plane. Since a planar graph with `v` vertices has at most `3 v` edges, the number of edges on the
boundary of `C` is at most three times the number of these corners, and a corner is a vertex of the
arrangement or an end of a segment.

## Main result

* `TopComb.GraphSegment.ncard_boundaryEdges_le`: **a cell with `v` vertices on the boundary has at
  most `3 (v + 2 n)` edges on the boundary.**
-/

noncomputable section

open Set Topology Complex Filter

namespace TopComb.GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z v w : ℂ} {C F : Set ℂ} {b : Bool}

/-- The corners in the closure of `C`, two of them adjacent if some regular point of the segments
is between them without another corner in between. -/
def cornerGraph (S : ι → GraphSegment) (C : Set ℂ) :
    SimpleGraph ↥(corners S ∩ closure C) :=
  SimpleGraph.fromRel fun v w =>
    ∃ x, IsRegular S x ∧ IsAdjacentCorner S x true v ∧ IsAdjacentCorner S x false w

theorem IsAdjacentCorner.re_lt (h : IsAdjacentCorner S x true v) : v.re < x.re := by
  obtain ⟨-, -, -, -, h, -⟩ := h
  simp only [side, Bool.cond_true] at h
  linarith

theorem IsAdjacentCorner.lt_re (h : IsAdjacentCorner S x false v) : x.re < v.re := by
  obtain ⟨-, -, -, -, h, -⟩ := h
  simp only [side, Bool.cond_false] at h
  linarith

/-- Both adjacent corners of a regular point are on every segment through the point. -/
theorem IsAdjacentCorner.mem (h : IsAdjacentCorner S x b v) (hx : IsRegular S x)
    (hi : x ∈ (S i).toSet) : v ∈ (S i).toSet := by
  obtain ⟨j, hxj, hvj, hv, h1, h2⟩ := h
  have hev := hx.eval_eq hxj hi
  refine ⟨?_, ?_, hvj.2.2.trans (hev _)⟩
  · by_contra! hlt
    have h3 : (S i).point (S i).left ∈ (S j).toSet :=
      ⟨hvj.1.trans hlt.le, hi.1.trans hxj.2.1, (hev _).symm⟩
    exact hlt.ne' (congrArg re (h2 _ (point_left_mem_corners i) h3
      (mem_uIcc.2 (Or.inl ⟨hlt.le, hi.1⟩))))
  · by_contra! hlt
    have h3 : (S i).point (S i).right ∈ (S j).toSet :=
      ⟨hxj.1.trans hi.2.1, hlt.le.trans hvj.2.1, (hev _).symm⟩
    exact hlt.ne (congrArg re (h2 _ (point_right_mem_corners i) h3
      (mem_uIcc.2 (Or.inr ⟨hi.2.1, hlt.le⟩))))

/-- Between a regular point and an adjacent corner there is no other corner. -/
theorem IsAdjacentCorner.eq_of_mem (h : IsAdjacentCorner S x b v) (hx : IsRegular S x)
    (hi : x ∈ (S i).toSet) (hw : w ∈ corners S) (hwi : w ∈ (S i).toSet)
    (hm : w.re ∈ uIcc v.re x.re) : w = v := by
  have hvi := h.mem hx hi
  obtain ⟨j, hxj, hvj, hv, h1, h2⟩ := h
  refine h2 w hw ⟨?_, ?_, hwi.2.2.trans (hx.eval_eq hi hxj _)⟩ hm
  · rcases mem_uIcc.1 hm with h' | h'
    exacts [hvj.1.trans h'.1, hxj.1.trans h'.1]
  · rcases mem_uIcc.1 hm with h' | h'
    exacts [h'.2.trans hxj.2.1, h'.2.trans hvj.2.1]

variable [Finite ι]

/-- A regular point has an adjacent corner on each side, in the closure of its face. -/
theorem exists_isAdjacentCorner (hx : IsRegular S x) (b : Bool) :
    ∃ v, IsAdjacentCorner S x b v ∧ v ∈ closure (SetArrangement.face (sets S) x) := by
  obtain ⟨i, hi⟩ := mem_carrier.1 hx.1
  have hlt := hx.lt_re hi
  obtain ⟨v, ⟨hv, hvi, hvx⟩, hmin⟩ := exists_min_image
    {v | v ∈ corners S ∧ v ∈ (S i).toSet ∧ 0 < side b * (x.re - v.re)}
    (fun v => side b * (x.re - v.re)) (finite_corners.subset fun v hv => hv.1) (by
      cases b
      · exact ⟨_, point_right_mem_corners i, point_mem (S i).left_le_right le_rfl,
          by simp only [side, Bool.cond_false, point_re]; linarith⟩
      · exact ⟨_, point_left_mem_corners i, point_mem le_rfl (S i).left_le_right,
          by simp only [side, Bool.cond_true, point_re]; linarith⟩)
  have hno : ∀ v' ∈ corners S, v' ∈ (S i).toSet → v'.re ∈ uIcc v.re x.re → v' = v := by
    intro v' hv' hvi' hm
    have hne : v'.re ≠ x.re := fun h => hx.2 (eq_of_re_eq hvi' hi h ▸ hv')
    refine eq_of_re_eq hvi' hvi ?_
    have h1 := hmin v' ⟨hv', hvi', ?_⟩
    · cases b <;> simp only [side, Bool.cond_false, Bool.cond_true] at h1 hvx <;>
        rcases mem_uIcc.1 hm with h | h <;> linarith
    · cases b <;> simp only [side, Bool.cond_false, Bool.cond_true] at hvx ⊢ <;>
        rcases mem_uIcc.1 hm with h | h <;>
          rcases hne.lt_or_gt with h' | h' <;> linarith
  refine ⟨v, ⟨i, hi, hvi, hv, hvx, hno⟩, ?_⟩
  -- the points between are linked to `x`
  have h1 : Continuous fun t : ℝ => (S i).point (v.re + t * (x.re - v.re)) :=
    (S i).continuous_point.comp (by fun_prop)
  have h2 : Tendsto (fun t : ℝ => (S i).point (v.re + t * (x.re - v.re))) (𝓝[>] 0) (𝓝 v) := by
    have h3 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_mul, add_zero, ← eq_point hvi] at h3
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  set y := (S i).point (v.re + t * (x.re - v.re)) with hy
  have hyre : y.re = v.re + t * (x.re - v.re) := rfl
  have hbet : y.re ∈ uIcc v.re x.re := by
    rw [hyre, mem_uIcc]
    rcases le_total v.re x.re with h | h
    · left; constructor <;> nlinarith [ht.1, ht.2]
    · right; constructor <;> nlinarith [ht.1, ht.2]
  have hyi : y ∈ (S i).toSet := by
    rcases mem_uIcc.1 hbet with h | h
    exacts [point_mem (hvi.1.trans h.1) (h.2.trans hi.2.1),
      point_mem (hi.1.trans h.1) (h.2.trans hvi.2.1)]
  have hl : Linked S y x := by
    refine ⟨i, hyi, hi, fun v' hv' hvi' hm => ?_⟩
    have h3 := hno v' hv' hvi' (uIcc_subset_uIcc hbet right_mem_uIcc hm)
    rw [h3, hyre, mem_uIcc] at hm
    have h4 : v.re ≠ x.re := fun h => hx.2 (eq_of_re_eq hvi hi h ▸ hv)
    rcases h4.lt_or_gt with h5 | h5 <;> rcases hm with hm | hm <;> nlinarith [ht.1, ht.2]
  exact hl.mem_face hx

omit [Finite ι] in
/-- The properties of adjacent corners in the graph. -/
private theorem exists_regular_of_adj {v w : ↥(corners S ∩ closure C)}
    (h : (cornerGraph S C).Adj v w) : ∃ i x, IsRegular S x ∧ x ∈ (S i).toSet ∧
      v.1 ∈ (S i).toSet ∧ w.1 ∈ (S i).toSet ∧ x.re ∈ uIcc v.1.re w.1.re ∧
      ((IsAdjacentCorner S x true v.1 ∧ IsAdjacentCorner S x false w.1) ∨
        (IsAdjacentCorner S x true w.1 ∧ IsAdjacentCorner S x false v.1)) := by
  rw [cornerGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ <;> obtain ⟨i, hi⟩ := mem_carrier.1 hx.1
  · exact ⟨i, x, hx, hi, h1.mem hx hi, h2.mem hx hi,
      mem_uIcc.2 (Or.inl ⟨h1.re_lt.le, h2.lt_re.le⟩), Or.inl ⟨h1, h2⟩⟩
  · exact ⟨i, x, hx, hi, h2.mem hx hi, h1.mem hx hi,
      mem_uIcc.2 (Or.inr ⟨h1.re_lt.le, h2.lt_re.le⟩), Or.inr ⟨h1, h2⟩⟩

omit [Finite ι] in
/-- A point on the segment of an edge of the graph is an end of the edge, or it is regular and its
adjacent corners are the ends of the edge. -/
private theorem eq_or_isAdjacentCorner {v w : ↥(corners S ∩ closure C)}
    (h : (cornerGraph S C).Adj v w) (hz : z ∈ segment ℝ v.1 w.1) :
    z = v.1 ∨ z = w.1 ∨ (IsRegular S z ∧
      ((IsAdjacentCorner S z true v.1 ∧ IsAdjacentCorner S z false w.1) ∨
        (IsAdjacentCorner S z true w.1 ∧ IsAdjacentCorner S z false v.1))) := by
  have key {i : ι} {v w x : ℂ} (hx : IsRegular S x) (hi : x ∈ (S i).toSet)
      (h1 : IsAdjacentCorner S x true v) (h2 : IsAdjacentCorner S x false w)
      (hz : z ∈ segment ℝ v w) : z = v ∨ z = w ∨
        (IsRegular S z ∧ IsAdjacentCorner S z true v ∧ IsAdjacentCorner S z false w) := by
    have hvi := h1.mem hx hi
    have hwi := h2.mem hx hi
    have hzi := (convex_toSet _).segment_subset hvi hwi hz
    have hre := CellOrder.re_mem_uIcc_of_mem_segment hz
    have hvx := h1.re_lt
    have hxw := h2.lt_re
    rw [uIcc_of_le (hvx.trans hxw).le] at hre
    have hno : ∀ u ∈ corners S, u ∈ (S i).toSet → u.re ∈ Icc v.re w.re → u = v ∨ u = w := by
      intro u hu hui hm
      rcases le_total u.re x.re with h' | h'
      · exact Or.inl (h1.eq_of_mem hx hi hu hui (mem_uIcc.2 (Or.inl ⟨hm.1, h'⟩)))
      · exact Or.inr (h2.eq_of_mem hx hi hu hui (mem_uIcc.2 (Or.inr ⟨h', hm.2⟩)))
    by_cases hzc : z ∈ corners S
    · rcases hno z hzc hzi hre with h' | h'
      exacts [Or.inl h', Or.inr (Or.inl h')]
    · have hvc : v ∈ corners S := by obtain ⟨-, -, -, h, -⟩ := h1; exact h
      have hwc : w ∈ corners S := by obtain ⟨-, -, -, h, -⟩ := h2; exact h
      have h3 : v.re < z.re := lt_of_le_of_ne hre.1 fun h' =>
        hzc (eq_of_re_eq hvi hzi h' ▸ hvc)
      have h4 : z.re < w.re := lt_of_le_of_ne hre.2 fun h' =>
        hzc (eq_of_re_eq hzi hwi h' ▸ hwc)
      refine Or.inr (Or.inr ⟨⟨mem_carrier.2 ⟨i, hzi⟩, hzc⟩,
        ⟨i, hzi, hvi, hvc, by simpa [side] using h3, fun u hu hui hm => ?_⟩,
        ⟨i, hzi, hwi, hwc, by simpa [side] using h4, fun u hu hui hm => ?_⟩⟩)
      · rw [uIcc_of_le h3.le] at hm
        refine (hno u hu hui ⟨hm.1, hm.2.trans h4.le⟩).resolve_right ?_
        rintro rfl
        exact h4.not_ge hm.2
      · rw [uIcc_of_ge h4.le] at hm
        refine (hno u hu hui ⟨h3.le.trans hm.1, hm.2⟩).resolve_left ?_
        rintro rfl
        exact h3.not_ge hm.1
  obtain ⟨i, x, hx, hi, -, -, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_regular_of_adj h
  · rcases key hx hi h1 h2 hz with h' | h' | h'
    exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr ⟨h'.1, Or.inl h'.2⟩)]
  · rcases key hx hi h1 h2 (segment_symm ℝ v.1 w.1 ▸ hz) with h' | h' | h'
    exacts [Or.inr (Or.inl h'), Or.inl h', Or.inr (Or.inr ⟨h'.1, Or.inr h'.2⟩)]

omit [Finite ι] in
/-- **The corners in the closure of a cell with the pieces between them** are a straight drawing of
a graph. -/
theorem isStraightDrawing_cornerGraph (S : ι → GraphSegment) (C : Set ℂ) :
    IsStraightDrawing (cornerGraph S C) Subtype.val := by
  refine ⟨Subtype.val_injective, fun a b v hab hv => ?_, fun a b c d hab hcd hne x hx hx' => ?_⟩
  · rcases eq_or_isAdjacentCorner hab hv with h | h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h), (h.1.2 v.2.1).elim]
  · by_cases hxc : x ∈ corners S
    · rcases eq_or_isAdjacentCorner hab hx with h | h | h
      · refine ⟨a, Or.inl rfl, ?_, h⟩
        rcases eq_or_isAdjacentCorner hcd hx' with h' | h' | h'
        exacts [Or.inl (Subtype.ext (h.symm.trans h')), Or.inr (Subtype.ext (h.symm.trans h')),
          (h'.1.2 hxc).elim]
      · refine ⟨b, Or.inr rfl, ?_, h⟩
        rcases eq_or_isAdjacentCorner hcd hx' with h' | h' | h'
        exacts [Or.inl (Subtype.ext (h.symm.trans h')), Or.inr (Subtype.ext (h.symm.trans h')),
          (h'.1.2 hxc).elim]
      · exact (h.1.2 hxc).elim
    · refine (hne ?_).elim
      have h1 := ((eq_or_isAdjacentCorner hab hx).resolve_left
        fun h => hxc (h ▸ a.2.1)).resolve_left fun h => hxc (h ▸ b.2.1)
      have h2 := ((eq_or_isAdjacentCorner hcd hx').resolve_left
        fun h => hxc (h ▸ c.2.1)).resolve_left fun h => hxc (h ▸ d.2.1)
      have hr := h1.1
      rcases h1.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [Subtype.ext (h3.eq hr h5), Subtype.ext (h4.eq hr h6)]
      · rw [Subtype.ext (h3.eq hr h5), Subtype.ext (h4.eq hr h6), Sym2.eq_swap]
      · rw [Subtype.ext (h3.eq hr h5), Subtype.ext (h4.eq hr h6), Sym2.eq_swap]
      · rw [Subtype.ext (h3.eq hr h5), Subtype.ext (h4.eq hr h6)]

/-- The graph has at most three times as many edges as vertices. -/
theorem ncard_edgeSet_cornerGraph_le (S : ι → GraphSegment) (C : Set ℂ) :
    (cornerGraph S C).edgeSet.ncard ≤ 3 * (corners S ∩ closure C).ncard := by
  classical
  have _ : Finite ↥(corners S ∩ closure C) := finite_corners.inter_of_left _
  have _ := Fintype.ofFinite ↥(corners S ∩ closure C)
  by_cases h : 3 ≤ (corners S ∩ closure C).ncard
  · have h1 := ((isStraightDrawing_cornerGraph S C).isPlanarGraph
      Complex.finrank_real_complex).ncard_edgeSet_add_six_le (by rwa [Nat.card_coe_set_eq])
    rw [Nat.card_coe_set_eq] at h1
    omega
  · have h1 := (cornerGraph S C).card_edgeFinset_le_card_choose_two
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ncard_coe_finset,
      SimpleGraph.coe_edgeFinset] at h1
    refine h1.trans ?_
    generalize (corners S ∩ closure C).ncard = m at h
    interval_cases m <;> decide

/-! ### Vertices and edges of the arrangement -/

omit [Finite ι] in
/-- A corner that is no end of a segment is a face with one point. -/
theorem singleton_mem_faces (hv : v ∈ corners S) (hve : v ∉ ends S) :
    {v} ∈ SetArrangement.faces (sets S) := by
  obtain ⟨i, j, h⟩ := hv.resolve_left hve
  have hvij : v ∈ (S i).toSet ∩ (S j).toSet := h.ge rfl
  refine ⟨v, Subset.antisymm (fun w hw => ?_)
    (singleton_subset_iff.2 SetArrangement.mem_face_self)⟩
  have hw' := SetArrangement.face_subset hw
  exact h.le ⟨(hw' i).2 hvij.1, (hw' j).2 hvij.2⟩

/-- The corners in the closure of a cell are ends of segments or vertices on the boundary. -/
theorem ncard_corners_le_boundaryVertices [Fintype ι] (hC : IsCell S C) :
    (corners S ∩ closure C).ncard ≤
      (SetArrangement.boundaryVertices (sets S) C).ncard + 2 * Fintype.card ι := by
  have hends := ncard_ends_le S
  have hfin : (SetArrangement.boundaryVertices (sets S) C).Finite :=
    (ncard_boundaryFaces_le hC).1.subset fun _ h => h.1
  have hsub : (fun v : ℂ => ({v} : Set ℂ)) '' ((corners S ∩ closure C) \ ends S) ⊆
      SetArrangement.boundaryVertices (sets S) C := by
    rintro _ ⟨v, ⟨⟨hv, hvC⟩, hve⟩, rfl⟩
    have hF := singleton_mem_faces hv hve
    refine ⟨(SetArrangement.mem_boundaryFaces_iff (fun i => isClosed_toSet (S i))
      (isCell_iff_mem_cells.1 hC) hF).2 ⟨?_, singleton_subset_iff.2 hvC⟩, subsingleton_singleton⟩
    intro h
    exact hC.subset_compl (h ▸ mem_singleton v) (corners_subset_carrier hv)
  have h1 := ncard_le_ncard hsub hfin
  rw [ncard_image_of_injective _ singleton_injective] at h1
  have h2 := ncard_le_ncard_sdiff_add_ncard (corners S ∩ closure C) (ends S) finite_ends
  omega

/-- **Edges and vertices of a cell**: if `v` vertices are on the boundary of a cell of `n` segments,
then at most `3 (v + 2 n)` edges are on the boundary. -/
theorem ncard_boundaryEdges_le [Fintype ι] (hC : IsCell S C) :
    (SetArrangement.boundaryEdges (sets S) C).ncard ≤
      3 * ((SetArrangement.boundaryVertices (sets S) C).ncard + 2 * Fintype.card ι) := by
  classical
  have hC' := isCell_iff_mem_cells.1 hC
  have hcl (i : ι) : IsClosed (sets S i) := isClosed_toSet _
  have _ : Finite ↥(corners S ∩ closure C) := finite_corners.inter_of_left _
  -- a regular point in every edge
  have hreg : ∀ F ∈ SetArrangement.boundaryEdges (sets S) C, ∃ x ∈ F, IsRegular S x := by
    rintro F ⟨hF, hFn⟩
    have hFS := SetArrangement.subset_iUnion_of_notMem_cells hF.1
      (SetArrangement.notMem_cells_of_mem_boundaryFaces hcl hC' hF)
    obtain ⟨x, hx, y, hy, hxy⟩ := hFn
    obtain ⟨i, hi⟩ := mem_carrier.1 (hFS hx)
    have hinf : (segment ℝ x y).Infinite := IsPreconnected.infinite_of_nontrivial
      (convex_segment x y).isPreconnected
      ⟨x, left_mem_segment ℝ x y, y, right_mem_segment ℝ x y, hxy⟩
    obtain ⟨z, hz, hzc⟩ := (hinf.sdiff (finite_corners (S := S))).nonempty
    have hzF := segment_subset_of_mem_faces hF.1 hx hy hi hz
    exact ⟨z, hzF, hFS hzF, hzc⟩
  choose! f hf1 hf2 using hreg
  have hex : ∀ F ∈ SetArrangement.boundaryEdges (sets S) C,
      ∃ p : ↥(corners S ∩ closure C) × ↥(corners S ∩ closure C),
        IsAdjacentCorner S (f F) true p.1.1 ∧ IsAdjacentCorner S (f F) false p.2.1 := by
    intro F hF
    have hFC := ((SetArrangement.mem_boundaryFaces_iff hcl hC' hF.1.1).1 hF.1).2
    have hface := SetArrangement.eq_face_of_mem hF.1.1 (hf1 F hF)
    have hcorner {b : Bool} {v : ℂ} (h : IsAdjacentCorner S (f F) b v)
        (h' : v ∈ closure (SetArrangement.face (sets S) (f F))) :
        v ∈ corners S ∩ closure C := by
      obtain ⟨-, -, -, h, -⟩ := h
      exact ⟨h, closure_minimal (hface ▸ hFC) isClosed_closure h'⟩
    obtain ⟨v, hv, hv'⟩ := exists_isAdjacentCorner (hf2 F hF) true
    obtain ⟨w, hw, hw'⟩ := exists_isAdjacentCorner (hf2 F hF) false
    exact ⟨(⟨v, hcorner hv hv'⟩, ⟨w, hcorner hw hw'⟩), hv, hw⟩
  rcases isEmpty_or_nonempty ↥(corners S ∩ closure C) with hem | hne
  · have h0 : SetArrangement.boundaryEdges (sets S) C = ∅ :=
      eq_empty_of_forall_notMem fun F hF => hem.elim (hex F hF).choose.1
    rw [h0, ncard_empty]
    exact Nat.zero_le _
  choose! g hg1 hg2 using hex
  have hlt {F : Set ℂ} (hF : F ∈ SetArrangement.boundaryEdges (sets S) C) :
      (g F).1.1.re < (g F).2.1.re := (hg1 F hF).re_lt.trans (hg2 F hF).lt_re
  have hinj : InjOn (fun F => s((g F).1, (g F).2)) (SetArrangement.boundaryEdges (sets S) C) := by
    intro F hF G hG hFG
    have hpair : (g F).1 = (g G).1 ∧ (g F).2 = (g G).2 := by
      rcases Sym2.eq_iff.1 hFG with h | h
      · exact h
      · have h1 := hlt hF
        rw [h.1, h.2] at h1
        exact (h1.not_gt (hlt hG)).elim
    have hx := hf2 F hF
    have hy := hf2 G hG
    obtain ⟨i, hi⟩ := mem_carrier.1 hx.1
    obtain ⟨j, hj⟩ := mem_carrier.1 hy.1
    have h1 := hg1 F hF
    have h2 := hg2 F hF
    have h3 := hg1 G hG
    have h4 := hg2 G hG
    rw [← hpair.1] at h3
    rw [← hpair.2] at h4
    have hs : (S i).slope = (S j).slope := by
      by_contra hs
      exact (hlt hF).ne (congrArg re (eq_of_mem_of_slope_ne (h1.mem hx hi) (h3.mem hy hj)
        (h2.mem hx hi) (h4.mem hy hj) hs))
    have hyi : f G ∈ (S i).toSet :=
      ⟨(h1.mem hx hi).1.trans h3.re_lt.le, h4.lt_re.le.trans (h2.mem hx hi).2.1,
        hj.2.2.trans (eval_eq_of_slope_eq (h1.mem hx hi) (h3.mem hy hj) hs _).symm⟩
    have hl : Linked S (f G) (f F) := by
      refine ⟨i, hyi, hi, fun u hu hui hm => ?_⟩
      rcases le_total (f F).re (f G).re with hle | hle
      · rw [uIcc_of_ge hle] at hm
        have h5 := h2.eq_of_mem hx hi hu hui (mem_uIcc.2 (Or.inr ⟨hm.1, hm.2.trans h4.lt_re.le⟩))
        rw [h5] at hm
        exact hm.2.not_gt h4.lt_re
      · rw [uIcc_of_le hle] at hm
        have h5 := h1.eq_of_mem hx hi hu hui (mem_uIcc.2 (Or.inl ⟨h3.re_lt.le.trans hm.1, hm.2⟩))
        rw [h5] at hm
        exact hm.1.not_gt h3.re_lt
    have h5 := hl.mem_face hx
    rw [← SetArrangement.eq_face_of_mem hF.1.1 (hf1 F hF)] at h5
    exact SetArrangement.eq_of_mem_of_mem hF.1.1 hG.1.1 h5 (hf1 G hG)
  have hmaps : MapsTo (fun F => s((g F).1, (g F).2)) (SetArrangement.boundaryEdges (sets S) C)
      (cornerGraph S C).edgeSet := by
    intro F hF
    rw [SimpleGraph.mem_edgeSet, cornerGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (hlt hF).ne (by rw [h]), Or.inl ⟨f F, hf2 F hF, hg1 F hF, hg2 F hF⟩⟩
  exact ((ncard_le_ncard_of_injOn _ hmaps hinj (toFinite _)).trans
    (ncard_edgeSet_cornerGraph_le S C)).trans
      (Nat.mul_le_mul_left 3 (ncard_corners_le_boundaryVertices hC))

end TopComb.GraphSegment
