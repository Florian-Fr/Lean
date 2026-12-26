module

public import TopComb.CurvatureOfGluings.LinkCondition
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Links along the faces of a Euclidean polyhedral space

Let `P` be a space that is glued from convex Euclidean polyhedra such that the intersection of two
cells is a face of both. If two points `x`, `x'` lie in the interior of a segment of a cell, then
every cell that contains one of them contains the segment, and the links of `x` and `x'` are
isometric (`CellAtlas.exists_link_equiv_of_segment`). For every point `p` of a compact polyhedron
there is an extreme point `u` such that the segment from `u` to `p` can be prolonged beyond `p`
(`exists_extremePoint_prolongation`). Hence curvature bounds of `P` can be checked at the vertices,
in every dimension.

* `IsVertex`: the points of `P` that are extreme points of a cell.
* `curvatureLE_zero_iff_isVertex`, `curvatureGE_zero_iff_isVertex`: `P` has curvature at most `0`
  (at least `0`) if and only if the cones over the links of the vertices do.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.3.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ConeCurvature
  TopComb.PolyhedralSpaces
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

/-! ### Convexity of half-spaces -/

section HalfSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H J : Set (E × E)} {F : Set E}
  {a b p q u : E}

/-- The difference of the squares of the distances from two points is an affine function. -/
theorem dist_sq_sub_dist_sq_lineMap (a b p q : E) (s : ℝ) :
    dist (AffineMap.lineMap p q s) a ^ 2 - dist (AffineMap.lineMap p q s) b ^ 2 =
      (1 - s) * (dist p a ^ 2 - dist p b ^ 2) + s * (dist q a ^ 2 - dist q b ^ 2) := by
  have h (x y : E) : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  simp only [h, AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left]
  ring

omit [InnerProductSpace ℝ E] in
theorem dist_le_iff_sq : dist p a ≤ dist p b ↔ dist p a ^ 2 - dist p b ^ 2 ≤ 0 := by
  rw [sub_nonpos, sq_le_sq₀ dist_nonneg dist_nonneg]

omit [InnerProductSpace ℝ E] in
theorem dist_eq_iff_sq : dist p a = dist p b ↔ dist p a ^ 2 - dist p b ^ 2 = 0 := by
  rw [sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]

theorem convex_polyhedron (H : Set (E × E)) : Convex ℝ (polyhedron H) := by
  refine convex_iff_segment_subset.2 fun p hp q hq => ?_
  rw [segment_eq_image_lineMap]
  rintro _ ⟨s, hs, rfl⟩
  refine mem_polyhedron.2 fun h hh => dist_le_iff_sq.2 ?_
  rw [dist_sq_sub_dist_sq_lineMap]
  have h1 := dist_le_iff_sq.1 (mem_polyhedron.1 hp h hh)
  have h2 := dist_le_iff_sq.1 (mem_polyhedron.1 hq h hh)
  nlinarith [hs.1, hs.2]

/-- Faces are extreme sets: if a face contains a point in the interior of a segment of the
polyhedron, then it contains the ends of the segment. -/
theorem _root_.TopComb.PolyhedralSpaces.IsFace.mem_of_lineMap (hF : IsFace H F)
    (hp : p ∈ polyhedron H) (hq : q ∈ polyhedron H) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : AffineMap.lineMap p q s ∈ F) : p ∈ F ∧ q ∈ F := by
  rcases hF with rfl | ⟨J, hJ, rfl⟩
  · exact absurd h (notMem_empty _)
  have key (j : E × E) (hj : j ∈ J) : dist p j.1 = dist p j.2 ∧ dist q j.1 = dist q j.2 := by
    have h1 := dist_le_iff_sq.1 (mem_polyhedron.1 hp j (hJ hj))
    have h2 := dist_le_iff_sq.1 (mem_polyhedron.1 hq j (hJ hj))
    have h3 := dist_eq_iff_sq.1 (h.2 j hj)
    rw [dist_sq_sub_dist_sq_lineMap] at h3
    have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2.le) h1
    have h5 := mul_nonpos_of_nonneg_of_nonpos hs.1.le h2
    have h6 : (1 - s) * (dist p j.1 ^ 2 - dist p j.2 ^ 2) = 0 := by linarith
    have h7 : s * (dist q j.1 ^ 2 - dist q j.2 ^ 2) = 0 := by linarith
    exact ⟨dist_eq_iff_sq.2 ((mul_eq_zero.1 h6).resolve_left (sub_pos.2 hs.2).ne'),
      dist_eq_iff_sq.2 ((mul_eq_zero.1 h7).resolve_left hs.1.ne')⟩
  exact ⟨⟨hp, fun j hj => (key j hj).1⟩, hq, fun j hj => (key j hj).2⟩

theorem _root_.TopComb.PolyhedralSpaces.IsFace.convex (hF : IsFace H F) (hH : H.Finite) :
    Convex ℝ F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact convex_empty
  · obtain ⟨H', -, rfl⟩ := hF.exists_eq_polyhedron hH hne
    exact convex_polyhedron H'

/-- **Prolongation**: every point `p` of a compact polyhedron is an extreme point, or lies in the
interior of a segment of the polyhedron that begins in an extreme point. -/
theorem exists_extremePoint_prolongation (hH : H.Finite) (hc : IsCompact (polyhedron H))
    (hp : p ∈ polyhedron H) : ∃ u ∈ extremePoints ℝ (polyhedron H),
      u = p ∨ ∃ e ∈ polyhedron H, ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap u e s = p := by
  set F := face H (activeSet H p) with hF
  have hFH : IsFace H F := .inr ⟨_, sep_subset _ _, rfl⟩
  have hpF : p ∈ F := ⟨hp, fun h hh => hh.2⟩
  have hFc : IsCompact F := by
    refine hc.of_isClosed_subset ?_ hFH.subset
    obtain ⟨H', hH', h⟩ := hFH.exists_eq_polyhedron hH ⟨p, hpF⟩
    exact h ▸ (isPolyhedralSet_polyhedron hH').isClosed
  obtain ⟨u, hu⟩ := hFc.extremePoints_nonempty ⟨p, hpF⟩
  have huH : u ∈ extremePoints ℝ (polyhedron H) := by
    refine mem_extremePoints.2 ⟨hFH.subset hu.1, fun y hy z hz hyz => ?_⟩
    rw [openSegment_eq_image_lineMap] at hyz
    obtain ⟨s, hs, hsu⟩ := hyz
    have h1 := hFH.mem_of_lineMap hy hz hs (hsu ▸ hu.1)
    refine (mem_extremePoints.1 hu).2 y h1.1 z h1.2 ?_
    rw [openSegment_eq_image_lineMap]
    exact ⟨s, hs, hsu⟩
  refine ⟨u, huH, ?_⟩
  by_cases hup : u = p
  · exact .inl hup
  -- the points beyond `p` satisfy the inequalities that are strict at `p`
  have key : ∀ᶠ t in 𝓝[>] (1 : ℝ), ∀ h ∈ H,
      dist (AffineMap.lineMap u p t) h.1 ≤ dist (AffineMap.lineMap u p t) h.2 := by
    refine (eventually_all_finite hH).2 fun h hh => ?_
    by_cases ha : dist p h.1 = dist p h.2
    · refine Eventually.of_forall fun t => dist_le_iff_sq.2 ?_
      have hu' := hu.1.2 h ⟨hh, ha⟩
      rw [dist_sq_sub_dist_sq_lineMap, dist_eq_iff_sq.1 ha, dist_eq_iff_sq.1 hu']
      simp
    · have hlt := lt_of_le_of_ne (mem_polyhedron.1 hp h hh) ha
      have hc : Continuous fun t : ℝ => (AffineMap.lineMap u p t : E) := by
        simp only [AffineMap.lineMap_apply_module]
        fun_prop
      have h1 : ∀ᶠ t in 𝓝 (1 : ℝ),
          dist (AffineMap.lineMap u p t) h.1 < dist (AffineMap.lineMap u p t) h.2 := by
        refine (hc.dist continuous_const).continuousAt.eventually_lt
          (hc.dist continuous_const).continuousAt ?_
        simpa using hlt
      exact (h1.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
  obtain ⟨t, ht, ht1⟩ := (key.and self_mem_nhdsWithin).exists
  have ht1 : 1 < t := ht1
  refine .inr ⟨AffineMap.lineMap u p t, mem_polyhedron.2 ht, t⁻¹,
    ⟨by positivity, inv_lt_one_of_one_lt₀ ht1⟩, ?_⟩
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ (show t ≠ 0 by positivity), one_smul, sub_add_cancel]

end HalfSpaces

/-! ### Links along segments -/

section Segments

variable {P T : Type*} {E : T → Type*} [∀ t, NormedAddCommGroup (E t)]
  [∀ t, InnerProductSpace ℝ (E t)] {D : ∀ t, Set (E t)} {H : ∀ t, Set (E t × E t)} {A : T → Type*}
  {C : CellAtlas P D A}

/-- In a strictly convex space a point of a segment is determined by its distances from the ends. -/
theorem eq_lineMap_of_dist {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p q m : F}
    {s : ℝ} (h1 : dist p m = s * dist p q) (h2 : dist m q = (1 - s) * dist p q) :
    m = AffineMap.lineMap p q s :=
  eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h1 h2

/-- If a cell `b` contains the ends of a segment of the cell `a`, then it contains the segment. -/
theorem carries_lineMap (h : C.IsPolyhedral 0 H) {t s : T} {a : A t} {b : A s} {p q : E t}
    {p' q' : E s} {x y z : P} (hp : C.Carries a p x) (hq : C.Carries a q y)
    (hp' : C.Carries b p' x) (hq' : C.Carries b q' y) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hz : C.Carries a (AffineMap.lineMap p q τ) z) :
    C.Carries b (AffineMap.lineMap p' q' τ) z := by
  have hF := h.isFace_overlap a b
  have hm : (AffineMap.lineMap p q τ : E t) ∈ C.overlap a b := by
    refine (hF.convex (h.finite t)).segment_subset ⟨x, hp, p', hp'⟩ ⟨y, hq, q', hq'⟩ ?_
    rw [segment_eq_image_lineMap]
    exact ⟨τ, hτ, rfl⟩
  obtain ⟨z', hz', m, hm⟩ := hm
  obtain rfl := hz.eq hz'
  have hd := hp.dist_eq hp' hq hq'
  have h1 := hp.dist_eq hp' hz hm
  have h2 := hz.dist_eq hm hq hq'
  rw [dist_left_lineMap, Real.norm_of_nonneg hτ.1, hd] at h1
  rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hτ.2), hd] at h2
  rwa [← eq_lineMap_of_dist h1.symm h2.symm]

/-- A cell that contains a point in the interior of a segment of a cell contains the ends. -/
theorem exists_carries_ends (h : C.IsPolyhedral 0 H) {t s : T} {a : A t} {b : A s} {u e : E t}
    {xu xe x : P} (hu : C.Carries a u xu) (he : C.Carries a e xe) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hx : C.Carries a (AffineMap.lineMap u e τ) x) {q : E s} (hq : C.Carries b q x) :
    ∃ u' e', C.Carries b u' xu ∧ C.Carries b e' xe ∧ q = AffineMap.lineMap u' e' τ := by
  have hF := h.isFace_overlap a b
  have h1 := hF.mem_of_lineMap (h.shape_eq t ▸ hu.mem) (h.shape_eq t ▸ he.mem) hτ
    ⟨x, hx, q, hq⟩
  obtain ⟨⟨y, hy, u', hu'⟩, z, hz, e', he'⟩ := h1
  obtain rfl := hu.eq hy
  obtain rfl := he.eq hz
  exact ⟨u', e', hu', he', hq.unique (carries_lineMap h hu he hu' he' (Ioo_subset_Icc_self hτ) hx)⟩

theorem lineMap_add_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {σ : ℝ}
    (hσ : σ ≠ 0) (z p v : F) (r : ℝ) :
    (AffineMap.lineMap z p σ : F) + r • v = AffineMap.lineMap z (p + (σ⁻¹ * r) • v) σ := by
  simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul, mul_inv_cancel_left₀ hσ]
  abel

/-- **Homotheties and germs**: let `x'` be the point that divides the segment from `z` to `x` in the
ratio `σ`. If the points in the directions `v`, `w` near to `x` are equal, then so are the points
in the directions `v`, `w` near to `x'`. -/
theorem eventually_mem_trans_homothety (h : C.IsPolyhedral 0 H) {t s : T} {a : A t} {b : A s}
    {z p : E t} {z' p' : E s} {xz : P} (hz : C.Carries a z xz) (hz' : C.Carries b z' xz)
    {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1) {v : E t} {w : E s}
    (hvw : ∀ᶠ r in 𝓝[>] (0 : ℝ), (p + r • v, p' + r • w) ∈ C.trans a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (AffineMap.lineMap z p σ + r • v, AffineMap.lineMap z' p' σ + r • w) ∈ C.trans a b := by
  have h1 : Tendsto (fun r : ℝ => σ⁻¹ * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => σ⁻¹ * r) (𝓝 0) (𝓝 (σ⁻¹ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (inv_pos.2 hσ.1) hr
  filter_upwards [h1.eventually hvw] with r ⟨y, hy, hy'⟩
  have hm : (AffineMap.lineMap z (p + (σ⁻¹ * r) • v) σ : E t) ∈ D t := by
    rw [h.shape_eq t]
    refine (convex_polyhedron _).segment_subset (h.shape_eq t ▸ hz.mem) (h.shape_eq t ▸ hy.mem) ?_
    rw [segment_eq_image_lineMap]
    exact ⟨σ, Ioc_subset_Icc_self hσ, rfl⟩
  obtain ⟨y', hy''⟩ := CellAtlas.exists_carries (C := C) hm a
  rw [lineMap_add_smul hσ.1.ne', lineMap_add_smul hσ.1.ne']
  exact ⟨y', hy'', carries_lineMap h hz hy hz' hy' (Ioc_subset_Icc_self hσ) hy''⟩

/-- The polar coordinates of the Euclidean cells. -/
private noncomputable abbrev Ke (t : T) : ConeCharts 0 (E t) := ConeCharts.euclidean (E t)

/-- A homothety with centre `z` that maps `x` to `x'` in all cells induces a map between the links
that does not increase distances and preserves the directions in all cells. -/
private theorem exists_link_map (h : C.IsPolyhedral 0 H) {x x' z : P} {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) 1) (hz : ∀ ⦃t⦄ (a : A t) (p : E t), C.Carries a p x →
      ∃ m, C.Carries a m z ∧ C.Carries a (AffineMap.lineMap m p σ) x') :
    ∃ f : C.Link Ke x → C.Link Ke x', LipschitzWith 1 f ∧
      ∀ ⦃t⦄ (a : A t) (p p' : E t) (hp : C.Carries a p x) (hp' : C.Carries a p' x')
        (v : Discontinuity.AngSphere (E t)) (ξ : C.Link Ke x),
        (C.linkAtlas Ke x).Carries (⟨a, hp⟩ : C.LinkCell x ⟨t, p⟩) v ξ →
          (C.linkAtlas Ke x').Carries (⟨a, hp'⟩ : C.LinkCell x' ⟨t, p'⟩) v (f ξ) := by
  -- germs
  have germ {t s : T} {a : A t} {b : A s} {p p' : E t} {q q' : E s} (hp : C.Carries a p x)
      (hp' : C.Carries a p' x') (hq : C.Carries b q x) (hq' : C.Carries b q' x')
      {v : Discontinuity.AngSphere (E t)} {w : Discontinuity.AngSphere (E s)}
      (hvw : CellAtlas.SameGerm (C := C) Ke (⟨a, hp⟩ : C.LinkCell x ⟨t, p⟩)
        (⟨b, hq⟩ : C.LinkCell x ⟨s, q⟩) v w) :
      CellAtlas.SameGerm (C := C) Ke (⟨a, hp'⟩ : C.LinkCell x' ⟨t, p'⟩)
        (⟨b, hq'⟩ : C.LinkCell x' ⟨s, q'⟩) v w := by
    obtain ⟨m, hm, hmx⟩ := hz a p hp
    obtain ⟨n, hn, hnx⟩ := hz b q hq
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (p + r • (v : E t), q + r • (w : E s)) ∈ C.trans a b := by
      filter_upwards [hvw, self_mem_nhdsWithin] with r hr hr0
      rwa [ConeCharts.exp_euclidean p (le_of_lt hr0), ConeCharts.exp_euclidean q (le_of_lt hr0)]
        at hr
    obtain rfl := hp'.unique hmx
    obtain rfl := hq'.unique hnx
    have h2 := eventually_mem_trans_homothety h hm hn hσ h1
    refine (h2.and self_mem_nhdsWithin).mono fun r hr => ?_
    change ((ConeCharts.euclidean (E t)).exp _ r v, (ConeCharts.euclidean (E s)).exp _ r w) ∈ _
    rw [ConeCharts.exp_euclidean _ (le_of_lt hr.2), ConeCharts.exp_euclidean _ (le_of_lt hr.2)]
    exact hr.1
  have hex (ξ : C.Link Ke x) : ∃ η : C.Link Ke x', ∀ ⦃t⦄ (a : A t) (p p' : E t)
      (hp : C.Carries a p x) (hp' : C.Carries a p' x') (v : Discontinuity.AngSphere (E t)),
      (C.linkAtlas Ke x).Carries (⟨a, hp⟩ : C.LinkCell x ⟨t, p⟩) v ξ →
        (C.linkAtlas Ke x').Carries (⟨a, hp'⟩ : C.LinkCell x' ⟨t, p'⟩) v η := by
    obtain ⟨⟨t, p⟩, ⟨a, hp⟩, v, hv⟩ := (C.linkAtlas Ke x).exists_eq_carries ξ
    obtain ⟨m, -, hp'⟩ := hz a p hp
    have hd : CellAtlas.SameGerm (C := C) Ke (⟨a, hp⟩ : C.LinkCell x ⟨t, p⟩) ⟨a, hp⟩ v v := by
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (ConeCharts.euclidean (E t)).exp p r v ∈ D t := hv.mem
      exact h1.mono fun r hr =>
        ⟨C.chart a ⟨_, hr⟩, CellAtlas.carries_chart ⟨_, hr⟩, CellAtlas.carries_chart ⟨_, hr⟩⟩
    have hd' := germ hp hp' hp hp' hd
    obtain ⟨η, hη, -⟩ := CellAtlas.mem_trans_linkAtlas_iff.2 hd'
    refine ⟨η, fun s b q q' hq hq' w hw => ?_⟩
    have h2 := germ hp hp' hq hq' (CellAtlas.mem_trans_linkAtlas_iff.1 (hv.mem_trans hw))
    exact hη.trans_right (CellAtlas.mem_trans_linkAtlas_iff.2 h2)
  choose f hf using hex
  refine ⟨f, ?_, fun t a p p' hp hp' v ξ hξ => hf ξ a p p' hp hp' v hξ⟩
  refine (C.isGlued_linkAtlas Ke x).lipschitzWith_one_iff.2 fun {i} a v w => ?_
  obtain ⟨m, -, hp'⟩ := hz a.1 i.2 a.2
  have h1 := hf _ a.1 i.2 _ a.2 hp' v.1 (CellAtlas.carries_chart v)
  have h2 := hf _ a.1 i.2 _ a.2 hp' w.1 (CellAtlas.carries_chart w)
  rw [ENNReal.coe_one, one_mul, edist_dist v w]
  have h3 := (C.isGlued_linkAtlas Ke x').edist_le_dist h1 h2
  exact h3

/-- **Links along a segment**: two points in the interior of a segment of a cell of a Euclidean
polyhedral space have isometric links. -/
theorem exists_link_equiv_of_segment (h : C.IsPolyhedral 0 H) {t : T} {a : A t} {u e : E t}
    (hu : u ∈ D t) (he : e ∈ D t) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    {x x' : P} (hx : C.Carries a (AffineMap.lineMap u e s) x)
    (hx' : C.Carries a (AffineMap.lineMap u e s') x') :
    Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ
      C.Link (fun t => ConeCharts.euclidean (E t)) x') := by
  obtain ⟨xu, hxu⟩ := CellAtlas.exists_carries hu a
  obtain ⟨xe, hxe⟩ := CellAtlas.exists_carries he a
  -- one of the points is the image of the other under a homothety with centre `u` or `e`
  have key {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) {x x' : P}
      (hx : C.Carries a (AffineMap.lineMap u e s) x)
      (hx' : C.Carries a (AffineMap.lineMap u e s') x') : ∃ z, ∃ σ ∈ Ioc (0 : ℝ) 1,
        ∀ ⦃r⦄ (b : A r) (p : E r), C.Carries b p x →
          ∃ m, C.Carries b m z ∧ C.Carries b (AffineMap.lineMap m p σ) x' := by
    rcases le_total s' s with hle | hle
    · refine ⟨xu, s' / s, ⟨div_pos hs'.1 hs.1, (div_le_one hs.1).2 hle⟩, fun r b p hp => ?_⟩
      obtain ⟨u', e', hu', he', rfl⟩ := exists_carries_ends h hxu hxe hs hx hp
      refine ⟨u', hu', ?_⟩
      have := carries_lineMap h hxu hxe hu' he' (Ioo_subset_Icc_self hs') hx'
      convert this using 1
      have h0 := hs.1.ne'
      simp only [AffineMap.lineMap_apply_module']
      rw [add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ h0]
    · have h0 : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
      refine ⟨xe, (1 - s') / (1 - s), ⟨div_pos (sub_pos.2 hs'.2) (sub_pos.2 hs.2),
        (div_le_one (sub_pos.2 hs.2)).2 (by linarith)⟩, fun r b p hp => ?_⟩
      obtain ⟨u', e', hu', he', rfl⟩ := exists_carries_ends h hxu hxe hs hx hp
      refine ⟨e', he', ?_⟩
      have := carries_lineMap h hxu hxe hu' he' (Ioo_subset_Icc_self hs') hx'
      convert this using 1
      have h1 : (1 - s') / (1 - s) * (1 - s) = 1 - s' := div_mul_cancel₀ _ h0
      have h2 : (AffineMap.lineMap u' e' s : E r) - e' = (1 - s) • (u' - e') := by
        simp only [AffineMap.lineMap_apply_module]
        module
      rw [AffineMap.lineMap_apply_module', h2, smul_smul, h1, AffineMap.lineMap_apply_module]
      module
  obtain ⟨z, σ, hσ, hz⟩ := key hs hs' hx hx'
  obtain ⟨z', σ', hσ', hz'⟩ := key hs' hs hx' hx
  obtain ⟨f, hf, hf'⟩ := exists_link_map h hσ hz
  obtain ⟨g, hg, hg'⟩ := exists_link_map h hσ' hz'
  have hgf (ξ : C.Link Ke x) : g (f ξ) = ξ := by
    obtain ⟨⟨t, p⟩, ⟨a, hp⟩, v, hv⟩ := (C.linkAtlas Ke x).exists_eq_carries ξ
    obtain ⟨m, -, hp'⟩ := hz a p hp
    exact (hg' a _ p hp' hp v _ (hf' a p _ hp hp' v ξ hv)).eq hv
  have hfg (ξ : C.Link Ke x') : f (g ξ) = ξ := by
    obtain ⟨⟨t, p⟩, ⟨a, hp⟩, v, hv⟩ := (C.linkAtlas Ke x').exists_eq_carries ξ
    obtain ⟨m, -, hp'⟩ := hz' a p hp
    exact (hf' a _ p hp' hp v _ (hg' a p _ hp hp' v ξ hv)).eq hv
  refine ⟨⟨⟨f, g, hgf, hfg⟩, fun ξ η => le_antisymm ?_ ?_⟩⟩
  · simpa using hf ξ η
  · have := hg (f ξ) (f η)
    rw [hgf, hgf] at this
    simpa using this

/-! ### Vertices -/

/-- The **vertices** of a space that is glued from convex sets: the points that are extreme points
of a cell. -/
def IsVertex (C : CellAtlas P D A) (x : P) : Prop :=
  ∃ (t : T) (a : A t) (p : E t), C.Carries a p x ∧ p ∈ extremePoints ℝ (D t)

/-- **Links and vertices**: every point `x` of a Euclidean polyhedral space is a vertex, or there is
a vertex `y` and there are points arbitrarily near to `y` whose links are isometric to the link of
`x`. -/
theorem exists_isVertex_link_equiv [PseudoMetricSpace P] (h : C.IsPolyhedral 0 H) (hC : C.IsGlued)
    (x : P) : ∃ y, IsVertex C y ∧ (y = x ∨ ∀ ε > 0, ∃ x', dist x' y < ε ∧
      Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ
        C.Link (fun t => ConeCharts.euclidean (E t)) x')) := by
  obtain ⟨t, a, p, hx⟩ := C.exists_eq_carries x
  have hs := h.shape_eq t
  obtain ⟨u, hu, hup⟩ := exists_extremePoint_prolongation (h.finite t) (hs ▸ h.isCompact t)
    (hs ▸ hx.mem)
  rw [← hs] at hu hup
  obtain ⟨y, hy⟩ := CellAtlas.exists_carries (C := C) hu.1 a
  refine ⟨y, ⟨t, a, u, hy, hu⟩, ?_⟩
  rcases hup with rfl | ⟨e, he, s, hs', rfl⟩
  · exact .inl (hy.eq hx)
  refine .inr fun ε hε => ?_
  obtain ⟨τ, hτ, hτε⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, τ * dist u e < ε := by
    have h1 : Tendsto (fun τ : ℝ => τ * dist u e) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun τ : ℝ => τ * dist u e) (𝓝 0) (𝓝 (0 * dist u e)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨τ, h2, h3⟩ := ((h1.eventually_lt_const hε).and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨τ, h3, h2⟩
  have hm : (AffineMap.lineMap u e τ : E t) ∈ D t := by
    rw [hs]
    refine (convex_polyhedron _).segment_subset (hs ▸ hu.1) (hs ▸ he) ?_
    rw [segment_eq_image_lineMap]
    exact ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩
  obtain ⟨x', hx'⟩ := CellAtlas.exists_carries (C := C) hm a
  refine ⟨x', ?_, exists_link_equiv_of_segment h hu.1 he hs' hτ hx hx'⟩
  have h1 := hC.edist_le_dist hx' hy
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_lineMap_left,
    Real.norm_of_nonneg hτ.1.le] at h1
  exact h1.trans_lt hτε

variable [MetricSpace P] (h : C.IsPolyhedral 0 H) (hC : C.IsGlued)
  (hL : HasConeLinks C fun t => ConeCharts.euclidean (E t))
include h hC hL

/-- **The link condition at the vertices, nonpositive curvature**: a Euclidean polyhedral space has
curvature at most `0` if and only if the cones over the links of the vertices are CAT(0) spaces. -/
theorem curvatureLE_zero_iff_isVertex : CurvatureLE 0 P ↔ ∀ x, IsVertex C x →
    IsCATSpace 0 (KCone 0 (C.Link (fun t => ConeCharts.euclidean (E t)) x)) := by
  rw [hL.curvatureLE_iff hC]
  refine ⟨fun H x _ => H x, fun H x => ?_⟩
  obtain ⟨y, hy, rfl | hxy⟩ := exists_isVertex_link_equiv h hC x
  · exact H y hy
  obtain ⟨U, hU, hcat⟩ := (hL.exists_isCATOn_iff hC y).2 (H y hy)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
  obtain ⟨x', hx', ⟨e⟩⟩ := hxy ε hε
  have := (hL.exists_isCATOn_iff hC x').1
    ⟨U, mem_interior_iff_mem_nhds.1 (hεU (Metric.mem_ball.2 hx')), hcat⟩
  exact .of_isometryEquiv (KCone.congr 0 e.toEquiv fun ξ η => e.isometry.angDist_eq ξ η).symm

/-- **The link condition at the vertices, nonnegative curvature**: a Euclidean polyhedral space has
curvature at least `0` if and only if the cones over the links of the vertices are CBB(0) spaces. -/
theorem curvatureGE_zero_iff_isVertex : CurvatureGE 0 P ↔ ∀ x, IsVertex C x →
    IsCBBSpace 0 (KCone 0 (C.Link (fun t => ConeCharts.euclidean (E t)) x)) := by
  rw [hL.curvatureGE_iff hC]
  refine ⟨fun H x _ => H x, fun H x => ?_⟩
  obtain ⟨y, hy, rfl | hxy⟩ := exists_isVertex_link_equiv h hC x
  · exact H y hy
  obtain ⟨U, hU, hcbb⟩ := (hL.exists_isCBBOn_iff hC y).2 (H y hy)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
  obtain ⟨x', hx', ⟨e⟩⟩ := hxy ε hε
  have := (hL.exists_isCBBOn_iff hC x').1
    ⟨U, mem_interior_iff_mem_nhds.1 (hεU (Metric.mem_ball.2 hx')), hcbb⟩
  exact .of_isometryEquiv (KCone.congr 0 e.toEquiv fun ξ η => e.isometry.angDist_eq ξ η).symm

end Segments

end TopComb.CurvatureOfGluings
