module

public import TopComb.CurvatureOfGluings.CornerAngles
public import TopComb.CurvatureOfGluings.PolyhedralSurfaces
public import TopComb.AlexandrovVolume.LocalLipschitz

/-!
# The sum of the angles at a vertex

Let `P` be a locally finite polyhedral space that is glued from convex Euclidean polygons, in which
every point belongs to a two-dimensional cell.

* `angleSum C x`: the sum of the angles at the point `x` of the cells that contain `x`.
* `hausdorffMeasure_link_eq_angleSum`: the length of the link of a vertex is the sum of the angles.
* `eq_angleSum_of_circle`, `eq_angleSum_of_segment`: if the link of a vertex is a circle or a
  segment of length `ℓ`, then `ℓ` is the sum of the angles.
* `curvatureGE_zero_iff_angleSum`: `P` has curvature at least `0` if and only if `P` is a surface
  with boundary, the sum of the angles at every vertex is at most `2π`, and it is at most `π` if the
  vertex belongs to the boundary.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2 and 4.2.3.
-/

@[expose] public section

open Real Set Filter Topology TauCeti TopComb.LengthSpaces TopComb.LengthStructures
  TopComb.MetricCones TopComb.PolyhedralSpaces TopComb.Discontinuity MeasureTheory
open MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TopComb.CurvatureOfGluings

universe u

/-! ### Lengths of segments and circles -/

section Lengths

/-- An injective map of a compact space that does not increase distances and preserves them locally
preserves the length. -/
theorem hausdorffMeasure_range_of_locally {Y Z : Type*} [EMetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : Y → Z}
    (hf : LipschitzWith 1 f) (hinj : Function.Injective f)
    (hloc : ∀ y, ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U, edist a b ≤ edist (f a) (f b)) :
    μH[1] (range f) = μH[1] (univ : Set Y) := by
  rw [← image_univ]
  refine le_antisymm (by simpa using hf.hausdorffMeasure_image_le zero_le_one univ) ?_
  let N : Set (Y × Y) := {z | edist z.1 z.2 ≤ edist (f z.1) (f z.2)}
  have hN (y : Y) : (y, y) ∈ interior N := by
    obtain ⟨U, hU, h⟩ := hloc y
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (prod_mem_nhds hU hU) ?_)
    exact fun z hz => h _ hz.1 _ hz.2
  have hc : IsCompact (interior N)ᶜ := isOpen_interior.isClosed_compl.isCompact
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ z : Y × Y, edist (f z.1) (f z.2) < δ → z ∈ N := by
    rcases (interior N)ᶜ.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun z _ => interior_subset (compl_empty_iff.1 h0 ▸ mem_univ z)⟩
    · have hcont : Continuous fun z : Y × Y => edist (f z.1) (f z.2) :=
        (hf.continuous.comp continuous_fst).edist (hf.continuous.comp continuous_snd)
      obtain ⟨z₀, hz₀, hmin⟩ := hc.exists_isMinOn h0 hcont.continuousOn
      refine ⟨edist (f z₀.1) (f z₀.2), pos_iff_ne_zero.2 fun h => ?_, fun z hz => ?_⟩
      · obtain ⟨a, b⟩ := z₀
        have hab : a = b := hinj (edist_eq_zero.1 h)
        subst hab
        exact hz₀ (hN a)
      · by_contra hzN
        exact (isMinOn_iff.1 hmin z fun h => hzN (interior_subset h)).not_gt hz
  simpa using AlexandrovVolume.hausdorffMeasure_le_of_locally_antilipschitz (K := 1) (f := f)
    (s := univ) zero_le_one one_ne_zero hδ fun x _ y _ h => by
      have h1 : edist x y ≤ edist (f x) (f y) := hδN (x, y) h
      simpa using h1

/-- The length of a segment. -/
theorem hausdorffMeasure_univ_Icc (θ : ℝ) :
    μH[1] (univ : Set (Icc (0 : ℝ) θ)) = ENNReal.ofReal θ := by
  rw [← isometry_subtype_coe.hausdorffMeasure_image (.inl zero_le_one), image_univ,
    Subtype.range_coe, hausdorffMeasure_real, Real.volume_Icc, sub_zero]

/-- The length of a circle. -/
theorem hausdorffMeasure_univ_addCircle {ℓ : ℝ} (hℓ : 0 < ℓ) [MeasurableSpace (AddCircle ℓ)]
    [BorelSpace (AddCircle ℓ)] : μH[1] (univ : Set (AddCircle ℓ)) = ENNReal.ofReal ℓ := by
  have : Fact (0 < ℓ) := ⟨hℓ⟩
  -- an arc of length at most `ℓ / 2`
  have harc (c : ℝ) {s : Set ℝ} (hs : s ⊆ Icc c (c + ℓ / 2)) :
      μH[1] ((fun x : ℝ => (x : AddCircle ℓ)) '' s) = volume s := by
    have hiso : Isometry (s.domRestrict fun x : ℝ => (x : AddCircle ℓ)) := by
      refine Isometry.of_dist_eq fun x y => ?_
      rw [domRestrict_apply, domRestrict_apply, dist_eq_norm, ← AddCircle.coe_sub,
        (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').2, Subtype.dist_eq, Real.dist_eq]
      have h1 := hs x.2
      have h2 := hs y.2
      rw [abs_of_pos hℓ, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [← range_domRestrict, ← image_univ, hiso.hausdorffMeasure_image (.inl zero_le_one),
      ← isometry_subtype_coe.hausdorffMeasure_image (.inl zero_le_one), image_univ,
      Subtype.range_coe, hausdorffMeasure_real]
  have h1 : (univ : Set (AddCircle ℓ)) = (fun x : ℝ => (x : AddCircle ℓ)) '' Icc 0 (ℓ / 2) ∪
      (fun x : ℝ => (x : AddCircle ℓ)) '' Ioo (ℓ / 2) ℓ := by
    rw [← image_union]
    refine (eq_univ_of_forall fun z => ?_).symm
    obtain ⟨x, hx, rfl⟩ : z ∈ (fun x : ℝ => (x : AddCircle ℓ)) '' Ico 0 (0 + ℓ) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact mem_univ z
    rw [zero_add] at hx
    refine ⟨x, ?_, rfl⟩
    rcases le_or_gt x (ℓ / 2) with h | h
    · exact .inl ⟨hx.1, h⟩
    · exact .inr ⟨h, hx.2⟩
  have hdisj : Disjoint ((fun x : ℝ => (x : AddCircle ℓ)) '' Icc 0 (ℓ / 2))
      ((fun x : ℝ => (x : AddCircle ℓ)) '' Ioo (ℓ / 2) ℓ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨hx.1, by linarith [hx.2]⟩).1 hxy
    linarith [hx.2, hy.1]
  have hcl : IsClosed ((fun x : ℝ => (x : AddCircle ℓ)) '' Icc 0 (ℓ / 2)) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' ℓ)).isClosed
  rw [h1, measure_union' hdisj hcl.measurableSet, harc 0 (by rw [zero_add]),
    harc (ℓ / 2) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))), Real.volume_Icc,
    Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

end Lengths

/-! ### Cells of one-dimensional spaces -/

section Cells

variable {Q : Type*} {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas Q D A} {K : ∀ t, ConeCharts 1 (X t)}

/-- The cells of a one-dimensional glued space are locally embedded isometrically. -/
theorem dist_le_edist_of_carries [EMetricSpace Q] (hC : C.IsGlued)
    (hK : ∀ t, (K t).IsOneDimensional) {c : Q} {ρ : ℝ} (hρ : C.IsConeRadius K c ρ) {t : T} {a : A t}
    {p q q' : X t} {y y' : Q} (hp : C.Carries a p c) (hq : C.Carries a q y)
    (hq' : C.Carries a q' y')
    (hd : dist p q < ρ / 3) (hd' : dist p q' < ρ / 3) :
    ENNReal.ofReal (dist q q') ≤ edist y y' := by
  have hρ0 := hρ.pos
  by_cases h1 : c = y
  · subst h1
    obtain rfl := hp.unique hq
    by_cases h2 : c = y'
    · subst h2
      obtain rfl := hp.unique hq'
      simp
    · obtain ⟨v, ξ, hr, -, -, h⟩ :=
        hρ.exists_hasPolar_of_carries (⟨a, hp⟩ : C.LinkCell c ⟨t, p⟩) hq' h2 (by linarith)
      exact (hρ.edist_of_hasPolar hC hr h).ge
  obtain ⟨v, ξ, hr, hv, he, h⟩ :=
    hρ.exists_hasPolar_of_carries (⟨a, hp⟩ : C.LinkCell c ⟨t, p⟩) hq h1 (by linarith)
  by_cases h2 : c = y'
  · subst h2
    obtain rfl := hp.unique hq'
    rw [edist_comm, dist_comm]
    exact (hρ.edist_of_hasPolar hC hr h).ge
  obtain ⟨v', ξ', hr', hv', he', h'⟩ :=
    hρ.exists_hasPolar_of_carries (⟨a, hp⟩ : C.LinkCell c ⟨t, p⟩) hq' h2 (by linarith)
  rw [hρ.edist_eq hC ⟨hr.1, hd⟩ ⟨hr'.1, hd'⟩ h h']
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := (K t).dist_exp_exp hr.1.le (hρ.sqrt_mul_lt hr).le hr'.1.le (hρ.sqrt_mul_lt hr').le v v'
  rw [show (K t).exp p (dist p q) v = q from he,
    show (K t).exp p (dist p q') v' = q' from he'] at e1
  rw [e1]
  refine sideDist_le_sideDist hr.1.le (hρ.sqrt_mul_lt hr).le hr'.1.le (hρ.sqrt_mul_lt hr').le
    dist_nonneg ?_ (angDist_le_pi _ _)
  by_cases h3 : v = v'
  · rw [h3, dist_self]
    exact angDist_nonneg _ _
  · have h4 : ξ ≠ ξ' := fun h => h3 (hv.unique (h ▸ hv'))
    rw [angDist_link_of_ne hK h4, (hK t p v v' h3).1]

end Cells

/-! ### The sum of the angles -/

section Sums

variable {P T : Type u} {E : T → Type u} [∀ t, NormedAddCommGroup (E t)]
  [∀ t, InnerProductSpace ℝ (E t)] {D : ∀ t, Set (E t)} {H : ∀ t, Set (E t × E t)} {A : T → Type u}
  {C : CellAtlas P D A} {x : P}

/-- The **sum of the angles** at the point `x`: the sum over all cells that contain `x` of the angle
of the cell at `x`. Edges contribute `0`. -/
noncomputable def angleSum (C : CellAtlas P D A) (x : P) : ℝ :=
  ∑ᶠ a : Σ i, C.LinkCell x i, cornerAngle (D a.1.1) a.1.2

/-- No two-dimensional cell occurs twice: two-dimensional cells with the same image are equal. -/
def HasDistinctCells (C : CellAtlas P D A) : Prop :=
  ∀ a b : Σ t, A t, Module.finrank ℝ (E a.1) = 2 → (interior (D a.1)).Nonempty →
    range (C.chart a.2) = range (C.chart b.2) → a = b

/-- A vertex is a corner of every cell that contains it. -/
theorem IsVertex.mem_extremePoints (hx : IsVertex C x) (h : C.IsPolyhedral 0 H) {t : T} {a : A t}
    {p : E t} (hp : C.Carries a p x) : p ∈ extremePoints ℝ (D t) := by
  obtain ⟨s, b, q, hq, hqe⟩ := hx
  refine ⟨hp.mem, fun u hu e he hpe => ?_⟩
  rw [openSegment_eq_image_lineMap] at hpe
  obtain ⟨τ, hτ, rfl⟩ := hpe
  obtain ⟨y, hy⟩ := CellAtlas.exists_carries (C := C) hu a
  obtain ⟨z, hz⟩ := CellAtlas.exists_carries (C := C) he a
  obtain ⟨u', e', hu', he', hqu⟩ := exists_carries_ends h hy hz hτ hp hq
  have h1 : u' = q := hqe.2 hu'.mem he'.mem (by
    rw [openSegment_eq_image_lineMap]
    exact ⟨τ, hτ, hqu.symm⟩)
  subst h1
  obtain rfl := hu'.eq hq
  exact hy.unique hp

/-- If a face of a polygon contains interior points of the polygon, then it is the whole polygon. -/
theorem isFace_eq_of_interior {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {J : Set (F × F)} {G : Set F} (hG : IsFace J G) {m : F} (hm : m ∈ G)
    (hmi : m ∈ interior (polyhedron J)) : polyhedron J ⊆ G := by
  intro q hq
  -- the segment from `q` to `m` can be prolonged
  have h1 : Tendsto (fun s : ℝ => m + s • (m - q)) (𝓝[>] 0) (𝓝 m) := by
    have : Tendsto (fun s : ℝ => m + s • (m - q)) (𝓝 0) (𝓝 (m + (0 : ℝ) • (m - q))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, h2, h3⟩ :=
    ((h1.eventually (isOpen_interior.mem_nhds hmi)).and self_mem_nhdsWithin).exists
  have h3 : 0 < s := h3
  have h4 : (AffineMap.lineMap q (m + s • (m - q)) ((1 + s)⁻¹) : F) = m := by
    have h5 : (1 + s)⁻¹ * (1 + s) = 1 := inv_mul_cancel₀ (by positivity)
    rw [AffineMap.lineMap_apply_module', show m + s • (m - q) - q = (1 + s) • (m - q) by module,
      smul_smul, h5, one_smul, sub_add_cancel]
  exact (hG.mem_of_lineMap hq (interior_subset h2)
    ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩ (h4 ▸ hm)).1

variable [∀ t, FiniteDimensional ℝ (E t)]

/-- If the directions at `x` of two cells `a` and `b` have two directions in common that are neither
equal nor opposite, then the cell `a` is two-dimensional and is contained in the cell `b`. -/
theorem range_chart_subset (h : C.IsPolyhedral 0 H) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) {ρ : ℝ}
    (hρ : C.IsConeRadius (fun t => ConeCharts.euclidean (E t)) x ρ) {i j : Σ t, E t}
    {a : C.LinkCell x i} {b : C.LinkCell x j} {v w : AngSphere (E i.1)} {v' w' : AngSphere (E j.1)}
    {ξ η : C.Link (fun t => ConeCharts.euclidean (E t)) x}
    (hv : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries a v ξ)
    (hv' : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries b v' ξ)
    (hw : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries a w η)
    (hw' : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries b w' η)
    (hvw : v ≠ w) (hd : dist v w < π) :
    Module.finrank ℝ (E i.1) = 2 ∧ (interior (D i.1)).Nonempty ∧
      range (C.chart a.1) ⊆ range (C.chart b.1) := by
  obtain ⟨h2, hspan⟩ := span_pair_eq_top (hdim i.1) hvw hd
  have hr : ρ / 2 ∈ Ioo 0 ρ := ⟨by linarith [hρ.pos], by linarith [hρ.pos]⟩
  have hF := h.isFace_overlap a.1 b.1
  have hmem {v : AngSphere (E i.1)} {v' : AngSphere (E j.1)}
      {ξ : C.Link (fun t => ConeCharts.euclidean (E t)) x}
      (hv : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries a v ξ)
      (hv' : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries b v' ξ) :
      i.2 + (ρ / 2) • (v : E i.1) ∈ C.overlap a.1 b.1 := by
    obtain ⟨y, hy⟩ := hρ.exists_hasPolar hr ξ
    have h3 := hρ.carries hr hy hv
    rw [ConeCharts.exp_euclidean _ hr.1.le] at h3
    exact ⟨y, h3, _, hρ.carries hr hy hv'⟩
  have hp : i.2 ∈ C.overlap a.1 b.1 := ⟨x, a.2, _, b.2⟩
  have hint : (interior (C.overlap a.1 b.1)).Nonempty := by
    rw [(hF.convex (h.finite i.1)).interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, subset_affineSpan ℝ _ hp⟩,
      direction_affineSpan, eq_top_iff, ← hspan, Submodule.span_le]
    have key {v : AngSphere (E i.1)} (hv : i.2 + (ρ / 2) • (v : E i.1) ∈ C.overlap a.1 b.1) :
        (v : E i.1) ∈ vectorSpan ℝ (C.overlap a.1 b.1) := by
      have h3 := vsub_mem_vectorSpan ℝ hv hp
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      exact (Submodule.smul_mem_iff _ hr.1.ne').1 h3
    rintro u (rfl | rfl)
    · exact key (hmem hv hv')
    · exact key (hmem hw hw')
  have hsub : C.overlap a.1 b.1 ⊆ D i.1 := fun p ⟨_, hp, _⟩ => hp.mem
  obtain ⟨m, hm⟩ := hint
  refine ⟨h2, ⟨m, interior_mono hsub hm⟩, ?_⟩
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  have hall := isFace_eq_of_interior hF (interior_subset hm)
    (h.shape_eq i.1 ▸ interior_mono hsub hm)
  obtain ⟨y, hy, q', hq'⟩ := hall (h.shape_eq i.1 ▸ hq)
  obtain rfl := hy.eq (CellAtlas.carries_chart (C := C) (a := a.1) ⟨q, hq⟩)
  exact CellAtlas.mem_range_chart_iff.2 ⟨q', hq'⟩

/-- **The length of the link** of a vertex is the sum of the angles. -/
theorem hausdorffMeasure_link_eq_angleSum (h : C.IsPolyhedral 0 H)
    (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) (hcell : HasDistinctCells C) (hv : IsVertex C x)
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite)
    (hL : HasConeLinks C fun t => ConeCharts.euclidean (E t)) :
    letI : EMetricSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := hL.linkMetric x
    letI : MeasurableSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := borel _
    haveI : BorelSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := ⟨rfl⟩
    μH[1] (univ : Set (C.Link (fun t => ConeCharts.euclidean (E t)) x)) =
      ENNReal.ofReal (angleSum C x) := by
  let K (t : T) : ConeCharts 0 (E t) := ConeCharts.euclidean (E t)
  let _ : EMetricSpace (C.Link K x) := hL.linkMetric x
  let _ : MeasurableSpace (C.Link K x) := borel _
  have : BorelSpace (C.Link K x) := ⟨rfl⟩
  have hK : ∀ t p, IsSphereLike 2 ((K t).Base p) := fun t _ => isSphereLike_angSphere (hdim t)
  obtain ⟨𝓡, h𝓡, hP⟩ := h.exists_hasPattern_linkAtlas K hx
  have hC' := C.isGlued_linkAtlas K x
  have := finite_linkCell hx
  choose hc K' hK' using fun i : Σ t, E t => hK i.1 i.2
  have hK1 (i : Σ t, E t) : (K' i).IsOneDimensional := isOneDimensional_of_isSphereLike (hK' i)
  have hL' : HasConeLinks (C.linkAtlas K x) K' := .of_hasPattern hP h𝓡 K'
  obtain ⟨ρ, hρ⟩ := hL.exists_isConeRadius x
  have hD (t : T) : IsPolyhedralSet (D t) := h.shape_eq t ▸ isPolyhedralSet_polyhedron (h.finite t)
  have hconv (t : T) : Convex ℝ (D t) := h.shape_eq t ▸ convex_polyhedron (H t)
  let R (a : Σ i, C.LinkCell x i) : Set (C.Link K x) := range ((C.linkAtlas K x).chart a.2)
  have hRc (a : Σ i, C.LinkCell x i) : IsClosed (R a) := by
    have := isCompact_iff_compactSpace.1 (h𝓡.shape a.1 (hP.mem_types a.2)).isClosed.isCompact
    exact (isCompact_range (hC'.lipschitzWith_chart a.2).continuous).isClosed
  have hcover : (⋃ a, R a) = univ := by
    refine eq_univ_of_forall fun ξ => mem_iUnion.2 ?_
    obtain ⟨i, a, p, hp, rfl⟩ := (C.linkAtlas K x).exists_eq_carries ξ
    exact ⟨⟨i, a⟩, _, rfl⟩
  -- the lengths of the cells
  have hR (a : Σ i, C.LinkCell x i) : μH[1] (R a) =
      ENNReal.ofReal (cornerAngle (D a.1.1) a.1.2) := by
    have hp := hv.mem_extremePoints h a.2.2
    rcases (CellAtlas.linkShape D K a.1).eq_empty_or_nonempty with h0 | h0
    · have : IsEmpty (CellAtlas.linkShape D K a.1) := isEmpty_coe_sort.2 h0
      rw [cornerAngle_eq_zero_of_directions_eq_empty (hconv _) hp.1 h0, ENNReal.ofReal_zero]
      simp only [R, range_eq_empty, measure_empty]
    obtain ⟨-, ⟨e⟩⟩ := exists_isometryEquiv_directions (hdim _) (hD _) (hconv _) hp h0
    let e' : Icc 0 (cornerAngle (D a.1.1) a.1.2) ≃ᵢ CellAtlas.linkShape D K a.1 := e
    have h1 : R a = range ((C.linkAtlas K x).chart a.2 ∘ e') :=
      (e'.surjective.range_comp _).symm
    rw [h1, hausdorffMeasure_range_of_locally, hausdorffMeasure_univ_Icc]
    · simpa using (hC'.lipschitzWith_chart a.2).comp e'.isometry.lipschitzWith
    · exact ((C.linkAtlas K x).chart_injective a.2).comp e'.injective
    · intro s
      obtain ⟨σ, hσ⟩ := hL'.exists_isConeRadius ((C.linkAtlas K x).chart a.2 (e' s))
      have hσ0 : 0 < σ / 3 := by linarith [hσ.pos]
      refine ⟨Metric.ball s (σ / 3), Metric.ball_mem_nhds s hσ0, fun u hu u' hu' => ?_⟩
      rw [← e'.isometry.edist_eq u u', edist_dist]
      refine dist_le_edist_of_carries hC' hK1 hσ (CellAtlas.carries_chart (e' s))
        (CellAtlas.carries_chart (e' u)) (CellAtlas.carries_chart (e' u')) ?_ ?_
      · exact (e'.isometry.dist_eq s u).trans_lt (Metric.mem_ball'.1 hu)
      · exact (e'.isometry.dist_eq s u').trans_lt (Metric.mem_ball'.1 hu')
  -- different cells have only finitely many common points
  have hdisj {a b : Σ i, C.LinkCell x i} (hab : a ≠ b) : (R a ∩ R b).Finite := by
    by_contra hinf
    have hinf : (R a ∩ R b).Infinite := hinf
    obtain ⟨ξ, hξ, η, hη, hne⟩ := hinf.nontrivial
    obtain ⟨v, hva⟩ := CellAtlas.mem_range_chart_iff.1 hξ.1
    obtain ⟨v', hvb⟩ := CellAtlas.mem_range_chart_iff.1 hξ.2
    obtain ⟨w, hwa⟩ := CellAtlas.mem_range_chart_iff.1 hη.1
    obtain ⟨w', hwb⟩ := CellAtlas.mem_range_chart_iff.1 hη.2
    obtain ⟨h1, h2, h3⟩ := range_chart_subset h hdim hρ hva hvb hwa hwb
      (fun h => hne (hva.eq (h ▸ hwa)))
      (dist_lt_pi_of_mem_extremePoints (hv.mem_extremePoints h a.2.2) hva.mem hwa.mem)
    obtain ⟨-, -, h4⟩ := range_chart_subset h hdim hρ hvb hva hwb hwa
      (fun h => hne (hvb.eq (h ▸ hwb)))
      (dist_lt_pi_of_mem_extremePoints (hv.mem_extremePoints h b.2.2) hvb.mem hwb.mem)
    have h5 := hcell ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩ h1 h2 (h3.antisymm h4)
    obtain ⟨⟨s, p⟩, a, ha⟩ := a
    obtain ⟨⟨t, q⟩, b, hb⟩ := b
    obtain ⟨rfl, h6⟩ := Sigma.mk.inj h5
    obtain rfl := eq_of_heq h6
    obtain rfl := ha.unique hb
    exact hab rfl
  have := nullSingletonClass_hausdorff (C.Link K x) one_pos
  have := Fintype.ofFinite (Σ i, C.LinkCell x i)
  change μH[1] (univ : Set (C.Link K x)) = _
  rw [← hcover, measure_iUnion₀ (fun a b hab => (hdisj hab).measure_zero _)
    fun a => (hRc a).measurableSet.nullMeasurableSet, tsum_fintype, angleSum,
    finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg fun a _ => cornerAngle_nonneg _ _]
  exact Finset.sum_congr rfl fun a _ => hR a

omit [∀ t, FiniteDimensional ℝ (E t)] in
/-- The sum of the angles is not negative. -/
theorem angleSum_nonneg (C : CellAtlas P D A) (x : P) : 0 ≤ angleSum C x :=
  finsum_nonneg fun _ => cornerAngle_nonneg _ _

/-- If the link of a vertex is a circle, then its length is the sum of the angles. -/
theorem eq_angleSum_of_circle (h : C.IsPolyhedral 0 H) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2)
    (hcell : HasDistinctCells C) (hv : IsVertex C x)
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite)
    (hL : HasConeLinks C fun t => ConeCharts.euclidean (E t)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ AddCircle ℓ) : ℓ = angleSum C x := by
  let _ : EMetricSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := hL.linkMetric x
  let _ : MeasurableSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := borel _
  have : BorelSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := ⟨rfl⟩
  let _ : MeasurableSpace (AddCircle ℓ) := borel _
  have : BorelSpace (AddCircle ℓ) := ⟨rfl⟩
  have h1 := hausdorffMeasure_link_eq_angleSum h hdim hcell hv hx hL
  have h2 := e.hausdorffMeasure_image 1 univ
  rw [image_univ, e.surjective.range_eq, hausdorffMeasure_univ_addCircle hℓ] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff hℓ.le (angleSum_nonneg C x)).1 (h2.trans h1)

/-- If the link of a vertex is a segment, then its length is the sum of the angles. -/
theorem eq_angleSum_of_segment (h : C.IsPolyhedral 0 H) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2)
    (hcell : HasDistinctCells C) (hv : IsVertex C x)
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite)
    (hL : HasConeLinks C fun t => ConeCharts.euclidean (E t)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ Icc (0 : ℝ) ℓ) : ℓ = angleSum C x := by
  let _ : EMetricSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := hL.linkMetric x
  let _ : MeasurableSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := borel _
  have : BorelSpace (C.Link (fun t => ConeCharts.euclidean (E t)) x) := ⟨rfl⟩
  have h1 := hausdorffMeasure_link_eq_angleSum h hdim hcell hv hx hL
  have h2 := e.hausdorffMeasure_image 1 univ
  rw [image_univ, e.surjective.range_eq, hausdorffMeasure_univ_Icc] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff hℓ.le (angleSum_nonneg C x)).1 (h2.trans h1)

/-- **Nonnegative curvature and the sums of the angles** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Theorem 4.2.14 (1)): let `P` be a locally finite polyhedral space in
which every point belongs to a two-dimensional cell. Then `P` has curvature at least `0` if and only
if `P` is a surface, possibly with boundary, the sum of the angles at every vertex is at most `2π`,
and this sum is at most `π` if the vertex belongs to the boundary. -/
theorem curvatureGE_zero_iff_angleSum [MetricSpace P] (h : C.IsPolyhedral 0 H) (hC : C.IsGlued)
    (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2) (hpure : IsPureTwoDimensional C)
    (hcell : HasDistinctCells C)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureGE 0 P ↔ IsManifoldWithBoundaryOfDim P 1 ∧ ∀ x, IsVertex C x →
      angleSum C x ≤ 2 * π ∧ (x ∈ manifoldBoundary P 1 → angleSum C x ≤ π) := by
  have hL := HasConeLinks.of_finite h hfin fun t => ConeCharts.euclidean (E t)
  constructor
  · intro H1
    refine ⟨(isManifoldWithBoundaryOfDim_iff_circle_or_segment h hC hdim hpure hfin).2 fun x => ?_,
      fun x hx => ?_⟩
    · obtain ⟨ℓ, h0, -, h1⟩ | ⟨ℓ, h0, -, h1⟩ := (isCBBSpace_kCone_link_iff h hdim hpure (hfin x)).1
        ((hL.curvatureGE_iff hC).1 H1 x)
      · exact .inl ⟨ℓ, h0, h1⟩
      · exact .inr ⟨ℓ, h0, h1⟩
    · obtain ⟨ℓ, h0, hℓ, ⟨e⟩⟩ | ⟨ℓ, h0, hℓ, ⟨e⟩⟩ :=
        (curvatureGE_zero_iff_circle_or_segment h hC hdim hpure hfin).1 H1 x hx
      · rw [← eq_angleSum_of_circle h hdim hcell hx (hfin x) hL h0 e]
        exact ⟨hℓ, fun hb =>
          absurd hb (exists_isManifoldWithBoundaryOfDim_of_circle hL hC h0 e).2⟩
      · rw [← eq_angleSum_of_segment h hdim hcell hx (hfin x) hL h0 e]
        exact ⟨by linarith [pi_pos], fun _ => hℓ⟩
  · rintro ⟨hM, H1⟩
    refine (curvatureGE_zero_iff_circle_or_segment h hC hdim hpure hfin).2 fun x hx => ?_
    obtain ⟨ℓ, h0, ⟨e⟩⟩ | ⟨ℓ, h0, ⟨e⟩⟩ :=
      exists_circle_or_segment_of_isManifoldWithBoundaryOfDim h hC hdim hpure hM (hfin x)
    · refine .inl ⟨ℓ, h0, ?_, ⟨e⟩⟩
      rw [eq_angleSum_of_circle h hdim hcell hx (hfin x) hL h0 e]
      exact (H1 x hx).1
    · refine .inr ⟨ℓ, h0, ?_, ⟨e⟩⟩
      rw [eq_angleSum_of_segment h hdim hcell hx (hfin x) hL h0 e]
      exact (H1 x hx).2 (exists_isManifoldWithBoundaryOfDim_of_segment hL hC h0 e).2

end Sums

end TopComb.CurvatureOfGluings
