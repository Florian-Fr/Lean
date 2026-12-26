module

public import TopComb.CurvatureOfGluings.LinkGraphs
public import TopComb.ConeCurvature.CirclesAndSegments
public import TopComb.Globalization.OneDimensional

/-!
# One-dimensional glued spaces with a lower curvature bound

Let `Q` be a space that is glued from compact one-dimensional pieces of curvature `1`, for example
the link of a point of a two-dimensional polyhedral space. The link of a point `c` of `Q` is the
discrete set of the directions at `c`.

* `exists_isCBBOn_iff_directions`: `Q` has curvature at least `1` near `c` if and only if there are
  at most two directions at `c`.
* `exists_two_directions`: in an infinite cell there is a point with exactly two directions.
* `exists_isometry_or_addCircle_of_directions`: a geodesic space `Q` with a lower curvature bound
  that has a point with exactly two directions is isometric to an interval or to a circle.
* `isCBBSpace_kCone_iff_circle_or_segment`: **the cone over a space `Q` without isolated points that
  is glued from finitely many cells has curvature at least `κ` if and only if `Q` is a circle of
  length at most `2π` or a segment of length at most `π`**.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.3.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.ConeCurvature TopComb.ModelSpaces TopComb.PolyhedralSpaces TopComb.MetricCoverings
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

section Directions

variable {Q : Type*} {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas Q D A} {𝓡 : GluingPattern D} {K : ∀ t, ConeCharts 1 (X t)}

/-- Different directions of a one-dimensional space have the truncated distance `π`. -/
theorem angDist_link_of_ne (hK : ∀ t, (K t).IsOneDimensional) {c : Q} {ξ η : C.Link K c}
    (h : ξ ≠ η) : angDist ξ η = π :=
  angDist_of_ge (not_lt.1 fun hlt => h (link_eq_of_edist_lt K hK hlt))

/-- **Lower curvature bounds and the number of directions**: a space that is glued from
one-dimensional pieces has curvature at least `1` near `c` if and only if there are at most two
directions at `c`. -/
theorem exists_isCBBOn_iff_directions [MetricSpace Q] (h : HasConeLinks C K) (hC : C.IsGlued)
    (hK : ∀ t, (K t).IsOneDimensional) (c : Q) :
    (∃ U ∈ 𝓝 c, IsCBBOn 1 U) ↔ ∀ ξ η ζ : C.Link K c, ξ = η ∨ η = ζ ∨ ζ = ξ := by
  let _ := h.linkMetric c
  rw [h.exists_isCBBOn_iff hC, isCBBSpace_kCone_iff]
  constructor
  · rintro ⟨-, h2⟩ ξ η ζ
    by_contra! hne
    have := h2 ξ η ζ
    rw [angDist_link_of_ne hK hne.1, angDist_link_of_ne hK hne.2.1,
      angDist_link_of_ne hK hne.2.2] at this
    linarith [pi_pos]
  · intro h2
    have h0 {a b : AngleSpace (C.Link K c)} (hd : √1 * dist a b < π) : a = b := by
      rw [sqrt_one, one_mul] at hd
      exact link_eq_of_edist_lt K hK ((angDist_lt_iff le_rfl).1 hd)
    refine ⟨⟨⟨fun {a b} _ _ hd => ?_, fun {a b z m} _ _ _ hm hp => ?_⟩⟩, fun ξ η ζ => ?_⟩
    · obtain rfl := h0 hd
      exact ⟨fun _ => a, rfl, rfl, by simp⟩
    · refine (dist_eq_cevianDist_of_left hm hp ?_).ge
      obtain rfl := h0 (isModelTriangle_dist hp).lt₂
      rw [dist_self, dist_comm m] at hm
      linarith [dist_nonneg (x := a) (y := m)]
    · have h1 := angDist_le_pi ξ η
      have h3 := angDist_le_pi η ζ
      have h4 := angDist_le_pi ζ ξ
      rcases h2 ξ η ζ with rfl | rfl | rfl <;> simp only [angDist_self] <;> linarith

/-- The direction of a segment of a cell. -/
private theorem exists_direction (hD : ∀ t, A t → IsPolyhedralSet (D t)) {t : T} {a : A t}
    {w p : X t} {c x : Q} (hw : C.Carries a w c) (hp : C.Carries a p x) (hne : w ≠ p)
    (hd : √1 * dist w p < π) : ∃ v : (K t).Base w, (K t).exp w (dist w p) v = p ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (K t).exp w r v ∈ D t ∧ dist w ((K t).exp w r v) = r ∧
        dist w ((K t).exp w r v) + dist ((K t).exp w r v) p = dist w p := by
  obtain ⟨v, hv⟩ := (K t).exists_exp_eq hne hd
  refine ⟨v, hv, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 hne)] with r hr
  have hr' : √1 * r ≤ π := by rw [sqrt_one, one_mul] at hd ⊢; linarith [hr.2]
  have e1 := (K t).dist_exp (p := w) hr.1.le hr' v
  have e2 := (K t).dist_exp_exp_same (p := w) (w := v) hr.1.le hr' dist_nonneg hd.le
  rw [hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2.le)] at e2
  have e3 : dist w ((K t).exp w r v) + dist ((K t).exp w r v) p = dist w p := by
    rw [e1, e2]; ring
  exact ⟨ConeCharts.mem_of_between (K t) (hD t a) hw.mem hp.mem hd e3, e1, e3⟩

/-- The directions of two segments on different sides are different. -/
private theorem direction_ne {t : T} {w p q : X t} {v v' : (K t).Base w} (hwp : w ≠ p) (hwq : w ≠ q)
    (hpq : dist p w + dist w q = dist p q) (hd : √1 * dist p q < π)
    (hv : (K t).exp w (dist w p) v = p) (hv' : (K t).exp w (dist w q) v' = q) : v ≠ v' := by
  rintro rfl
  have h1 := dist_pos.2 hwp
  have h2 := dist_pos.2 hwq
  rw [sqrt_one, one_mul] at hd
  rw [dist_comm p w] at hpq
  have h3 := (K t).dist_exp_exp_same (p := w) (w := v) h1.le
    (by rw [sqrt_one, one_mul]; linarith) h2.le (by rw [sqrt_one, one_mul]; linarith)
  rw [hv, hv', ← hpq] at h3
  rcases abs_cases (dist w p - dist w q) with h | h <;> linarith

/-- **Points with two directions**: every infinite cell contains a point at which there are exactly
two directions. -/
theorem exists_two_directions (hP : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral)
    (hK : ∀ t, (K t).IsOneDimensional) (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) {t : T} (a : A t)
    (ha : (D t).Infinite) :
    ∃ (c : Q) (ξ η : C.Link K c), ξ ≠ η ∧ ∀ ζ, ζ = ξ ∨ ζ = η := by
  have hDp (t : T) (a : A t) : IsPolyhedralSet (D t) := h𝓡.shape t (hP.mem_types a)
  obtain ⟨V, hV⟩ := hP.exists_isVertexSet h𝓡 K hK hD
  have hO : ∀ ⦃s t⦄ (a : A s) (b : A t), (C.overlap a b).Nonempty →
      IsPolyhedralSet (C.overlap a b) := fun s t a b => hP.isPolyhedralSet_overlap h𝓡 a b
  obtain ⟨w, hwD, hwV⟩ := (ha.sdiff (hV.finite_trace a)).nonempty
  obtain ⟨c, hc⟩ := CellAtlas.exists_carries (C := C) hwD a
  obtain ⟨p₀, hp₀, -, q₀, hq₀, -, h1, h2⟩ := hV.exists_between a a w ⟨c, hc, w, hc⟩
  obtain ⟨p, q, had, hbet⟩ := (K t).exists_isAdjacent (hV.finite_trace a) hwV
    ⟨p₀, hp₀, q₀, hq₀, h1, h2⟩
  have hwp : w ≠ p := fun h => hwV (h ▸ had.left_mem)
  have hwq : w ≠ q := fun h => hwV (h ▸ had.right_mem)
  obtain ⟨x, -, hx⟩ := had.left_mem
  obtain ⟨y, -, hy⟩ := had.right_mem
  have hlt := had.lt
  have hdp : √1 * dist w p < π := by
    rw [sqrt_one, one_mul] at hlt ⊢
    linarith [dist_comm p w, dist_nonneg (x := w) (y := q)]
  have hdq : √1 * dist w q < π := by
    rw [sqrt_one, one_mul] at hlt ⊢
    linarith [dist_nonneg (x := p) (y := w)]
  obtain ⟨v, hv, hvD⟩ := exists_direction (K := K) hDp hc hx hwp hdp
  obtain ⟨v', hv', hvD'⟩ := exists_direction (K := K) hDp hc hy hwq hdq
  let α : C.LinkCell c ⟨t, w⟩ := ⟨a, hc⟩
  obtain ⟨ξ, hξ⟩ := CellAtlas.exists_carries (C := C.linkAtlas K c) (s := ⟨t, w⟩) (p := v)
    (hvD.mono fun r hr => hr.1) α
  obtain ⟨η, hη⟩ := CellAtlas.exists_carries (C := C.linkAtlas K c) (s := ⟨t, w⟩) (p := v')
    (hvD'.mono fun r hr => hr.1) α
  refine ⟨c, ξ, η, fun h => ?_, fun ζ => ?_⟩
  · exact direction_ne hwp hwq hbet hlt hv hv' (hξ.unique (h ▸ hη))
  -- a cell that contains the point contains both neighbours
  obtain ⟨⟨s, w'⟩, β, u, hu⟩ := (C.linkAtlas K c).exists_eq_carries ζ
  obtain ⟨⟨p', hp'⟩, q', hq'⟩ :=
    CellAtlas.exists_carries_of_isAdjacent hV hO hK hx hy had hbet hwp hwq hc β.2
  have ep : dist w p = dist w' p' := hc.dist_eq β.2 hx hp'
  have eq : dist w q = dist w' q' := hc.dist_eq β.2 hy hq'
  have epq : dist p q = dist p' q' := hx.dist_eq hp' hy hq'
  have hwp' : w' ≠ p' := dist_pos.1 (ep ▸ dist_pos.2 hwp)
  have hwq' : w' ≠ q' := dist_pos.1 (eq ▸ dist_pos.2 hwq)
  obtain ⟨u₁, hu₁, huD₁⟩ := exists_direction (K := K) hDp β.2 hp' hwp' (ep ▸ hdp)
  obtain ⟨u₂, hu₂, huD₂⟩ := exists_direction (K := K) hDp β.2 hq' hwq' (eq ▸ hdq)
  have hne : u₁ ≠ u₂ := direction_ne hwp' hwq' (by rw [dist_comm p' w', ← ep, ← eq, ← epq,
    dist_comm w p, hbet]) (epq ▸ hlt) hu₁ hu₂
  -- corresponding directions in the two cells have the same germ
  have germ {p : X t} {p' : X s} {x : Q} (hx : C.Carries a p x) (hp' : C.Carries β.1 p' x)
      (hd : √1 * dist w p < π) (e : dist w p = dist w' p') {v : (K t).Base w} {u : (K s).Base w'}
      (hvD : ∀ᶠ r in 𝓝[>] (0 : ℝ), (K t).exp w r v ∈ D t ∧ dist w ((K t).exp w r v) = r ∧
        dist w ((K t).exp w r v) + dist ((K t).exp w r v) p = dist w p)
      (hu : (K s).exp w' (dist w' p') u = p') :
      ((v, u) : (K t).Base w × (K s).Base w') ∈ (C.linkAtlas K c).trans α β := by
    refine CellAtlas.mem_trans_linkAtlas_iff.2 (hvD.mono fun r hr => ?_)
    obtain ⟨z, m, hz, hm, h3, h4⟩ :=
      CellAtlas.exists_carries_of_between hO K hc β.2 hx hp' hd hr.2.2
    have h5 := ConeCharts.exp_eq_of_between (K := K s) (e ▸ hd) hu
      (show dist w' m + dist m p' = dist w' p' by rw [h3, h4, hr.2.2, e])
    rw [h3, hr.2.1] at h5
    exact ⟨z, hz, by simpa only [h5] using hm⟩
  rcases (hK s w' u₁ u₂ hne).2 u with rfl | rfl
  · exact .inl (hu.eq (hξ.trans_right (germ hx hp' hdp ep hvD hu₁)))
  · exact .inr (hu.eq (hη.trans_right (germ hy hq' hdq eq hvD' hu₂)))

/-- **Intervals and circles**: let `Q` be a geodesic space with a lower curvature bound that is
glued from one-dimensional pieces. If there is a point with exactly two directions, then `Q` is
isometric to an interval of the line or to a circle. -/
theorem exists_isometry_or_addCircle_of_directions [MetricSpace Q] [IsGeodesicSpace Q] (μ : ℝ)
    [CurvatureGE μ Q] (h : HasConeLinks C K) (hC : C.IsGlued) (hK : ∀ t, (K t).IsOneDimensional)
    {c : Q} {ξ η : C.Link K c} (hne : ξ ≠ η) (hall : ∀ ζ, ζ = ξ ∨ ζ = η) :
    (∃ f : Q → ℝ, Isometry f ∧ (range f).OrdConnected) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧ Nonempty (Q ≃ᵢ AddCircle ℓ) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius c
  have hρ0 := hρ.pos
  have hr : ρ / 4 ∈ Ioo 0 (ρ / 3) := ⟨by positivity, by linarith⟩
  have hr' : ρ / 4 ∈ Ioo 0 ρ := ⟨by positivity, by linarith⟩
  have hπ {r : ℝ} (hr : r ∈ Ioo 0 ρ) : √1 * r ≤ π := (hρ.sqrt_mul_lt hr).le
  obtain ⟨e, he⟩ := hρ.exists_hasPolar hr' ξ
  obtain ⟨e', he'⟩ := hρ.exists_hasPolar hr' η
  have hdc {r : ℝ} (hr : r ∈ Ioo 0 ρ) {ζ : C.Link K c} {y : Q} (hy : C.HasPolar K c r ζ y) :
      dist c y = r := by
    have := hρ.edist_of_hasPolar hC hr hy
    rwa [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg hr.1.le] at this
  have hdd {r s : ℝ} (hr : r ∈ Ioo 0 (ρ / 3)) (hs : s ∈ Ioo 0 (ρ / 3)) {ζ ζ' : C.Link K c} {y z : Q}
      (hy : C.HasPolar K c r ζ y) (hz : C.HasPolar K c s ζ' z) :
      dist y z = sideDist 1 r s (angDist ζ ζ') := by
    have := hρ.edist_eq hC hr hs hy hz
    rwa [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (sideDist_nonneg _ _ _ _)] at this
  have same {r : ℝ} (hr1 : r ∈ Ioo 0 ρ) (hr2 : r ≤ ρ / 4) :
      sideDist 1 r (ρ / 4) 0 = ρ / 4 - r := by
    rw [sideDist_of_mul_eq_zero hr1.1.le (hπ hr1) hr'.1.le (hπ hr') (by simp), abs_sub_comm,
      abs_of_nonneg (by linarith)]
  refine Globalization.exists_isometry_or_addCircle μ hr.1 (hdc hr' he) (hdc hr' he') ?_
    fun x hx => ?_
  · rw [hdd hr hr he he', angDist_link_of_ne hK hne, sideDist_pi hr'.1.le (hπ hr') hr'.1.le (hπ hr')
      (hρ.sqrt_mul_add_le hr'.2 hr'.2)]
    ring
  · by_cases hcx : c = x
    · subst hcx
      left
      rw [dist_self, sub_zero, hdc hr' he]
    obtain ⟨r, hr1, ζ, hζ⟩ := hρ.exists_hasPolar_of_edist_lt hC
      (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)) hcx
    have hxr := hdc hr1 hζ
    rw [hxr] at hx ⊢
    have hr3 : r ∈ Ioo 0 (ρ / 3) := ⟨hr1.1, by linarith⟩
    rcases hall ζ with rfl | rfl
    · left
      rw [hdd hr3 hr hζ he, angDist_self, same hr1 hx]
    · right
      rw [hdd hr3 hr hζ he', angDist_self, same hr1 hx]

end Directions

/-! ### Cones over one-dimensional spaces -/

section Cones

variable {Q : Type*} {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas Q D A} {𝓡 : GluingPattern D} {κ : ℝ}

/-- The cone over a circle of length at most `2π` and the cone over a segment of length at most `π`
have curvature at least `κ`. -/
theorem isCBBSpace_kCone_of_circle_or_segment {Q : Type*} [EMetricSpace Q]
    (h : (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 2 * π ∧ Nonempty (Q ≃ᵢ AddCircle ℓ)) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ π ∧ Nonempty (Q ≃ᵢ Icc (0 : ℝ) ℓ)) : IsCBBSpace κ (KCone κ Q) := by
  rcases h with ⟨ℓ, h0, hℓ, ⟨e⟩⟩ | ⟨ℓ, h0, hℓ, ⟨e⟩⟩
  · have := (isCBBSpace_kCone_addCircle_iff κ h0).2 hℓ
    exact .of_isometryEquiv (KCone.congr κ e.toEquiv fun x y => e.isometry.angDist_eq x y).symm
  · have := (isCBBSpace_kCone_Icc_iff κ h0.le).2 hℓ
    exact .of_isometryEquiv (KCone.congr κ e.toEquiv fun x y => e.isometry.angDist_eq x y).symm

/-- **One-dimensional geodesic spaces with a lower curvature bound**: an infinite geodesic space of
curvature at least `1` that is glued from finitely many compact one-dimensional pieces of curvature
`1` is a circle or a segment. -/
theorem exists_isometryEquiv_addCircle_or_Icc [MetricSpace Q] [IsGeodesicSpace Q] [Infinite Q]
    [Finite (Σ t, A t)] [CurvatureGE 1 Q] (hP : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral)
    (hC : C.IsGlued) (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) {K : ∀ t, ConeCharts 1 (X t)}
    (hK : ∀ t, (K t).IsOneDimensional) :
    (∃ ℓ : ℝ, 0 < ℓ ∧ Nonempty (Q ≃ᵢ AddCircle ℓ)) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧ Nonempty (Q ≃ᵢ Icc (0 : ℝ) ℓ) := by
  have hcomp : CompactSpace Q := compactSpace_of_finite hC fun t a => hD t (hP.mem_types a)
  -- an infinite cell
  obtain ⟨⟨t, a⟩, ha⟩ : ∃ a : Σ t, A t, (D a.1).Infinite := by
    by_contra! hfin
    have h3 : (⋃ a : Σ t, A t, range (C.chart a.2)).Finite := finite_iUnion fun a =>
      have := (hfin a).to_subtype
      finite_range _
    refine infinite_univ (h3.subset fun x _ => ?_)
    obtain ⟨t, a, p, hp, rfl⟩ := C.exists_eq_carries x
    exact mem_iUnion.2 ⟨⟨t, a⟩, _, rfl⟩
  obtain ⟨c, ξ, η, hne, hall⟩ := exists_two_directions (K := K) hP h𝓡 hK hD a ha
  obtain ⟨f, hf, hord⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩ := exists_isometry_or_addCircle_of_directions 1
    (.of_hasPattern hP h𝓡 K) hC hK hne hall
  · right
    obtain ⟨b, B, hbB⟩ : ∃ b B : ℝ, range f = Icc b B := by
      have h4 := isCompact_range hf.continuous
      have h5 := range_nonempty f
      refine ⟨sInf (range f), sSup (range f), eq_Icc_of_connected_compact
        ⟨h5, hord.isPreconnected⟩ h4⟩
    have hle : b < B := by
      by_contra! hle
      have h4 : (range f).Subsingleton := by
        rw [hbB]
        exact fun u hu v hv => by linarith [hu.1, hu.2, hv.1, hv.2]
      obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
      exact hxy (hf.injective (h4 (mem_range_self x) (mem_range_self y)))
    have hmem (x : Q) : f x - b ∈ Icc 0 (B - b) := by
      have h4 : f x ∈ Icc b B := hbB ▸ mem_range_self x
      exact ⟨sub_nonneg.2 h4.1, sub_le_sub_right h4.2 b⟩
    have hF : Isometry fun x => (⟨f x - b, hmem x⟩ : Icc (0 : ℝ) (B - b)) :=
      Isometry.of_dist_eq fun x y => by
        rw [Subtype.dist_eq, dist_sub_right, hf.dist_eq]
    have hFs : Function.Surjective fun x => (⟨f x - b, hmem x⟩ : Icc (0 : ℝ) (B - b)) := by
      rintro ⟨s, hs⟩
      have h4 : s + b ∈ range f := by
        rw [hbB]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨x, hx⟩ := h4
      exact ⟨x, Subtype.ext (by simp only [hx, add_sub_cancel_right])⟩
    exact ⟨B - b, sub_pos.2 hle, ⟨⟨Equiv.ofBijective _ ⟨hF.injective, hFs⟩, hF⟩⟩⟩
  · exact .inl ⟨ℓ, hℓ, ⟨e⟩⟩

private theorem circle_or_segment_aux [MetricSpace Q] [Nonempty Q] [Finite (Σ t, A t)]
    (hP : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral) (hC : C.IsGlued)
    (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) {K : ∀ t, ConeCharts 1 (X t)}
    (hK : ∀ t, (K t).IsOneDimensional) (hiso : ∀ x : Q, (𝓝[≠] x).NeBot)
    (h : IsCBBSpace κ (KCone κ Q)) :
    (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 2 * π ∧ Nonempty (Q ≃ᵢ AddCircle ℓ)) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ π ∧ Nonempty (Q ≃ᵢ Icc (0 : ℝ) ℓ) := by
  have hcomp : CompactSpace Q := compactSpace_of_finite hC fun t a => hD t (hP.mem_types a)
  have hinf : Infinite Q := by
    have x : Q := Classical.arbitrary Q
    have := hiso x
    exact infinite_univ_iff.1 (infinite_of_mem_nhds x univ_mem)
  have hpair {x y : Q} (hxy : ∀ z, z = x ∨ z = y) : False := by
    refine hinf.not_finite (finite_univ_iff.1 ((Set.toFinite {x, y}).subset fun z _ => ?_))
    exact hxy z
  have h0 := h
  rw [isCBBSpace_kCone_iff_metricSpace] at h0
  obtain ⟨x, y, -, hxy⟩ | ⟨h1, h2⟩ := h0
  · exact (hpair hxy).elim
  obtain hgeo | ⟨x, y, -, hxy⟩ := isGeodesicSpace_or_pair h2
  swap
  · exact (hpair hxy).elim
  obtain ⟨ℓ, hℓ, ⟨e⟩⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩ :=
    exists_isometryEquiv_addCircle_or_Icc hP h𝓡 hC hD hK
  · refine .inl ⟨ℓ, hℓ, (isCBBSpace_kCone_addCircle_iff κ hℓ).1 ?_, ⟨e⟩⟩
    exact .of_isometryEquiv (KCone.congr κ e.toEquiv fun x y => e.isometry.angDist_eq x y)
  · refine .inr ⟨ℓ, hℓ, (isCBBSpace_kCone_Icc_iff κ hℓ.le).1 ?_, ⟨e⟩⟩
    exact .of_isometryEquiv (KCone.congr κ e.toEquiv fun x y => e.isometry.angDist_eq x y)

/-- **Cones over one-dimensional spaces with a lower curvature bound**: let `Q` be a nonempty space
without isolated points that is glued from finitely many compact one-dimensional pieces of curvature
`1`. The cone over `Q` has curvature at least `κ` if and only if `Q` is a circle of length at most
`2π` or a segment of length at most `π`. -/
theorem isCBBSpace_kCone_iff_circle_or_segment [EMetricSpace Q] [Nonempty Q] [Finite (Σ t, A t)]
    (hP : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral) (hC : C.IsGlued)
    (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) {K : ∀ t, ConeCharts 1 (X t)}
    (hK : ∀ t, (K t).IsOneDimensional) (hiso : ∀ x : Q, (𝓝[≠] x).NeBot) :
    IsCBBSpace κ (KCone κ Q) ↔
      (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 2 * π ∧ Nonempty (Q ≃ᵢ AddCircle ℓ)) ∨
        ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ π ∧ Nonempty (Q ≃ᵢ Icc (0 : ℝ) ℓ) := by
  refine ⟨fun h => ?_, isCBBSpace_kCone_of_circle_or_segment⟩
  have hinf : Infinite Q := by
    have x : Q := Classical.arbitrary Q
    have := hiso x
    exact infinite_univ_iff.1 (infinite_of_mem_nhds x univ_mem)
  obtain ⟨x, y, -, hxy⟩ | ⟨-, h2⟩ := isCBBSpace_kCone_iff_finiteComponent.1 h
  · refine (hinf.not_finite (finite_univ_iff.1
      ((Set.toFinite {x, y}).subset fun z _ => ?_))).elim
    exact hxy z
  have hfin (x y : Q) : edist x y ≠ ⊤ :=
    ((edist_le_pi_of_perimeter h2 x y).trans_lt ENNReal.ofReal_lt_top).ne
  let _ : MetricSpace Q := EMetricSpace.toMetricSpace hfin
  exact circle_or_segment_aux hP h𝓡 hC hD hK hiso h

end Cones

end TopComb.CurvatureOfGluings
