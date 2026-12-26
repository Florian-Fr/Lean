module

public import TopComb.CurvatureOfGluings.ConeManifolds
public import TopComb.CurvatureOfGluings.SurfaceLinks

/-!
# Polyhedral spaces that are surfaces

Let `P` be a locally finite polyhedral space that is glued from convex Euclidean polygons, in which
every point belongs to a two-dimensional cell.

* `isManifoldWithBoundaryOfDim_iff_circle_or_segment`: `P` is a surface with boundary if and only if
  the link of every point is a circle or a segment.
* `exists_isManifoldWithBoundaryOfDim_of_circle`, `exists_isManifoldWithBoundaryOfDim_of_segment`: a
  point is on the boundary if its link is a segment, and it is not on the boundary if its link is a
  circle.

That the links of a surface are circles and segments uses that a point does not separate a surface
locally, and invariance of domain.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2 and 4.2.3.
-/

@[expose] public section

open Real Set Filter Topology TauCeti TopComb.LengthSpaces TopComb.LengthStructures
  TopComb.MetricCones
  TopComb.ConeCurvature TopComb.PolyhedralSpaces TopComb.Discontinuity
open scoped ENNReal NNReal

namespace TopComb.CurvatureOfGluings

universe u

/-! ### Cones over circles and segments -/

section Models

variable {L : Type*} [EMetricSpace L]

/-- The Euclidean cone over a circle is a surface, and its apex is not on the boundary. -/
theorem isManifoldWithBoundaryOfDim_kCone_circle {ℓ : ℝ} (hℓ : 0 < ℓ) (e : L ≃ₜ AddCircle ℓ) :
    IsManifoldWithBoundaryOfDim (KCone 0 L) 1 ∧
      (KCone.apex : KCone 0 L) ∉ manifoldBoundary (KCone 0 L) 1 := by
  have : Fact (0 < ℓ) := ⟨hℓ⟩
  have := e.symm.compactSpace
  have : Nonempty L := ⟨e.symm 0⟩
  obtain ⟨Φ, -⟩ := exists_openCone_homeomorph (B := L)
  let Ψ : KCone 0 L ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Φ.symm.trans (OpenCone.congr (e.trans (AddCircle.homeomorphCircle hℓ.ne')))).trans
      OpenCone.circleHomeomorph
  refine ⟨(isManifoldWithBoundaryOfDim_congr Ψ).2 isManifoldWithBoundaryOfDim_euclideanSpace, ?_⟩
  rw [← preimage_manifoldBoundary_of_homeomorph Ψ]
  exact notMem_manifoldBoundary_euclideanSpace _

/-- The Euclidean cone over a segment is a surface with boundary. Its apex is a boundary point. -/
theorem isManifoldWithBoundaryOfDim_kCone_Icc {ℓ : ℝ} (hℓ : 0 < ℓ) (e : L ≃ₜ Icc (0 : ℝ) ℓ) :
    IsManifoldWithBoundaryOfDim (KCone 0 L) 1 ∧
      (KCone.apex : KCone 0 L) ∈ manifoldBoundary (KCone 0 L) 1 := by
  have := e.symm.compactSpace
  let b₀ : L := e.symm ⟨0, le_rfl, hℓ.le⟩
  have : Nonempty L := ⟨b₀⟩
  obtain ⟨Φ, hΦ⟩ := exists_openCone_homeomorph (B := L)
  let e' : L ≃ₜ Icc (0 : ℝ) 1 := e.trans (iccHomeoI 0 ℓ hℓ)
  let Ψ : KCone 0 L ≃ₜ EuclideanHalfSpace 2 :=
    (Φ.symm.trans (OpenCone.congr e')).trans OpenCone.arcHomeomorph
  refine ⟨(isManifoldWithBoundaryOfDim_congr Ψ).2 isManifoldWithBoundaryOfDim_euclideanHalfSpace,
    ?_⟩
  rw [← preimage_manifoldBoundary_of_homeomorph Ψ, mem_preimage,
    mem_manifoldBoundary_euclideanHalfSpace]
  have h1 : Φ.symm KCone.apex = OpenCone.mk b₀ 0 := by
    rw [Homeomorph.symm_apply_eq, hΦ, NNReal.coe_zero, KCone.mk_zero]
  have h2 : Ψ KCone.apex = arcConePoint (e' b₀) 0 := by
    change OpenCone.arcHomeomorph (OpenCone.congr e' (Φ.symm KCone.apex)) = _
    rw [h1, OpenCone.congr_mk]
    rfl
  rw [h2, arcConePoint_zero, NNReal.coe_zero, zero_mul]

end Models

/-! ### Directions -/

/-- If every arc in `Q` is a neighbourhood of its interior points and if a ball about the apex of
the cone over `Y` is homeomorphic to an open subset of `Q`, then `Y` has at most two points. -/
theorem edist_eq_zero_of_arcs {Q Y : Type*} [TopologicalSpace Q] [PseudoEMetricSpace Y] {κ r : ℝ}
    (hr : 0 < r) (hκ : √κ * r < π) {χ : Metric.ball (KCone.apex : KCone κ Y) r → Q}
    (hχ : IsOpenEmbedding χ) (harc : ∀ {a b : ℝ} {g : ℝ → Q}, ContinuousOn g (Ioo a b) →
      InjOn g (Ioo a b) → ∀ t ∈ Ioo a b, g '' Ioo a b ∈ 𝓝 (g t)) (ξ η ζ : Y) :
    edist ξ η = 0 ∨ edist η ζ = 0 ∨ edist ζ ξ = 0 := by
  by_contra! hne
  have hpole {s : ℝ} (hs0 : 0 ≤ s) (hs : s < r) : √κ * s < π :=
    (mul_le_mul_of_nonneg_left hs.le (sqrt_nonneg _)).trans_lt hκ
  have hinj {s s' : ℝ} (hs0 : 0 ≤ s) (hs : s < r) (hs0' : 0 ≤ s') (hs' : s' < r) {v w : Y}
      (h : KCone.mk κ s v = KCone.mk κ s' w) : s = s' ∧ (s = 0 ∨ edist v w = 0) := by
    obtain ⟨h1, h2 | h2 | h2⟩ :=
      (KCone.mk_eq_mk_iff hs0 (hpole hs0 hs).le hs0' (hpole hs0' hs').le).1 h
    · exact ⟨h1, .inl h2⟩
    · exact absurd h2 (hpole hs0 hs).ne
    · exact ⟨h1, .inr h2⟩
  let o : Metric.ball (KCone.apex : KCone κ Y) r := ⟨KCone.apex, Metric.mem_ball_self hr⟩
  let Ψ : KCone κ Y → Q := Function.extend Subtype.val χ fun _ => χ o
  have hΨ {p : KCone κ Y} (hp : p ∈ Metric.ball KCone.apex r) : Ψ p = χ ⟨p, hp⟩ :=
    Subtype.val_injective.extend_apply χ _ ⟨p, hp⟩
  have hΨc : ContinuousOn Ψ (Metric.ball KCone.apex r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hχ.continuous.congr fun p => (hΨ p.2).symm
  have hΨi {p q : KCone κ Y} (hp : p ∈ Metric.ball KCone.apex r) (hq : q ∈ Metric.ball KCone.apex r)
      (h : Ψ p = Ψ q) : p = q := by
    rw [hΨ hp, hΨ hq] at h
    exact congrArg Subtype.val (hχ.injective h)
  have hmem {s : ℝ} (hs0 : 0 ≤ s) (hs : s < r) (v : Y) :
      (KCone.mk κ s v : KCone κ Y) ∈ Metric.ball KCone.apex r := by
    rwa [Metric.mem_ball, KCone.dist_apex_right, KCone.radius_mk hs0 (hpole hs0 hs).le]
  have hray (v : Y) : Continuous fun s : ℝ => KCone.mk κ s v :=
    KCone.continuous_mk.comp (continuous_id.prodMk continuous_const)
  -- the arc through the apex that consists of two rays
  let G (s : ℝ) : KCone κ Y := if 0 ≤ s then KCone.mk κ s ξ else KCone.mk κ (-s) η
  have hGc : Continuous G := by
    refine Continuous.if_le (hray ξ) ((hray η).comp continuous_neg) continuous_const continuous_id
      fun s hs => ?_
    obtain rfl : 0 = s := hs
    simp only [neg_zero, KCone.mk_zero]
  have hGm {s : ℝ} (hs : s ∈ Ioo (-r) r) : G s ∈ Metric.ball KCone.apex r := by
    by_cases h0 : 0 ≤ s
    · simp only [G, ite_eq_left h0]
      exact hmem h0 hs.2 _
    · simp only [G, ite_eq_right h0]
      exact hmem (by linarith) (by linarith [hs.1]) _
  have hGi : InjOn G (Ioo (-r) r) := by
    intro s hs s' hs' h
    by_cases h0 : 0 ≤ s <;> by_cases h0' : 0 ≤ s' <;>
      simp only [G, h0, h0', ite_true, ite_false] at h
    · exact (hinj h0 hs.2 h0' hs'.2 h).1
    · obtain ⟨h1, h2 | h2⟩ := hinj h0 hs.2 (by linarith) (by linarith [hs'.1]) h
      · linarith
      · exact absurd h2 hne.1
    · obtain ⟨h1, h2 | h2⟩ := hinj (by linarith) (by linarith [hs.1]) h0' hs'.2 h
      · linarith
      · exact absurd (edist_comm ξ η ▸ h2) hne.1
    · linarith [(hinj (by linarith) (by linarith [hs.1]) (by linarith) (by linarith [hs'.1]) h).1]
  have h1 := harc (g := Ψ ∘ G) (hΨc.comp hGc.continuousOn fun s hs => hGm hs)
    (fun s hs s' hs' h => hGi hs hs' (hΨi (hGm hs) (hGm hs') h)) 0 ⟨neg_lt_zero.2 hr, hr⟩
  have hG0 : G 0 = KCone.apex := by
    simp only [G, le_refl, ite_true, KCone.mk_zero]
  have h2 : Tendsto (fun s : ℝ => Ψ (KCone.mk κ s ζ)) (𝓝[>] 0) (𝓝 ((Ψ ∘ G) 0)) := by
    have h3 : ContinuousAt Ψ (KCone.mk κ 0 ζ) := by
      rw [KCone.mk_zero]
      exact hΨc.continuousAt (Metric.ball_mem_nhds _ hr)
    have h4 := (h3.comp (f := fun s : ℝ => KCone.mk κ s ζ) (hray ζ).continuousAt).tendsto
    simp only [Function.comp_apply, KCone.mk_zero] at h4
    rw [Function.comp_apply, hG0]
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨s', hs', h3⟩, hs⟩ := ((h2.eventually h1).and (Ioo_mem_nhdsGT hr)).exists
  have h4 := hΨi (hGm hs') (hmem hs.1.le hs.2 ζ) h3
  by_cases h0' : 0 ≤ s' <;> simp only [G, h0', ite_true, ite_false] at h4
  · obtain ⟨h5, h6 | h6⟩ := hinj h0' hs'.2 hs.1.le hs.2 h4
    · exact hs.1.ne' (h5 ▸ h6)
    · exact hne.2.2 (edist_comm ζ ξ ▸ h6)
  · obtain ⟨h5, h6 | h6⟩ := hinj (by linarith) (by linarith [hs'.1]) hs.1.le hs.2 h4
    · exact hs.1.ne' (h5 ▸ h6)
    · exact hne.2.1 h6

/-! ### Geodesic segments by strings -/

/-- If the distances are lengths of strings and if the points of every cell whose distance is
preserved are joined by shortest paths, then the space is geodesic. -/
theorem isGeodesicSpace_of_joined {Q T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)]
    {D : ∀ t, Set (X t)} {A : T → Type*} {C : CellAtlas Q D A} [MetricSpace Q] (hC : C.IsGlued)
    (hstep : ∀ {t : T} {a : A t} {p q : X t} {x y : Q}, C.Carries a p x → C.Carries a q y →
      dist x y = dist p q → ∃ γ : ℝ → Q, IsGeodesicSegment γ x y)
    (h : ∀ x y : Q, ∃ n, C.Joined n x y (dist x y)) : IsGeodesicSpace Q := by
  have hle {u v : Q} {M : ℝ} {m : ℕ} (hj : C.Joined m u v M) : dist u v ≤ M := by
    rw [← ENNReal.ofReal_le_ofReal_iff hj.nonneg, ← edist_dist]
    exact hC.edist_le hj
  have key (n : ℕ) : ∀ x y : Q, C.Joined n x y (dist x y) →
      ∃ γ : ℝ → Q, IsGeodesicSegment γ x y := by
    induction n with
    | zero =>
      rintro x _ ⟨rfl, -⟩
      exact ⟨fun _ => x, rfl, rfl, by simp⟩
    | succ n ih =>
      rintro x y ⟨t, a, p, q, z, hp, hq, hj⟩
      have h1 := hle (hp.joined hq le_rfl)
      have h2 := hle hj
      have h3 := dist_triangle x z y
      obtain ⟨σ, hσ⟩ := ih z y (by convert hj using 1; linarith)
      obtain ⟨γ, hγ⟩ := hstep hp hq (by linarith)
      obtain ⟨τ, hτ, -⟩ := exists_isGeodesicSegment_through hγ hσ (by linarith)
      exact ⟨τ, hτ⟩
  exact ⟨fun x y => (h x y).elim fun n hn => key n x y hn⟩

/-! ### The charts of the cones -/

section Charts

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A} {κ : ℝ} {K : ∀ t, ConeCharts κ (X t)}

/-- A ball about the apex of the cone over the link of `x` is homeomorphic to a neighbourhood of
`x`. -/
theorem exists_isOpenEmbedding_ball [MetricSpace P] (hC : C.IsGlued) {x : P} {ρ : ℝ}
    (hρ : C.IsConeRadius K x ρ) :
    ∃ χ : Metric.ball (KCone.apex : KCone κ (C.Link K x)) (ρ / 3) → P, IsOpenEmbedding χ ∧
      ∀ p : Metric.ball (KCone.apex : KCone κ (C.Link K x)) (ρ / 3),
        (p : KCone κ (C.Link K x)) = KCone.apex → χ p = x := by
  have h0 : 0 < ρ / 3 := by linarith [hρ.pos]
  let e := hρ.ballEquiv hC (le_refl (ρ / 3))
  refine ⟨Subtype.val ∘ e.symm, Metric.isOpen_eball.isOpenEmbedding_subtypeVal.comp
    e.symm.toHomeomorph.isOpenEmbedding, fun p hp => ?_⟩
  have h1 : e ⟨x, Metric.mem_eball_self (ENNReal.ofReal_pos.2 h0)⟩ = p :=
    Subtype.ext (hρ.logMap_self.trans hp.symm)
  rw [Function.comp_apply, ← h1, e.symm_apply_apply]

end Charts

/-! ### Links and the boundary -/

section Boundary

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A} {K : ∀ t, ConeCharts 0 (X t)} [MetricSpace P]
  (hL : HasConeLinks C K) (hC : C.IsGlued) {x : P}
include hL hC

private theorem aux_of_kCone
    (hM : IsManifoldWithBoundaryOfDim (KCone 0 (C.Link K x)) 1) :
    (∃ U : Set P, IsOpen U ∧ x ∈ U ∧ IsManifoldWithBoundaryOfDim U 1) ∧
      (x ∈ manifoldBoundary P 1 ↔
        (KCone.apex : KCone 0 (C.Link K x)) ∈ manifoldBoundary (KCone 0 (C.Link K x)) 1) := by
  obtain ⟨ρ, hρ⟩ := hL.exists_isConeRadius x
  obtain ⟨χ, hχ, hx⟩ := exists_isOpenEmbedding_ball hC hρ
  have h0 : 0 < ρ / 3 := by linarith [hρ.pos]
  let o : Metric.ball (KCone.apex : KCone 0 (C.Link K x)) (ρ / 3) :=
    ⟨KCone.apex, Metric.mem_ball_self h0⟩
  have hb := (Metric.isOpen_ball (x := (KCone.apex : KCone 0 (C.Link K x)))
    (ε := ρ / 3)).isOpenEmbedding_subtypeVal
  refine ⟨⟨range χ, hχ.isOpen_range, ⟨o, hx o rfl⟩, ?_⟩, ?_⟩
  · exact (isManifoldWithBoundaryOfDim_congr hχ.isEmbedding.toHomeomorph).1
      (hM.of_isOpenEmbedding hb)
  · have h1 := mem_manifoldBoundary_iff_of_isOpenEmbedding (k := 1) hχ o
    rw [hx o rfl] at h1
    exact h1.trans (mem_manifoldBoundary_iff_of_isOpenEmbedding (k := 1) hb o).symm

/-- **Interior points**: if the link of `x` is a circle, then `x` has a neighbourhood that is a
surface, and `x` is not on the boundary. -/
theorem exists_isManifoldWithBoundaryOfDim_of_circle {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : C.Link K x ≃ᵢ AddCircle ℓ) :
    (∃ U : Set P, IsOpen U ∧ x ∈ U ∧ IsManifoldWithBoundaryOfDim U 1) ∧
      x ∉ manifoldBoundary P 1 := by
  let _ : EMetricSpace (C.Link K x) := hL.linkMetric x
  obtain ⟨h1, h2⟩ := isManifoldWithBoundaryOfDim_kCone_circle hℓ e.toHomeomorph
  obtain ⟨h3, h4⟩ := aux_of_kCone hL hC h1
  exact ⟨h3, fun h => h2 (h4.1 h)⟩

/-- **Boundary points**: if the link of `x` is a segment, then `x` has a neighbourhood that is a
surface with boundary, and `x` is on the boundary. -/
theorem exists_isManifoldWithBoundaryOfDim_of_segment {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : C.Link K x ≃ᵢ Icc (0 : ℝ) ℓ) :
    (∃ U : Set P, IsOpen U ∧ x ∈ U ∧ IsManifoldWithBoundaryOfDim U 1) ∧
      x ∈ manifoldBoundary P 1 := by
  let _ : EMetricSpace (C.Link K x) := hL.linkMetric x
  obtain ⟨h1, h2⟩ := isManifoldWithBoundaryOfDim_kCone_Icc hℓ e.toHomeomorph
  obtain ⟨h3, h4⟩ := aux_of_kCone hL hC h1
  exact ⟨h3, h4.2 h2⟩

end Boundary

/-! ### Links of points of surfaces -/

section Surfaces

variable {P T : Type u} {E : T → Type u} [∀ t, NormedAddCommGroup (E t)]
  [∀ t, InnerProductSpace ℝ (E t)] [∀ t, FiniteDimensional ℝ (E t)]
  {D : ∀ t, Set (E t)} {H : ∀ t, Set (E t × E t)} {A : T → Type u} {C : CellAtlas P D A}

omit [∀ t, FiniteDimensional ℝ (E t)] in
/-- Opposite directions in a cell belong to a common two-dimensional cell, if every point belongs to
a two-dimensional cell. -/
theorem IsPureTwoDimensional.exists_carries_link_pi (hpure : IsPureTwoDimensional C)
    (h : C.IsPolyhedral 0 H) {x : P} {ρ : ℝ}
    (hρ : C.IsConeRadius (fun t => ConeCharts.euclidean (E t)) x ρ)
    {ξ η : C.Link (fun t => ConeCharts.euclidean (E t)) x} {i : Σ t, E t} {a : C.LinkCell x i}
    {v w : AngSphere (E i.1)}
    (hv : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries a v ξ)
    (hw : (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries a w η)
    (hvw : dist v w = π) :
    ∃ (t : T) (p : E t) (b : C.LinkCell x ⟨t, p⟩) (v' w' : AngSphere (E t)),
      Module.finrank ℝ (E t) = 2 ∧ (interior (D t)).Nonempty ∧
        (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries b v' ξ ∧
          (C.linkAtlas (fun t => ConeCharts.euclidean (E t)) x).Carries b w' η := by
  obtain ⟨t, p, b, v', ht, hi, hv'⟩ := hpure.exists_carries_link hρ ξ
  have hr : ρ / 2 ∈ Ioo 0 ρ := ⟨by linarith [hρ.pos], by linarith [hρ.pos]⟩
  obtain ⟨y, hy⟩ := hρ.exists_hasPolar hr ξ
  obtain ⟨z, hz⟩ := hρ.exists_hasPolar hr η
  have h1 := hρ.carries hr hy hv
  have h2 := hρ.carries hr hz hw
  have hneg : w = -v := by
    rw [← dist_eq_zero, dist_comm, AngSphere.dist_neg_left, hvw, sub_self]
  have hmid : (AffineMap.lineMap ((ConeCharts.euclidean (E i.1)).exp i.2 (ρ / 2) v)
      ((ConeCharts.euclidean (E i.1)).exp i.2 (ρ / 2) w) (2⁻¹ : ℝ) : E i.1) = i.2 := by
    rw [ConeCharts.exp_euclidean _ hr.1.le, ConeCharts.exp_euclidean _ hr.1.le, hneg,
      AngSphere.coe_neg, AffineMap.lineMap_apply_module]
    module
  obtain ⟨u', e', -, he', -⟩ := exists_carries_ends h h1 h2 (τ := 2⁻¹) (by norm_num)
    (hmid.symm ▸ a.2) b.2
  obtain ⟨q₀, hq₀, w', hw', -⟩ := hρ.exists_carries_of_hasPolar hr hz he'
  obtain rfl := b.2.unique hq₀
  exact ⟨t, p, b, v', w', ht, hi, hv', hw'⟩

/-- **Links of points of surfaces**: let `P` be a locally finite polyhedral space in which every
point belongs to a two-dimensional cell. If `P` is a surface with boundary, then the link of every
point is a circle or a segment. -/
theorem exists_circle_or_segment_of_isManifoldWithBoundaryOfDim [MetricSpace P]
    (h : C.IsPolyhedral 0 H) (hC : C.IsGlued) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2)
    (hpure : IsPureTwoDimensional C) (hM : IsManifoldWithBoundaryOfDim P 1) {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    (∃ ℓ : ℝ, 0 < ℓ ∧
        Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ AddCircle ℓ)) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧
        Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ Icc (0 : ℝ) ℓ) := by
  let K (t : T) : ConeCharts 0 (E t) := ConeCharts.euclidean (E t)
  have hK : ∀ t p, IsSphereLike 2 ((K t).Base p) := fun t _ => isSphereLike_angSphere (hdim t)
  obtain ⟨𝓡, h𝓡, hL⟩ := h.exists_hasPattern_linkAtlas K hx
  have hC' := C.isGlued_linkAtlas K x
  let _ : EMetricSpace (C.Link K x) := hL.emetricSpace hC'
  have := finite_linkCell hx
  choose hc K' hK' using fun i : Σ t, E t => hK i.1 i.2
  have hK1 (i : Σ t, E t) : (K' i).IsOneDimensional := isOneDimensional_of_isSphereLike (hK' i)
  have hcomp : ∀ i ∈ 𝓡.types, IsCompact (CellAtlas.linkShape D K i) := fun i hi =>
    (h𝓡.shape i hi).isClosed.isCompact
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius_of_finite K
    (by simpa only [CellAtlas.mem_range_chart_iff] using hx)
  have hr : 0 < ρ / 3 := by linarith [hρ.pos]
  have hne : Nonempty (C.Link K x) := by
    obtain ⟨t, a, ha, ht, hi⟩ := hpure x
    obtain ⟨p, hp⟩ := CellAtlas.mem_range_chart_iff.1 ha
    have : Nontrivial (E t) := Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
    obtain ⟨v, hv⟩ := exists_ne (0 : E t)
    obtain ⟨w, hw, -⟩ := exists_direction_ne ht (h.shape_eq t ▸ convex_polyhedron (H t)) hi hp.mem
      (AngSphere.normalize v hv)
    exact ⟨(C.linkAtlas K x).chart (⟨a, hp⟩ : C.LinkCell x ⟨t, p⟩) ⟨w, hw⟩⟩
  obtain ⟨χ, hχ, -⟩ := exists_isOpenEmbedding_ball hC hρ
  -- the link is connected
  have hconn : PreconnectedSpace (C.Link K x) := preconnectedSpace_of_isOpenEmbedding_ball hM hr hχ
  let _ : MetricSpace (C.Link K x) := metricSpaceOfPreconnectedSpace (C.Link K x)
  have hinf : Infinite (C.Link K x) := by
    have := hpure.neBot_link h hρ hne.some
    exact infinite_univ_iff.1 (infinite_of_mem_nhds hne.some univ_mem)
  -- there are at most two directions at every point of the link
  have hL' : HasConeLinks (C.linkAtlas K x) K' := .of_hasPattern hL h𝓡 K'
  have hcurv : CurvatureGE 1 (C.Link K x) := by
    refine ⟨fun c => (exists_isCBBOn_iff_directions hL' hC' hK1 c).2 fun ξ η ζ => ?_⟩
    obtain ⟨σ, hσ⟩ := hL'.exists_isConeRadius c
    obtain ⟨χ', hχ', -⟩ := exists_isOpenEmbedding_ball hC' hσ
    have hσ0 := hσ.pos
    have h0 {ξ η : (C.linkAtlas K x).Link K' c} (h : edist ξ η = 0) : ξ = η :=
      link_eq_of_edist_lt K' hK1 (h ▸ ENNReal.ofReal_pos.2 pi_pos)
    have := edist_eq_zero_of_arcs (by linarith) (hσ.sqrt_mul_lt ⟨by linarith, by linarith⟩) hχ'
      (fun hg hinj t ht => image_Ioo_mem_nhds_of_isOpenEmbedding_ball hM hr hχ hg hinj ht) ξ η ζ
    exact this.imp h0 (Or.imp h0 h0)
  -- shortest paths
  have hD (i : Σ t, E t) (a : C.LinkCell x i) : IsPolyhedralSet (CellAtlas.linkShape D K i) :=
    h𝓡.shape i (hL.mem_types a)
  have hle {i : Σ t, E t} {a : C.LinkCell x i} {p q : AngSphere (E i.1)} {ξ η : C.Link K x}
      (hp : (C.linkAtlas K x).Carries a p ξ) (hq : (C.linkAtlas K x).Carries a q η) :
      dist ξ η ≤ dist p q := by
    rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist]
    exact hC'.edist_le_dist hp hq
  have hseg {i : Σ t, E t} {a : C.LinkCell x i} {p q : AngSphere (E i.1)} {ξ η : C.Link K x}
      (hp : (C.linkAtlas K x).Carries a p ξ) (hq : (C.linkAtlas K x).Carries a q η)
      (hd : dist ξ η = dist p q) (hπ : dist p q < π) :
      ∃ γ : ℝ → C.Link K x, IsGeodesicSegment γ ξ η :=
    exists_isGeodesicSegment_of_carries (C := C.linkAtlas K x) (f := id) (K' i) (hD i a)
      (fun hp hq => hle hp hq) hp hq hπ hd
  have hgeo : IsGeodesicSpace (C.Link K x) := by
    refine isGeodesicSpace_of_joined hC' (fun {i a v w ξ η} hv hw hd => ?_) fun ξ η =>
      hL.exists_joined_eq hC' h𝓡 hcomp K' hK' (edist_ne_top ξ η)
    rcases (AngSphere.dist_le_pi v w).lt_or_eq with hπ | hπ
    · exact hseg hv hw hd hπ
    obtain ⟨t, p, b, v', w', ht, hi, hv', hw'⟩ := hpure.exists_carries_link_pi h hρ hv hw hπ
    have hπ' : dist v' w' = π := (hv.dist_eq hv' hw hw').symm.trans hπ
    obtain ⟨u, hu, huv, hd1⟩ := exists_direction_ne ht (h.shape_eq t ▸ convex_polyhedron (H t)) hi
      b.2.mem v'
    obtain ⟨μ, hμ⟩ := CellAtlas.exists_carries (C := C.linkAtlas K x) (s := ⟨t, p⟩) (p := u) hu b
    have h1 := AngSphere.dist_add_dist_eq_pi u hπ'
    have h2 := hle hv' hμ
    have h3 := hle hμ hw'
    have h4 := dist_triangle ξ μ η
    have h5 : 0 < dist v' u := dist_pos.2 huv.symm
    have hd' : dist ξ η = π := hd.trans hπ
    obtain ⟨γ, hγ⟩ := hseg hv' hμ (by linarith) hd1
    obtain ⟨γ', hγ'⟩ := hseg hμ hw' (by linarith) (by linarith)
    obtain ⟨τ, hτ, -⟩ := exists_isGeodesicSegment_through hγ hγ' (by linarith)
    exact ⟨τ, hτ⟩
  exact exists_isometryEquiv_addCircle_or_Icc hL h𝓡 hC' hcomp hK1

/-- **Polyhedral surfaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Section 4.2.3): let `P` be a locally finite polyhedral space in which every point belongs to a
two-dimensional cell. Then `P` is a surface with boundary if and only if the link of every point is
a circle or a segment. -/
theorem isManifoldWithBoundaryOfDim_iff_circle_or_segment [MetricSpace P]
    (h : C.IsPolyhedral 0 H) (hC : C.IsGlued) (hdim : ∀ t, Module.finrank ℝ (E t) ≤ 2)
    (hpure : IsPureTwoDimensional C)
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    IsManifoldWithBoundaryOfDim P 1 ↔ ∀ x,
      (∃ ℓ : ℝ, 0 < ℓ ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ AddCircle ℓ)) ∨
        ∃ ℓ : ℝ, 0 < ℓ ∧
          Nonempty (C.Link (fun t => ConeCharts.euclidean (E t)) x ≃ᵢ Icc (0 : ℝ) ℓ) := by
  have hL := HasConeLinks.of_finite h hfin fun t => ConeCharts.euclidean (E t)
  refine ⟨fun hM x => exists_circle_or_segment_of_isManifoldWithBoundaryOfDim h hC hdim hpure hM
    (hfin x), fun hx => isManifoldWithBoundaryOfDim_of_forall_exists_isOpen fun x => ?_⟩
  obtain ⟨ℓ, hℓ, ⟨e⟩⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩ := hx x
  · exact (exists_isManifoldWithBoundaryOfDim_of_circle hL hC hℓ e).1
  · exact (exists_isManifoldWithBoundaryOfDim_of_segment hL hC hℓ e).1

end Surfaces

end TopComb.CurvatureOfGluings
