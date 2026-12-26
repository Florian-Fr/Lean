module

public import TopComb.MetricCones.ShortestPaths
public import TopComb.MetricCones.Spheres
public import TopComb.MetricCones.Topology
public import TopComb.MetricCoverings.LocalProperties
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Local isometries between cones

* `isLocalIsometryAt_map`: a map between the bases that is a local isometry at `x` and does not
  increase distances induces a map between the cones that is a local isometry at the points
  `(r, x)`, except for the poles.
* `developingMap : KCone 0 ℝ → ℂ`, `(r, t) ↦ r e^{it}`: a local isometry outside the apex
  (`isLocalIsometryAt_developingMap`).
* `isFlat_compl_apex`: **the Euclidean cone without its apex is flat if the base is locally
  isometric to the line by a local isometry `ℝ → X`**, for instance if the base is a circle or the
  line.
-/

@[expose] public section

noncomputable section

open Real Set Filter TauCeti TopComb.Discontinuity TopComb.LengthSpaces TopComb.MetricCones
open TopComb.MetricCones.KCone TopComb.MetricCoverings TopComb.MetricGluing
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

/-! ### The projection of the line to the unit circle -/

theorem surjective_circlePoint : Function.Surjective circlePoint := fun x => by
  refine ⟨(x : ℂ).arg, AngSphere.ext ?_⟩
  rw [coe_circlePoint]
  have h := Complex.norm_mul_exp_arg_mul_I (x : ℂ)
  rwa [AngSphere.coe_norm, Complex.ofReal_one, one_mul] at h

/-- Every point of the circle has a parameter at distance at most `π` from a given number. -/
theorem exists_circlePoint_eq (t : ℝ) (x : AngSphere ℂ) :
    ∃ s, circlePoint s = x ∧ |s - t| ≤ π := by
  obtain ⟨s, rfl⟩ := surjective_circlePoint x
  have h2 : 0 < 2 * π := by positivity
  set k : ℤ := round ((s - t) / (2 * π))
  refine ⟨s - k * (2 * π), AngSphere.ext ?_, ?_⟩
  · rw [coe_circlePoint, coe_circlePoint, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by push_cast; ring⟩
  · have h3 : s - k * (2 * π) - t = ((s - t) / (2 * π) - k) * (2 * π) := by
      field_simp
      ring
    have h4 := abs_sub_round ((s - t) / (2 * π))
    rw [h3, abs_mul, abs_of_pos h2]
    nlinarith [pi_pos]

/-- The projection `t ↦ e^{it}` of the line to the circle is a local isometry. -/
theorem isLocalIsometry_circlePoint : IsLocalIsometry circlePoint := fun t => by
  refine ⟨Metric.ball t (π / 2), Metric.ball_mem_nhds t (by positivity), ?_, fun a ha b hb => ?_⟩
  · convert Metric.isOpen_ball (x := circlePoint t) (ε := π / 2)
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rwa [Metric.mem_ball, dist_circlePoint (by linarith [pi_pos])]
    · intro hx
      obtain ⟨s, rfl, hs⟩ := exists_circlePoint_eq t x
      rw [Metric.mem_ball, dist_circlePoint hs, ← Real.dist_eq] at hx
      exact ⟨s, hx, rfl⟩
  · have h := dist_triangle_right a b t
    rw [Metric.mem_ball] at ha hb
    rw [Real.dist_eq a b] at h
    rw [edist_dist, edist_dist, dist_circlePoint (by linarith), Real.dist_eq]

theorem angDist_le_of_edist_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {x y : X} {x' y' : Y} (h : edist x' y' ≤ edist x y) : angDist x' y' ≤ angDist x y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (angDist_nonneg _ _), ofReal_angDist, ofReal_angDist]
  exact min_le_min_right _ h

theorem angDist_circlePoint_le (s t : ℝ) :
    angDist (circlePoint s) (circlePoint t) ≤ angDist s t :=
  angDist_le_of_edist_le (isLocalIsometry_circlePoint.edist_le s t)

/-! ### The induced maps between cones -/

section Map

variable {κ r : ℝ} {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {f : X → Y}

/-- **A local isometry of the bases induces a local isometry of the cones outside the poles.** -/
theorem isLocalIsometryAt_map (hf : ∀ x y, angDist (f x) (f y) ≤ angDist x y) {x : X}
    (h : IsLocalIsometryAt f x) (hr : 0 < r) (hr' : √κ * r < π) :
    IsLocalIsometryAt (map f hf : KCone κ X → KCone κ Y) (mk κ r x) := by
  obtain ⟨W, hW, ho, hd⟩ := h
  let F (p : {r : ℝ // 0 < r ∧ √κ * r < π} × X) : KCone κ X := mk κ p.1 p.2
  refine ⟨F '' (Prod.snd ⁻¹' W), ?_, ?_, ?_⟩
  · exact isOpenEmbedding_mk.isOpenMap.image_mem_nhds (x := (⟨r, hr, hr'⟩, x))
      (continuous_snd.continuousAt.preimage_mem_nhds hW)
  · have h1 : map f hf '' (F '' (Prod.snd ⁻¹' W)) =
        (fun p : {r : ℝ // 0 < r ∧ √κ * r < π} × Y => mk κ p.1 p.2) '' (Prod.snd ⁻¹' (f '' W)) := by
      ext q
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨(p.1, f p.2), mem_image_of_mem f hp, rfl⟩
      · rintro ⟨⟨s, _⟩, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨(s, y), hy, rfl⟩, rfl⟩
    rw [h1]
    exact isOpenEmbedding_mk.isOpenMap _ (ho.preimage continuous_snd)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 : angDist (f p.2) (f q.2) = angDist p.2 q.2 := by
      rw [angDist, angDist, hd _ hp _ hq]
    rw [edist_dist, edist_dist, map_mk, map_mk,
      dist_mk_mk p.1.2.1.le p.1.2.2.le q.1.2.1.le q.1.2.2.le,
      dist_mk_mk p.1.2.1.le p.1.2.2.le q.1.2.1.le q.1.2.2.le, h1]

end Map

/-! ### Flat cones -/

/-- The map `(r, t) ↦ r e^{it}` from the Euclidean cone over the line to the plane. -/
def developingMap (p : KCone 0 ℝ) : ℂ :=
  euclideanEquiv ℂ (map circlePoint angDist_circlePoint_le p)

theorem developingMap_mk {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    developingMap (mk 0 r t) = r * Complex.exp (t * Complex.I) := by
  rw [developingMap, map_mk, euclideanEquiv_mk hr, coe_circlePoint, Complex.real_smul]

/-- **The map from the cone over the line to the plane is a local isometry outside the apex.** -/
theorem isLocalIsometryAt_developingMap {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IsLocalIsometryAt developingMap (mk 0 r t) :=
  ((euclideanEquiv ℂ).isLocalIsometry _).comp
    (isLocalIsometryAt_map angDist_circlePoint_le (isLocalIsometry_circlePoint t) hr
      (by simp [pi_pos]))

/-- If two maps from the same space are local isometries at a point, the images have isometric
neighbourhoods. The neighbourhood in `X` may be taken in an open subset `A`. -/
theorem exists_isometryEquiv_of_isLocalIsometryAt {Z X Y : Type*} [EMetricSpace Z] [EMetricSpace X]
    [EMetricSpace Y] {f : Z → X} {g : Z → Y} {z : Z} (hf : IsLocalIsometryAt f z)
    (hg : IsLocalIsometryAt g z) {A : Set X} (hA : IsOpen A) (hz : f z ∈ A) :
    ∃ U ∈ 𝓝 (⟨f z, hz⟩ : A), ∃ V : Set Y, IsOpen V ∧ Nonempty (U ≃ᵢ V) := by
  obtain ⟨r, hr, h1, h2⟩ := hf.exists_forall_le
  obtain ⟨s, hs, h3, h4⟩ := hg.exists_forall_le
  obtain ⟨u, hu, hA'⟩ := Metric.nhds_basis_eball.mem_iff.1 (hA.mem_nhds hz)
  set ε := min (min r s) u
  have hε : 0 < ε := lt_min (lt_min hr hs) hu
  have h5 := h2 ε ((min_le_left _ _).trans (min_le_left _ _))
  have h6 := h4 ε ((min_le_left _ _).trans (min_le_right _ _))
  let i : Metric.eball z ε → Metric.eball (⟨f z, hz⟩ : A) ε := fun a =>
    ⟨⟨f a, hA' (Metric.eball_subset_eball (min_le_right _ _)
      (h5.le (mem_image_of_mem f a.2)))⟩, h5.le (mem_image_of_mem f a.2)⟩
  let j : Metric.eball z ε → Metric.eball (g z) ε := fun a =>
    ⟨g a, h6.le (mem_image_of_mem g a.2)⟩
  have hi : Isometry i := fun a b => h1 a (Metric.eball_subset_eball
    ((min_le_left _ _).trans (min_le_left _ _)) a.2) b (Metric.eball_subset_eball
    ((min_le_left _ _).trans (min_le_left _ _)) b.2)
  have hj : Isometry j := fun a b => h3 a (Metric.eball_subset_eball
    ((min_le_left _ _).trans (min_le_right _ _)) a.2) b (Metric.eball_subset_eball
    ((min_le_left _ _).trans (min_le_right _ _)) b.2)
  have hi' : Function.Surjective i := by
    rintro ⟨⟨x, hx⟩, hx'⟩
    obtain ⟨a, ha, rfl⟩ := h5.ge hx'
    exact ⟨⟨a, ha⟩, rfl⟩
  have hj' : Function.Surjective j := by
    rintro ⟨x, hx'⟩
    obtain ⟨a, ha, rfl⟩ := h6.ge hx'
    exact ⟨⟨a, ha⟩, rfl⟩
  exact ⟨_, Metric.eball_mem_nhds _ hε, _, Metric.isOpen_eball,
    ⟨(IsometryEquiv.mk (Equiv.ofBijective i ⟨hi.injective, hi'⟩) hi).symm.trans
      (IsometryEquiv.mk (Equiv.ofBijective j ⟨hj.injective, hj'⟩) hj)⟩⟩

/-- **Cones over one-dimensional spaces are flat outside the apex**: if there is a surjective local
isometry from the line to `X`, then the Euclidean cone over `X` without its apex is locally
isometric to the plane. -/
theorem isLocallyIsometricTo_compl_apex {X : Type*} [EMetricSpace X] {q : ℝ → X}
    (hq : IsLocalIsometry q) (hs : Function.Surjective q) :
    IsLocallyIsometricTo ({apex}ᶜ : Set (KCone 0 X)) ℂ := by
  rintro ⟨p, hp⟩
  have hq' (s t : ℝ) : angDist (q s) (q t) ≤ angDist s t := angDist_le_of_edist_le (hq.edist_le s t)
  rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, hr, -, rfl⟩
  · exact (hp rfl).elim
  · refine (hp ?_).elim
    rw [mem_singleton_iff, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
  · obtain ⟨t, rfl⟩ := hs x
    exact exists_isometryEquiv_of_isLocalIsometryAt
      (isLocalIsometryAt_map hq' (hq t) hr (by simp [pi_pos]))
      (isLocalIsometryAt_developingMap hr t) isOpen_compl_singleton hp

theorem isFlat_of_isLocallyIsometricTo_complex {X : Type*} [EMetricSpace X]
    (h : IsLocallyIsometricTo X ℂ) : IsFlat X := by
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toIsometryEquiv
  refine ⟨2, fun x => ?_⟩
  obtain ⟨U, hU, V, hV, ⟨i⟩⟩ := h x
  exact ⟨U, hU, e '' V, e.toHomeomorph.isOpenMap V hV, 
    ⟨i.trans (IsometryEquiv.mk (e.toEquiv.image V) fun a b => e.edist_eq a b)⟩⟩

theorem isFlat_compl_apex {X : Type*} [EMetricSpace X] {q : ℝ → X}
    (hq : IsLocalIsometry q) (hs : Function.Surjective q) :
    IsFlat ({apex}ᶜ : Set (KCone 0 X)) :=
  isFlat_of_isLocallyIsometricTo_complex (isLocallyIsometricTo_compl_apex hq hs)

end TopComb.ConeCurvature
