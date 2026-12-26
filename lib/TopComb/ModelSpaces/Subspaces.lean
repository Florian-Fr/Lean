module

public import TopComb.NormalBalls.Basic
public import TopComb.MetricCoverings.LocalProperties
public import TopComb.MetricCones.ConvexSets
public import TopComb.AlexandrovSpaces.Basic
public import TopComb.LengthStructures.LocalProperties

/-!
# Curvature bounds of convex and of open subsets

* `isCATSpace_of_isMetricallyConvex`, `isCBBSpace_of_isMetricallyConvex`,
  `curvatureLE_of_isMetricallyConvex`, `curvatureGE_of_isMetricallyConvex`,
  `isAlexandrov_of_isMetricallyConvex`: a convex subset inherits the curvature bounds, in the large
  and locally. A set is convex if two of its points are joined by a shortest path in the set.
* `curvatureLE_subtype_iff`, `curvatureGE_subtype_iff`: an open subset with the restricted distance
  has a curvature bound if and only if each of its points has a neighbourhood in the whole space in
  which the comparison holds.
* `curvatureLE_of_isOpen`, `curvatureGE_of_isOpen`: **an open subset of a length space with its
  induced length metric inherits the curvature bounds.** The space with this metric is a type `Y`
  with a bijection `e : Y ≃ A` such that `edist y y' = intrinsicEDist (e y) (e y')`; for connected
  `A` it exists (`exists_metricSpace_of_isOpen`).
* `CurvatureBoundedBelow X`: every point has a neighbourhood with a lower curvature bound that may
  depend on the point. `curvatureBoundedAbove_iff`, `curvatureBoundedBelow_iff`: these conditions by
  neighbourhoods that are spaces of bounded curvature for their induced length metrics.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 4.2,
4.6 and 9.1.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCoverings
  TopComb.MetricCones TopComb.NormalBalls TopComb.AlexandrovSpaces
open scoped ENNReal Topology

namespace TopComb.ModelSpaces

universe u

variable {κ : ℝ}

/-! ### Convex subsets -/

section Convex

variable {X : Type*} [MetricSpace X] {A : Set X}

private theorem exists_segment_of_convex (hA : IsMetricallyConvex A) (x y : A) :
    ∃ γ : ℝ → A, IsGeodesicSegment γ x y :=
  (isStrictlyIntrinsic_iff_isGeodesicSpace.1 hA.1).exists_isGeodesicSegment x y

/-- **A convex subset of a CAT(κ) space** is a CAT(κ) space. -/
theorem isCATSpace_of_isMetricallyConvex [IsCATSpace κ X] (hA : IsMetricallyConvex A) :
    IsCATSpace κ A :=
  .of_isometry isometry_subtype_coe fun x y _ => exists_segment_of_convex hA x y

/-- **A convex subset of a CBB(κ) space** is a CBB(κ) space. -/
theorem isCBBSpace_of_isMetricallyConvex [IsCBBSpace κ X] (hA : IsMetricallyConvex A) :
    IsCBBSpace κ A :=
  .of_isometry isometry_subtype_coe fun x y _ => exists_segment_of_convex hA x y

/-- **A convex subset of a space of curvature at most `κ`** has curvature at most `κ`. -/
theorem curvatureLE_of_isMetricallyConvex [CurvatureLE κ X] (hA : IsMetricallyConvex A) :
    CurvatureLE κ A := by
  refine ⟨fun p => ?_⟩
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := κ) (p : X)
  exact ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
    fun {x y} _ _ _ => exists_segment_of_convex hA x y,
    fun hx hy hz hm hp => h.dist_le hx hy hz hm hp⟩

/-- **A convex subset of a space of curvature at least `κ`** has curvature at least `κ`. -/
theorem curvatureGE_of_isMetricallyConvex [CurvatureGE κ X] (hA : IsMetricallyConvex A) :
    CurvatureGE κ A := by
  refine ⟨fun p => ?_⟩
  obtain ⟨U, hU, h⟩ := CurvatureGE.exists_isCBBOn (κ := κ) (p : X)
  exact ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
    fun {x y} _ _ _ => exists_segment_of_convex hA x y,
    fun hx hy hz hm hp => h.le_dist hx hy hz hm hp⟩

/-- **A closed convex subset of an Alexandrov space** of curvature at least `κ` is an Alexandrov
space of curvature at least `κ`. -/
theorem isAlexandrov_of_isMetricallyConvex [h : IsAlexandrov κ X] (hA : IsMetricallyConvex A)
    (hc : IsClosed A) : IsAlexandrov κ A :=
  { isCBBSpace_of_isMetricallyConvex hA with
    completeSpace := by
      have := h.completeSpace
      exact hc.completeSpace_coe
    isGeodesicSpace := isStrictlyIntrinsic_iff_isGeodesicSpace.1 hA.1
    sqrt_mul_dist_le := fun x y => h.sqrt_mul_dist_le x y }

end Convex

/-! ### Open subsets with the restricted distance -/

section Open

variable {X : Type*} [MetricSpace X] {A : Set X}

private theorem mem_ball_of_between {p a b m : X} {r : ℝ} (ha : a ∈ ball p (r / 3))
    (hb : b ∈ ball p (r / 3)) (hm : dist a m + dist m b = dist a b) : m ∈ ball p r := by
  rw [Metric.mem_ball] at *
  have h1 := dist_triangle_right a b p
  have h2 := dist_triangle m a p
  have h3 := dist_nonneg (x := m) (y := b)
  rw [dist_comm m a] at h2
  linarith

/-- A geodesic segment of `X` between points near `p ∈ A` is a geodesic segment of `A`. -/
private theorem exists_segment_subtype {p : A} {r : ℝ} (hr : ball (p : X) r ⊆ A) {x y : A}
    (hx : (x : X) ∈ ball (p : X) (r / 3)) (hy : (y : X) ∈ ball (p : X) (r / 3))
    (h : ∃ γ : ℝ → X, IsGeodesicSegment γ x y) : ∃ γ : ℝ → A, IsGeodesicSegment γ x y := by
  classical
  obtain ⟨γ, hγ⟩ := h
  have hm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ A :=
    hr (mem_ball_of_between hx hy (hγ.dist_add_dist ht))
  have e {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ((if h : γ t ∈ A then ⟨γ t, h⟩ else x : A) : X) = γ t := by rw [dite_eq_left (hm ht)]
  refine ⟨fun t => if h : γ t ∈ A then ⟨γ t, h⟩ else x, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · rw [e (by simp), hγ.source]
  · rw [e (by simp), hγ.target]
  · intro s hs t ht
    rw [Subtype.dist_eq, e hs, e ht, hγ.dist_eq s hs t ht]
    rfl

/-- **An open subset with the restricted distance** has curvature at most `κ` if and only if each
of its points has a neighbourhood in the space in which the comparison holds. -/
theorem curvatureLE_subtype_iff (hA : IsOpen A) :
    CurvatureLE κ A ↔ ∀ x ∈ A, ∃ U ∈ 𝓝 x, IsCATOn κ U := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, hc⟩ := h.exists_isCATOn ⟨x, hx⟩
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨s, hs, hsA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds hx)
    have hsub : ball x (min r s) ⊆ A := (ball_subset_ball (min_le_right _ _)).trans hsA
    have hm {y : X} (hy : y ∈ ball x (min r s / 3)) : ∃ h : y ∈ A, (⟨y, h⟩ : A) ∈ U := by
      have h3 : 0 < min r s := lt_min hr hs
      have hy' : y ∈ ball x (min r s) := ball_subset_ball (by linarith) hy
      exact ⟨hsub hy', hrU (Metric.mem_ball.2
        ((Metric.mem_ball.1 hy').trans_le (min_le_left _ _)))⟩
    refine ⟨ball x (min r s / 3), ball_mem_nhds _ (by positivity), fun {y z} hy hz hd => ?_,
      fun {y z w m} hy hz hw hyz hp => ?_⟩
    · obtain ⟨_, hy⟩ := hm hy
      obtain ⟨_, hz⟩ := hm hz
      obtain ⟨γ, hγ⟩ := hc.exists_isGeodesicSegment hy hz hd
      exact ⟨_, hγ.comp_isometry isometry_subtype_coe⟩
    · have h1 := hsub (mem_ball_of_between hy hz hyz)
      obtain ⟨_, hy⟩ := hm hy
      obtain ⟨_, hz⟩ := hm hz
      obtain ⟨_, hw⟩ := hm hw
      have := hc.dist_le hy hz hw (m := ⟨m, h1⟩)
      simp only [Subtype.dist_eq] at this
      exact this hyz hp
  · refine fun h => ⟨fun x => ?_⟩
    obtain ⟨U, hU, hc⟩ := h x x.2
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hA.mem_nhds x.2))
    have h1 : ball (x : X) (r / 3) ⊆ U :=
      (ball_subset_ball (by linarith)).trans (hrU.trans inter_subset_left)
    refine ⟨Subtype.val ⁻¹' ball (x : X) (r / 3),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity)),
      fun {y z} hy hz hd => ?_, fun {y z w m} hy hz hw hyz hp => ?_⟩
    · exact exists_segment_subtype (hrU.trans inter_subset_right) hy hz
        (hc.exists_isGeodesicSegment (h1 hy) (h1 hz) hd)
    · have := hc.dist_le (h1 hy) (h1 hz) (h1 hw) (m := (m : X))
      simp only [Subtype.dist_eq] at hyz hp ⊢
      exact this hyz hp

/-- **An open subset with the restricted distance** has curvature at least `κ` if and only if each
of its points has a neighbourhood in the space in which the comparison holds. -/
theorem curvatureGE_subtype_iff (hA : IsOpen A) :
    CurvatureGE κ A ↔ ∀ x ∈ A, ∃ U ∈ 𝓝 x, IsCBBOn κ U := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, hc⟩ := h.exists_isCBBOn ⟨x, hx⟩
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨s, hs, hsA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds hx)
    have hsub : ball x (min r s) ⊆ A := (ball_subset_ball (min_le_right _ _)).trans hsA
    have hm {y : X} (hy : y ∈ ball x (min r s / 3)) : ∃ h : y ∈ A, (⟨y, h⟩ : A) ∈ U := by
      have h3 : 0 < min r s := lt_min hr hs
      have hy' : y ∈ ball x (min r s) := ball_subset_ball (by linarith) hy
      exact ⟨hsub hy', hrU (Metric.mem_ball.2
        ((Metric.mem_ball.1 hy').trans_le (min_le_left _ _)))⟩
    refine ⟨ball x (min r s / 3), ball_mem_nhds _ (by positivity), fun {y z} hy hz hd => ?_,
      fun {y z w m} hy hz hw hyz hp => ?_⟩
    · obtain ⟨_, hy⟩ := hm hy
      obtain ⟨_, hz⟩ := hm hz
      obtain ⟨γ, hγ⟩ := hc.exists_isGeodesicSegment hy hz hd
      exact ⟨_, hγ.comp_isometry isometry_subtype_coe⟩
    · have h1 := hsub (mem_ball_of_between hy hz hyz)
      obtain ⟨_, hy⟩ := hm hy
      obtain ⟨_, hz⟩ := hm hz
      obtain ⟨_, hw⟩ := hm hw
      have := hc.le_dist hy hz hw (m := ⟨m, h1⟩)
      simp only [Subtype.dist_eq] at this
      exact this hyz hp
  · refine fun h => ⟨fun x => ?_⟩
    obtain ⟨U, hU, hc⟩ := h x x.2
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hA.mem_nhds x.2))
    have h1 : ball (x : X) (r / 3) ⊆ U :=
      (ball_subset_ball (by linarith)).trans (hrU.trans inter_subset_left)
    refine ⟨Subtype.val ⁻¹' ball (x : X) (r / 3),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity)),
      fun {y z} hy hz hd => ?_, fun {y z w m} hy hz hw hyz hp => ?_⟩
    · exact exists_segment_subtype (hrU.trans inter_subset_right) hy hz
        (hc.exists_isGeodesicSegment (h1 hy) (h1 hz) hd)
    · have := hc.le_dist (h1 hy) (h1 hz) (h1 hw) (m := (m : X))
      simp only [Subtype.dist_eq] at hyz hp ⊢
      exact this hyz hp

/-! ### Local isometries at a point -/

variable {Y : Type*} [MetricSpace Y] {f : X → Y} {x : X}

/-- A local isometry at `x` restricts to an isometry of arbitrarily small balls. -/
private theorem exists_equiv_ball (hf : IsLocalIsometryAt f x) {U : Set X} (hU : U ∈ 𝓝 x)
    {V : Set Y} (hV : V ∈ 𝓝 (f x)) : ∃ (B : Set X) (C : Set Y), IsOpen B ∧ IsOpen C ∧ x ∈ B ∧
      f x ∈ C ∧ B ⊆ U ∧ C ⊆ V ∧ Nonempty (B ≃ᵢ C) := by
  obtain ⟨r, hr, h, him⟩ := isLocalIsometryAt_iff_exists_eball.1 hf
  obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_eball.mem_iff.1 hU
  obtain ⟨t, ht, htV⟩ := Metric.nhds_basis_eball.mem_iff.1 hV
  have hq : 0 < min r (min s t) := lt_min hr (lt_min hs ht)
  have hsub : eball x (min r (min s t)) ⊆ eball x r := Metric.eball_subset_eball (min_le_left _ _)
  have him' := image_eball_eq_of_le (min_le_left r (min s t)) h him.ge
  have hiso : Isometry fun a : eball x (min r (min s t)) => f a :=
    fun a b => h a (hsub a.2) b (hsub b.2)
  have hrange : range (fun a : eball x (min r (min s t)) => f a) =
      eball (f x) (min r (min s t)) := by rw [← him', image_eq_range]
  refine ⟨eball x (min r (min s t)), range fun a : eball x (min r (min s t)) => f a,
    Metric.isOpen_eball, hrange ▸ Metric.isOpen_eball, Metric.mem_eball_self hq,
    hrange ▸ Metric.mem_eball_self hq, ?_, ?_, ⟨hiso.isometryEquivOnRange⟩⟩
  · exact (Metric.eball_subset_eball ((min_le_right _ _).trans (min_le_left _ _))).trans hsU
  · rw [hrange]
    exact (Metric.eball_subset_eball ((min_le_right _ _).trans (min_le_right _ _))).trans htV

private theorem _root_.TopComb.LengthSpaces.IsCATOn.curvatureLE_subtype {B U : Set X}
    (hB : IsOpen B) (h : IsCATOn κ U) (hBU : B ⊆ U) : CurvatureLE κ B :=
  (curvatureLE_subtype_iff hB).2 fun _ hx => ⟨B, hB.mem_nhds hx, h.mono hBU⟩

private theorem _root_.TopComb.LengthSpaces.IsCBBOn.curvatureGE_subtype {B U : Set X}
    (hB : IsOpen B) (h : IsCBBOn κ U) (hBU : B ⊆ U) : CurvatureGE κ B :=
  (curvatureGE_subtype_iff hB).2 fun _ hx => ⟨B, hB.mem_nhds hx, h.mono hBU⟩

/-- An upper curvature bound near a point is invariant under a local isometry at the point. -/
theorem exists_isCATOn_iff_of_isLocalIsometryAt (hf : IsLocalIsometryAt f x) :
    (∃ U ∈ 𝓝 x, IsCATOn κ U) ↔ ∃ V ∈ 𝓝 (f x), IsCATOn κ V := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨B, C, hB, hC, -, hx', hBU, -, ⟨e⟩⟩ := exists_equiv_ball hf hU Filter.univ_mem
    have := h.curvatureLE_subtype hB hBU
    exact (curvatureLE_subtype_iff hC).1
      ((e.symm.isLocalIsometry).curvatureLE κ) _ hx'
  · rintro ⟨V, hV, h⟩
    obtain ⟨B, C, hB, hC, hx, -, -, hCV, ⟨e⟩⟩ := exists_equiv_ball hf Filter.univ_mem hV
    have := h.curvatureLE_subtype hC hCV
    exact (curvatureLE_subtype_iff hB).1
      ((e.isLocalIsometry).curvatureLE κ) _ hx

/-- A lower curvature bound near a point is invariant under a local isometry at the point. -/
theorem exists_isCBBOn_iff_of_isLocalIsometryAt (hf : IsLocalIsometryAt f x) :
    (∃ U ∈ 𝓝 x, IsCBBOn κ U) ↔ ∃ V ∈ 𝓝 (f x), IsCBBOn κ V := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨B, C, hB, hC, -, hx', hBU, -, ⟨e⟩⟩ := exists_equiv_ball hf hU Filter.univ_mem
    have := h.curvatureGE_subtype hB hBU
    exact (curvatureGE_subtype_iff hC).1
      ((e.symm.isLocalIsometry).curvatureGE κ) _ hx'
  · rintro ⟨V, hV, h⟩
    obtain ⟨B, C, hB, hC, hx, -, -, hCV, ⟨e⟩⟩ := exists_equiv_ball hf Filter.univ_mem hV
    have := h.curvatureGE_subtype hC hCV
    exact (curvatureGE_subtype_iff hB).1
      ((e.isLocalIsometry).curvatureGE κ) _ hx

end Open

/-! ### Subsets with the induced length metric -/

section LengthMetric

variable {X : Type*} [MetricSpace X] {A : Set X} {Y : Type*} [MetricSpace Y] {e : Y ≃ A}

/-- The length metric of a subset agrees with the metric of the space near the points of the
interior. -/
theorem isLocalIsometryAt_coe [IsLengthSpace X]
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) {y : Y} (hy : A ∈ 𝓝 (e y : X)) :
    IsLocalIsometryAt (fun y => (e y : X)) y := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_eball.mem_iff.1 hy
  have hr' : 0 < r / 2 := ENNReal.half_pos hr.ne'
  have hd {a b : A} (ha : edist (e y : X) a < r / 2) (hb : edist (e y : X) b < r / 2) :
      intrinsicEDist a b = edist (a : X) b :=
    intrinsicEDist_eq_edist_of_eball_subset (p := (e y : X))
      (by rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]) ha hb
  have hle (a b : Y) : edist (e a : X) (e b) ≤ edist a b := by
    rw [he]; exact edist_le_intrinsicEDist (e a) (e b)
  refine ⟨{a | edist (e y : X) (e a) < r / 2}, ?_, ?_, fun a ha b hb => ?_⟩
  · filter_upwards [Metric.eball_mem_nhds y hr'] with a ha
    rw [Metric.mem_eball, edist_comm] at ha
    exact (hle y a).trans_lt ha
  · convert Metric.isOpen_eball (x := (e y : X)) (r := r / 2)
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Metric.mem_eball, edist_comm]; exact ha
    · intro hx
      rw [Metric.mem_eball, edist_comm] at hx
      have hxA : x ∈ A := h (by
        rw [Metric.mem_eball, edist_comm]; exact hx.trans_le ENNReal.half_le_self)
      exact ⟨e.symm ⟨x, hxA⟩, by simpa using hx, by simp⟩
  · rw [he, hd ha hb]

/-- An open subset of a length space with its length metric has curvature at most `κ` if and only if
each of its points has a neighbourhood in the space in which the comparison holds. -/
theorem curvatureLE_iff_of_isOpen [IsLengthSpace X] (hA : IsOpen A)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) :
    CurvatureLE κ Y ↔ ∀ x ∈ A, ∃ U ∈ 𝓝 x, IsCATOn κ U := by
  have key (y : Y) := exists_isCATOn_iff_of_isLocalIsometryAt (κ := κ)
    (isLocalIsometryAt_coe he (hA.mem_nhds (e y).2))
  refine ⟨fun h x hx => ?_, fun h => ⟨fun y => (key y).2 (h _ (e y).2)⟩⟩
  simpa using (key (e.symm ⟨x, hx⟩)).1 (h.exists_isCATOn _)

/-- An open subset of a length space with its length metric has curvature at least `κ` if and only
if each of its points has a neighbourhood in the space in which the comparison holds. -/
theorem curvatureGE_iff_of_isOpen [IsLengthSpace X] (hA : IsOpen A)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) :
    CurvatureGE κ Y ↔ ∀ x ∈ A, ∃ U ∈ 𝓝 x, IsCBBOn κ U := by
  have key (y : Y) := exists_isCBBOn_iff_of_isLocalIsometryAt (κ := κ)
    (isLocalIsometryAt_coe he (hA.mem_nhds (e y).2))
  refine ⟨fun h x hx => ?_, fun h => ⟨fun y => (key y).2 (h _ (e y).2)⟩⟩
  simpa using (key (e.symm ⟨x, hx⟩)).1 (h.exists_isCBBOn _)

/-- **An open subset of a length space of curvature at most `κ`** has curvature at most `κ` for its
induced length metric (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example
9.1.4). -/
theorem curvatureLE_of_isOpen [IsLengthSpace X] [h : CurvatureLE κ X] (hA : IsOpen A)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) : CurvatureLE κ Y :=
  (curvatureLE_iff_of_isOpen hA he).2 fun x _ => h.exists_isCATOn x

/-- **An open subset of a length space of curvature at least `κ`** has curvature at least `κ` for
its induced length metric (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Example 4.2.3 for `κ = 0`). -/
theorem curvatureGE_of_isOpen [IsLengthSpace X] [h : CurvatureGE κ X] (hA : IsOpen A)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) : CurvatureGE κ Y :=
  (curvatureGE_iff_of_isOpen hA he).2 fun x _ => h.exists_isCBBOn x

end LengthMetric

/-- **The length metric of a connected open subset** of a length space is a metric, and the subset
with this metric is a length space. -/
theorem exists_metricSpace_of_isOpen {X : Type u} [MetricSpace X] [IsLengthSpace X] {A : Set X}
    (hA : IsOpen A) (hc : IsPreconnected A) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ A), IsLengthSpace Y ∧
      ∀ y y', edist y y' = intrinsicEDist (e y) (e y') := by
  let m : MetricSpace A := @EMetricSpace.toMetricSpace _ intrinsicEMetricSpace fun x y => by
    rw [intrinsicEMetricSpace_edist]; exact intrinsicEDist_ne_top_of_isOpen hA hc x y
  have he (x y : A) : @edist A m.toPseudoEMetricSpace.toEDist x y = intrinsicEDist x y :=
    intrinsicEMetricSpace_edist x y
  exact ⟨A, m, .refl A, @isLengthSpace_of_edist_eq_intrinsicEDist A A _ m.toPseudoEMetricSpace
    (.refl A) he, he⟩

/-! ### Curvature bounds that depend on the point -/

/-- **Curvature bounded below**: every point has a neighbourhood with a lower curvature bound, which
may depend on the point (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 4.6.5). For upper bounds see `TopComb.NormalBalls.CurvatureBoundedAbove`. -/
class CurvatureBoundedBelow (X : Type*) [MetricSpace X] : Prop where
  /-- Every point has a neighbourhood with a lower curvature bound. -/
  exists_isCBBOn (p : X) : ∃ (κ : ℝ), ∃ U ∈ 𝓝 p, IsCBBOn κ U

/-- A space of curvature at least `κ` has curvature bounded below. -/
theorem _root_.TopComb.LengthSpaces.CurvatureGE.curvatureBoundedBelow {X : Type*} [MetricSpace X]
    (κ : ℝ) [CurvatureGE κ X] : CurvatureBoundedBelow X :=
  ⟨fun p => ⟨κ, CurvatureGE.exists_isCBBOn p⟩⟩

/-- A length space has curvature bounded above if and only if every point has a neighbourhood that
is a space of curvature at most some `κ` for its induced length metric (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.6.5). -/
theorem curvatureBoundedAbove_iff {X : Type u} [MetricSpace X] [IsLengthSpace X] :
    CurvatureBoundedAbove X ↔ ∀ p : X, ∃ A ∈ 𝓝 p, ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ A)
      (κ : ℝ), (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧ CurvatureLE κ Y := by
  constructor
  · intro h p
    obtain ⟨κ, U, hU, hc⟩ := h.exists_isCATOn p
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_eball.mem_iff.1 hU
    obtain ⟨Y, _, e, -, he⟩ := exists_metricSpace_of_isOpen (Metric.isOpen_eball (x := p) (r := r))
      (isPathConnected_eball p hr).isConnected.isPreconnected
    exact ⟨_, Metric.eball_mem_nhds p hr, Y, _, e, κ, he,
      (curvatureLE_iff_of_isOpen Metric.isOpen_eball he).2 fun x hx =>
        ⟨_, Metric.isOpen_eball.mem_nhds hx, hc.mono hrU⟩⟩
  · refine fun h => ⟨fun p => ?_⟩
    obtain ⟨A, hA, Y, _, e, κ, he, hc⟩ := h p
    have := (exists_isCATOn_iff_of_isLocalIsometryAt (κ := κ) (isLocalIsometryAt_coe he
      (y := e.symm ⟨p, mem_of_mem_nhds hA⟩) (by simpa using hA))).1 (hc.exists_isCATOn _)
    exact ⟨κ, by simpa using this⟩

/-- A length space has curvature bounded below if and only if every point has a neighbourhood that
is a space of curvature at least some `κ` for its induced length metric (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.6.5). -/
theorem curvatureBoundedBelow_iff {X : Type u} [MetricSpace X] [IsLengthSpace X] :
    CurvatureBoundedBelow X ↔ ∀ p : X, ∃ A ∈ 𝓝 p, ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ A)
      (κ : ℝ), (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧ CurvatureGE κ Y := by
  constructor
  · intro h p
    obtain ⟨κ, U, hU, hc⟩ := h.exists_isCBBOn p
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_eball.mem_iff.1 hU
    obtain ⟨Y, _, e, -, he⟩ := exists_metricSpace_of_isOpen (Metric.isOpen_eball (x := p) (r := r))
      (isPathConnected_eball p hr).isConnected.isPreconnected
    exact ⟨_, Metric.eball_mem_nhds p hr, Y, _, e, κ, he,
      (curvatureGE_iff_of_isOpen Metric.isOpen_eball he).2 fun x hx =>
        ⟨_, Metric.isOpen_eball.mem_nhds hx, hc.mono hrU⟩⟩
  · refine fun h => ⟨fun p => ?_⟩
    obtain ⟨A, hA, Y, _, e, κ, he, hc⟩ := h p
    have := (exists_isCBBOn_iff_of_isLocalIsometryAt (κ := κ) (isLocalIsometryAt_coe he
      (y := e.symm ⟨p, mem_of_mem_nhds hA⟩) (by simpa using hA))).1 (hc.exists_isCBBOn _)
    exact ⟨κ, by simpa using this⟩

end TopComb.ModelSpaces
