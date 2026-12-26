module

public import TopComb.ConeCurvature.ConeTheorem
public import TopComb.MetricGluing.IntrinsicSpace
public import TopComb.ModelSpaces.Subspaces
import TopComb.LengthSpaces.Angles

/-!
# The curvature of cones in terms of the distances of the base

In `TopComb.ConeCurvature.ConeTheorem` the conditions on the base `X` of a cone are formulated for
the distances truncated at `π`. Here they are expressed by the distances of `X` itself.

* `forall_angDist_add_le_iff`: the triangles in `X` have perimeter at most `2π` for the truncated
  distances if and only if this holds for the distances of `X`, or `X` consists of two points at
  distance more than `π`.
* `isCBBSpace_kCone_iff_finiteComponent`, `isCBBSpace_kCone_iff_metricSpace`,
  `isCATSpace_kCone_iff_metricSpace`: the theorems on cones in this form.
* `isGeodesicSpace_or_pair`: a CBB(1) space with perimeters at most `2π` is a geodesic space, or it
  consists of two points at distance `π`.
* `curvatureLE_finiteComponent_iff_of_isOpen`, `curvatureGE_finiteComponent_iff_of_isOpen`: an open
  subset of a length space with its length metric, which may have several components, has a
  curvature bound if and only if the points of the subset have neighbourhoods in the space with
  this bound.
* `curvatureLE_compl_apex_iff`, `curvatureGE_compl_apex_iff`: the cone without the apex, for `κ ≤
  0`, as a subspace of the cone; `curvatureLE_compl_apex_iff_length`,
  `curvatureGE_compl_apex_iff_length`: the same with its length metric.
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.LengthStructures TopComb.MetricGluing TopComb.ModelSpaces TopComb.MetricCoverings
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

variable {κ : ℝ}

/-! ### Perimeters -/

section Perimeters

variable {X : Type*} [EMetricSpace X]

private theorem ofReal_two_pi : ENNReal.ofReal (2 * π) = 2 * ENNReal.ofReal π := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- If the perimeters are at most `2π`, the distances are at most `π`. -/
theorem edist_le_pi_of_perimeter
    (h : ∀ x y z : X, edist x y + edist y z + edist z x ≤ ENNReal.ofReal (2 * π)) (x y : X) :
    edist x y ≤ ENNReal.ofReal π := by
  have h1 := h x y x
  rw [edist_self, add_zero, edist_comm y x, ← two_mul, ofReal_two_pi] at h1
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1

/-- **The perimeters for the truncated distances**: they are at most `2π` if and only if the
perimeters of the triangles in `X` are at most `2π` or `X` consists of two points at distance more
than `π`. -/
theorem forall_angDist_add_le_iff :
    (∀ x y z : X, angDist x y + angDist y z + angDist z x ≤ 2 * π) ↔
      (∃ x y : X, ENNReal.ofReal π < edist x y ∧ ∀ z, z = x ∨ z = y) ∨
        ∀ x y z : X, edist x y + edist y z + edist z x ≤ ENNReal.ofReal (2 * π) := by
  constructor
  · intro h
    by_cases h0 : ∀ x y : X, edist x y ≤ ENNReal.ofReal π
    · refine .inr fun x y z => ?_
      have key (a b : X) : edist a b = ENNReal.ofReal (angDist a b) := by
        rw [ofReal_angDist, min_eq_left (h0 a b)]
      rw [key, key, key, ← ENNReal.ofReal_add (angDist_nonneg _ _) (angDist_nonneg _ _),
        ← ENNReal.ofReal_add (add_nonneg (angDist_nonneg _ _) (angDist_nonneg _ _))
          (angDist_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (h x y z)
    · push Not at h0
      obtain ⟨x, y, hxy⟩ := h0
      refine .inl ⟨x, y, hxy, fun z => ?_⟩
      have h1 : angDist x y = π := angDist_of_ge hxy.le
      have h2 := h x y z
      have h3 := angDist_triangle x z y
      have h4 := angDist_comm x z
      have h5 := angDist_comm y z
      rcases (angDist_le_pi x z).lt_or_eq with h6 | h6
      · rcases (angDist_le_pi z y).lt_or_eq with h7 | h7
        · exfalso
          have h8 := edist_triangle x z y
          rw [← ofReal_angDist_of_lt h6, ← ofReal_angDist_of_lt h7,
            ← ENNReal.ofReal_add (angDist_nonneg _ _) (angDist_nonneg _ _)] at h8
          exact (hxy.trans_le h8).not_ge (ENNReal.ofReal_le_ofReal (by linarith))
        · exact .inl (edist_eq_zero.1 (angDist_eq_zero_iff.1
            (le_antisymm (by linarith) (angDist_nonneg z x))))
      · exact .inr (edist_eq_zero.1 (angDist_eq_zero_iff.1
          (le_antisymm (by linarith) (angDist_nonneg z y))))
  · rintro (⟨a, b, -, h⟩ | h) x y z
    · have key : x = y ∨ y = z ∨ z = x := by
        rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h z with rfl | rfl <;>
          simp
      have h1 := angDist_le_pi x y
      have h2 := angDist_le_pi y z
      have h3 := angDist_le_pi z x
      rcases key with rfl | rfl | rfl <;> rw [angDist_self] <;> linarith
    · refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
      rw [ENNReal.ofReal_add (add_nonneg (angDist_nonneg _ _) (angDist_nonneg _ _))
        (angDist_nonneg _ _), ENNReal.ofReal_add (angDist_nonneg _ _) (angDist_nonneg _ _)]
      exact (add_le_add (add_le_add (ofReal_angDist_le _ _) (ofReal_angDist_le _ _))
        (ofReal_angDist_le _ _)).trans (h x y z)

/-- Two points at distance at least `π` form a CBB(1) space for the truncated distances: there are
no triangles of perimeter less than `2π`. -/
private theorem isCBBSpace_of_pair {x y : X} (hxy : ENNReal.ofReal π < edist x y)
    (h : ∀ z, z = x ∨ z = y) : IsCBBSpace 1 (AngleSpace X) := by
  have h0 {a b : AngleSpace X} (hd : √1 * dist a b < π) : a = b := by
    rw [sqrt_one, one_mul] at hd
    obtain ⟨a, rfl⟩ := toAngleSpace.surjective a
    obtain ⟨b, rfl⟩ := toAngleSpace.surjective b
    have h1 : angDist x y = π := angDist_of_ge hxy.le
    rw [dist_toAngleSpace] at hd
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
    · rfl
    · exact (hd.ne h1).elim
    · exact (hd.ne (by rwa [angDist_comm])).elim
    · rfl
  refine ⟨⟨fun {a b} _ _ hd => ?_, fun {a b c m} _ _ _ hm hp => ?_⟩⟩
  · obtain rfl := h0 hd
    exact ⟨fun _ => a, rfl, rfl, by simp⟩
  · refine (dist_eq_cevianDist_of_left hm hp ?_).ge
    obtain rfl := h0 (isModelTriangle_dist hp).lt₂
    rw [dist_self, dist_comm m] at hm
    linarith [dist_nonneg (x := a) (y := m)]

/-- **The theorem on cones for lower curvature bounds, for the distances of the base** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.7.1 (3) for `κ = 0`): the cone
over `X` has curvature at least `κ` if and only if `X` consists of two points at distance more than
`π`, or `X` has curvature at least `1` in the large and all triangles have perimeter at most
`2π`. -/
theorem isCBBSpace_kCone_iff_finiteComponent :
    IsCBBSpace κ (KCone κ X) ↔
      (∃ x y : X, ENNReal.ofReal π < edist x y ∧ ∀ z, z = x ∨ z = y) ∨
        ((∀ x : X, IsCBBSpace 1 (finiteComponent x)) ∧
          ∀ x y z : X, edist x y + edist y z + edist z x ≤ ENNReal.ofReal (2 * π)) := by
  rw [isCBBSpace_kCone_iff, forall_angDist_add_le_iff, ← isCBBSpace_angleSpace_iff_finiteComponent]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact .inl h2
    · exact .inr ⟨h1, h2⟩
  · rintro (⟨x, y, h1, h2⟩ | h)
    · exact ⟨isCBBSpace_of_pair h1 h2, .inl ⟨x, y, h1, h2⟩⟩
    · exact ⟨h.1, .inr h.2⟩

end Perimeters

/-! ### Metric spaces as base -/

section Metric

variable {X : Type*} [MetricSpace X]

/-- **The cone over a metric space `X` has curvature at most `κ` if and only if `X` has curvature at
most `1` in the large.** -/
theorem isCATSpace_kCone_iff_metricSpace : IsCATSpace κ (KCone κ X) ↔ IsCATSpace 1 X :=
  isCATSpace_kCone_iff.trans isCATSpace_angleSpace_iff

/-- **The cone over a metric space `X` has curvature at least `κ` if and only if** `X` consists of
two points at distance more than `π`, or `X` has curvature at least `1` in the large and all
triangles have perimeter at most `2π`. -/
theorem isCBBSpace_kCone_iff_metricSpace :
    IsCBBSpace κ (KCone κ X) ↔ (∃ x y : X, π < dist x y ∧ ∀ z, z = x ∨ z = y) ∨
      (IsCBBSpace 1 X ∧ ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π) := by
  have h1 (x y : X) : ENNReal.ofReal π < edist x y ↔ π < dist x y := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg pi_pos.le]
  have h2 (x y z : X) : edist x y + edist y z + edist z x ≤ ENNReal.ofReal (2 * π) ↔
      dist x y + dist y z + dist z x ≤ 2 * π := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) dist_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [isCBBSpace_kCone_iff_finiteComponent, ← isCBBSpace_angleSpace_iff_finiteComponent,
    isCBBSpace_angleSpace_iff]
  simp only [h1, h2]

/-- **Shortest paths in a CBB(1) space with perimeters at most `2π`**: any two points are joined by
a shortest path, except if the space consists of two points at distance `π`. The definition of
CBB(1) spaces contains shortest paths only for distances less than `π`. -/
theorem isGeodesicSpace_or_pair [IsCBBSpace 1 X]
    (h : ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π) :
    IsGeodesicSpace X ∨ ∃ x y : X, dist x y = π ∧ ∀ z, z = x ∨ z = y := by
  have hseg {x y : X} (hd : dist x y < π) : ∃ γ : ℝ → X, IsGeodesicSegment γ x y :=
    (IsCBBSpace.isCBBOn (κ := 1) univ).exists_isGeodesicSegment (mem_univ x) (mem_univ y)
      (by rwa [sqrt_one, one_mul])
  by_cases h0 : ∃ x y : X, dist x y = π ∧ ∀ z, z = x ∨ z = y
  · exact .inr h0
  refine .inl ⟨fun x y => ?_⟩
  have hle (a b : X) : dist a b ≤ π := by
    have := h a b a
    rw [dist_self, dist_comm b a] at this
    linarith
  rcases (hle x y).lt_or_eq with h1 | h1
  · exact hseg h1
  push Not at h0
  obtain ⟨z, hzx, hzy⟩ := h0 x y h1
  have h2 := h x y z
  have h3 := dist_triangle x z y
  have h4 := dist_pos.2 hzx
  have h5 := dist_pos.2 hzy
  rw [dist_comm y z] at h2
  rw [dist_comm x z] at h3
  obtain ⟨γ₁, hγ₁⟩ := hseg (x := x) (y := z) (by rw [dist_comm]; linarith)
  obtain ⟨γ₂, hγ₂⟩ := hseg (x := z) (y := y) (by linarith)
  obtain ⟨γ, hγ, -⟩ := exists_isGeodesicSegment_through hγ₁ hγ₂ (by rw [dist_comm x z]; linarith)
  exact ⟨γ, hγ⟩

end Metric

/-! ### Open subsets with their length metric -/

section OpenSubset

variable {K : Type*} [MetricSpace K] [IsLengthSpace K] {A : Set K}

/-- The components of an open subset with its length metric are locally isometric to the space. -/
theorem isLocalIsometryAt_finiteComponent (hA : IsOpen A) {p : IntrinsicSpace A}
    (y : finiteComponent p) :
    IsLocalIsometryAt (fun q : finiteComponent p => ((toIntrinsicSpace.symm (q : IntrinsicSpace A) :
      A) : K)) y := by
  let e (q : finiteComponent p) : A := toIntrinsicSpace.symm (q : IntrinsicSpace A)
  have he (a b : finiteComponent p) : edist a b = intrinsicEDist (e a) (e b) :=
    edist_toIntrinsicSpace (e a) (e b)
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_eball.mem_iff.1 (hA.mem_nhds (e y).2)
  have hr' : 0 < r / 2 := ENNReal.half_pos hr.ne'
  have hd {a b : A} (ha : edist (e y : K) a < r / 2) (hb : edist (e y : K) b < r / 2) :
      intrinsicEDist a b = edist (a : K) b :=
    intrinsicEDist_eq_edist_of_eball_subset (p := (e y : K))
      (by rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]) ha hb
  have hle (a b : finiteComponent p) : edist (e a : K) (e b) ≤ edist a b := by
    rw [he]; exact edist_le_intrinsicEDist (e a) (e b)
  refine ⟨{a | edist (e y : K) (e a) < r / 2}, ?_, ?_, fun a ha b hb => ?_⟩
  · filter_upwards [Metric.eball_mem_nhds y hr'] with a ha
    rw [Metric.mem_eball, edist_comm] at ha
    exact (hle y a).trans_lt ha
  · convert Metric.isOpen_eball (x := (e y : K)) (r := r / 2)
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Metric.mem_eball, edist_comm]; exact ha
    · intro hx
      rw [Metric.mem_eball, edist_comm] at hx
      have hxA : x ∈ A := h (by
        rw [Metric.mem_eball, edist_comm]; exact hx.trans_le ENNReal.half_le_self)
      have h1 : toIntrinsicSpace (⟨x, hxA⟩ : A) ∈ finiteComponent p := by
        rw [finiteComponent_eq (mem_finiteComponent.1 y.2), mem_finiteComponent]
        have h2 := hd (a := e y) (b := ⟨x, hxA⟩) (by rwa [edist_self]) hx
        have h3 : edist (y : IntrinsicSpace A) (toIntrinsicSpace (⟨x, hxA⟩ : A)) =
          intrinsicEDist (e y) ⟨x, hxA⟩ := edist_toIntrinsicSpace (e y) ⟨x, hxA⟩
        rw [h3, h2]
        exact edist_ne_top _ _
      exact ⟨⟨_, h1⟩, hx, rfl⟩
  · exact ((he a b).trans (hd ha hb)).symm

/-- **An open subset of a length space with its length metric has curvature at most `κ`**, that is,
its components have, if and only if its points have neighbourhoods in the space with this bound. -/
theorem curvatureLE_finiteComponent_iff_of_isOpen (hA : IsOpen A) :
    (∀ p : IntrinsicSpace A, CurvatureLE κ (finiteComponent p)) ↔
      ∀ x ∈ A, ∃ U ∈ 𝓝 x, IsCATOn κ U := by
  constructor
  · intro h x hx
    exact (exists_isCATOn_iff_of_isLocalIsometryAt (isLocalIsometryAt_finiteComponent hA
      ⟨toIntrinsicSpace ⟨x, hx⟩, self_mem_finiteComponent _⟩)).1 ((h _).exists_isCATOn _)
  · exact fun h p => ⟨fun y => (exists_isCATOn_iff_of_isLocalIsometryAt
      (isLocalIsometryAt_finiteComponent hA y)).2 (h _ (toIntrinsicSpace.symm y.1).2)⟩

/-- **An open subset of a length space with its length metric has curvature at least `κ`**, that is,
its components have, if and only if its points have neighbourhoods in the space with this bound. -/
theorem curvatureGE_finiteComponent_iff_of_isOpen (hA : IsOpen A) :
    (∀ p : IntrinsicSpace A, CurvatureGE κ (finiteComponent p)) ↔
      ∀ x ∈ A, ∃ U ∈ 𝓝 x, IsCBBOn κ U := by
  constructor
  · intro h x hx
    exact (exists_isCBBOn_iff_of_isLocalIsometryAt (isLocalIsometryAt_finiteComponent hA
      ⟨toIntrinsicSpace ⟨x, hx⟩, self_mem_finiteComponent _⟩)).1 ((h _).exists_isCBBOn _)
  · exact fun h p => ⟨fun y => (exists_isCBBOn_iff_of_isLocalIsometryAt
      (isLocalIsometryAt_finiteComponent hA y)).2 (h _ (toIntrinsicSpace.symm y.1).2)⟩

end OpenSubset

/-! ### The cone without the apex -/

section ComplApex

variable {X : Type*} [EMetricSpace X]

private theorem coapex_eq_apex (hκ : κ ≤ 0) : (coapex : KCone κ X) = apex := by
  rw [← radius_eq_zero_iff, radius_coapex, sqrt_eq_zero_of_nonpos hκ, div_zero]

/-- For `κ ≤ 0` the cone without the apex, a subspace of the cone, has curvature at most `κ` if and
only if the base has curvature at most `1`. -/
theorem curvatureLE_compl_apex_iff (hκ : κ ≤ 0) :
    CurvatureLE κ ({apex}ᶜ : Set (KCone κ X)) ↔ ∀ x : X, CurvatureLE 1 (finiteComponent x) := by
  rw [curvatureLE_subtype_iff isOpen_compl_singleton, ← curvatureLE_angleSpace_iff_finiteComponent,
    ← forall_isCATOn_iff_curvatureLE (κ := κ), coapex_eq_apex hκ]
  exact ⟨fun h p hp _ => h p hp, fun h p hp => h p hp hp⟩

/-- For `κ ≤ 0` the cone without the apex, a subspace of the cone, has curvature at least `κ` if and
only if the base has curvature at least `1`. -/
theorem curvatureGE_compl_apex_iff (hκ : κ ≤ 0) :
    CurvatureGE κ ({apex}ᶜ : Set (KCone κ X)) ↔ ∀ x : X, CurvatureGE 1 (finiteComponent x) := by
  rw [curvatureGE_subtype_iff isOpen_compl_singleton, ← curvatureGE_angleSpace_iff_finiteComponent,
    ← forall_isCBBOn_iff_curvatureGE (κ := κ), coapex_eq_apex hκ]
  exact ⟨fun h p hp _ => h p hp, fun h p hp => h p hp hp⟩

variable [Nonempty X] [IsLengthSpace X]

/-- **The cone without the apex, with its length metric, has curvature at most `κ` if and only if
the base has curvature at most `1`**, for `κ ≤ 0` and a base that is a length space (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.7.1 (1) for `κ = 0`). Both spaces
may have several components. -/
theorem curvatureLE_compl_apex_iff_length (hκ : κ ≤ 0) :
    (∀ p : IntrinsicSpace ({apex}ᶜ : Set (KCone κ X)), CurvatureLE κ (finiteComponent p)) ↔
      ∀ x : X, CurvatureLE 1 (finiteComponent x) := by
  rw [curvatureLE_finiteComponent_iff_of_isOpen isOpen_compl_singleton,
    ← curvatureLE_compl_apex_iff hκ, curvatureLE_subtype_iff isOpen_compl_singleton]

/-- **The cone without the apex, with its length metric, has curvature at least `κ` if and only if
the base has curvature at least `1`**, for `κ ≤ 0` and a base that is a length space (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.7.1 (1) for `κ = 0`). Both spaces
may have several components. -/
theorem curvatureGE_compl_apex_iff_length (hκ : κ ≤ 0) :
    (∀ p : IntrinsicSpace ({apex}ᶜ : Set (KCone κ X)), CurvatureGE κ (finiteComponent p)) ↔
      ∀ x : X, CurvatureGE 1 (finiteComponent x) := by
  rw [curvatureGE_finiteComponent_iff_of_isOpen isOpen_compl_singleton,
    ← curvatureGE_compl_apex_iff hκ, curvatureGE_subtype_iff isOpen_compl_singleton]

end ComplApex

end TopComb.ConeCurvature
