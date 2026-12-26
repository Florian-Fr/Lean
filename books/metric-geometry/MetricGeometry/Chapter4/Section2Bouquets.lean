module

public import MetricGeometry.Chapter2.Section2Cobwebs
public import TopComb.CurvatureOfGluings.TreesAndGraphs
public import TopComb.CurvatureOfGluings.BranchedExamples
import TopComb.AlexandrovLimits.Collapse

/-!
# Chapter 4, Section 2: fans, bouquets and notebooks

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 109–111: 4.2.4–4.2.12.

The **metric bouquet** of spaces `X i` with marked points `a i` is
`TopComb.CurvatureOfGluings.MetricBouquet a`. A space with an induced length metric is given by a
metric space `Y` and a bijection `e` from `Y` to the set with `edist y y' = intrinsicEDist (e y)
(e y')`. Most of the statements hold in the large (`IsCATSpace`).
-/

@[expose] public section

open Real Set TauCeti TopComb TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricGluing
  TopComb.MetricGraphs TopComb.MetricCones TopComb.CurvatureOfGluings
open scoped Topology NNReal ENNReal

namespace MetricGeometry

/-! ### Fans and graphs -/

/-- **Example 4.2.4** (p. 109): a fan, that is, several segments glued together at one end, is
nonpositively curved. The number of segments is arbitrary, and the fan is a CAT(κ) space for every
real number `κ`. -/
theorem example_4_2_4 {ι : Type*} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (κ : ℝ) :
    IsCATSpace κ (MetricBouquet fun i => (⟨0, le_rfl, hℓ i⟩ : Icc 0 (ℓ i))) := by
  have (i : ι) : IsCATSpace κ (Icc 0 (ℓ i)) := isCATSpace_Icc κ 0 (ℓ i)
  infer_instance

/-- **Example 4.2.4** (p. 110): a locally finite connected graph with edges of positive length is
nonpositively curved. It has curvature at most `κ` for every real number `κ`. -/
theorem example_4_2_4_graph {V E : Type*} {Γ : Multigraph V E} {ℓ : E → ℝ≥0}
    (h : TopComb.MetricGraphs.IsConnected Γ) (hfin : IsLocallyFinite Γ) (hℓ : ∀ e, 0 < ℓ e)
    (κ : ℝ) :
    letI := MetricGraph.metricSpace Γ ℓ h
    CurvatureLE κ (MetricGraph Γ ℓ) :=
  curvatureLE_metricGraph h (hfin.hasLengthsBoundedBelow hℓ) κ

/-! ### A plane and a line -/

/-- The `xy`-plane in `ℝ³`. -/
def xyPlane : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 = 0}

/-- The `z`-axis in `ℝ³`. -/
def zAxis : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 = 0 ∧ p 1 = 0}

/-- The `xy`-plane for `true`, and the `z`-axis for `false`. -/
def planeOrAxis (b : Bool) : Set (EuclideanSpace ℝ (Fin 3)) := if b then xyPlane else zAxis

theorem zero_mem_planeOrAxis (b : Bool) : 0 ∈ planeOrAxis b := by
  cases b <;> simp [planeOrAxis, xyPlane, zAxis]

theorem isClosed_planeOrAxis (b : Bool) : IsClosed (planeOrAxis b) := by
  have h (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  cases b
  · exact (isClosed_eq (h 0) continuous_const).inter (isClosed_eq (h 1) continuous_const)
  · exact isClosed_eq (h 2) continuous_const

theorem convex_planeOrAxis (b : Bool) : Convex ℝ (planeOrAxis b) := by
  cases b
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ s t - - -
    exact ⟨by simp [hp, hq], by simp [hp', hq']⟩
  · intro p hp q hq s t _ _ _
    have hp : p 2 = 0 := hp
    have hq : q 2 = 0 := hq
    change (s • p + t • q) 2 = 0
    simp [hp, hq]

theorem planeOrAxis_inter (b b' : Bool) (h : b ≠ b') : planeOrAxis b ∩ planeOrAxis b' ⊆ {0} := by
  have key : xyPlane ∩ zAxis ⊆ {0} := by
    rintro p ⟨h2, h0, h1⟩
    refine mem_singleton_iff.2 ?_
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  cases b <;> cases b'
  · exact absurd rfl h
  · exact fun p hp => key hp.symm
  · exact key
  · exact absurd rfl h

theorem iUnion_planeOrAxis : ⋃ b, planeOrAxis b = xyPlane ∪ zAxis := by
  ext p
  rw [mem_iUnion, Bool.exists_bool, or_comm]
  rfl

/-- **Example 4.2.5** (p. 110): the union of the `xy`-plane and the `z`-axis in `ℝ³` with its
induced length metric is nonpositively curved, and it is isometric to the metric bouquet of the
plane and the line. -/
theorem example_4_2_5 {Y : Type*} [MetricSpace Y] (e : Y ≃ (xyPlane ∪ zAxis : Set _))
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) :
    (CurvatureLE 0 Y ∧ IsCATSpace 0 Y) ∧
      Nonempty (Y ≃ᵢ MetricBouquet fun b => (⟨0, zero_mem_planeOrAxis b⟩ : planeOrAxis b)) := by
  have h : IsCATSpace 0 Y := isCATSpace_of_iUnion_convex isClosed_planeOrAxis convex_planeOrAxis
    zero_mem_planeOrAxis planeOrAxis_inter iUnion_planeOrAxis e he
  obtain ⟨g⟩ := nonempty_isometryEquiv_of_iUnion_convex isClosed_planeOrAxis convex_planeOrAxis
    zero_mem_planeOrAxis planeOrAxis_inter iUnion_planeOrAxis e he
  exact ⟨⟨inferInstance, h⟩, ⟨g.symm⟩⟩

/-- **Example 4.2.5** (p. 110), the metric: the length metric induced on the union of the `xy`-plane
and the `z`-axis is finite. -/
theorem example_4_2_5_metric :
    ∃ (Y : Type) (_ : MetricSpace Y) (e : Y ≃ (xyPlane ∪ zAxis : Set _)),
      ∀ y y', edist y y' = intrinsicEDist (e y) (e y') := by
  obtain ⟨f, -, hf⟩ := exists_equiv_iUnion_of_convex isClosed_planeOrAxis convex_planeOrAxis
    zero_mem_planeOrAxis planeOrAxis_inter
  rw [← iUnion_planeOrAxis]
  exact ⟨_, inferInstance, f, hf⟩

/-! ### Planes with one common point -/

/-- **Example 4.2.6** (p. 110): copies of the plane `ℝ²` with their origins identified form a
nonpositively curved space. The number of copies is arbitrary. -/
theorem example_4_2_6 (ι : Type*) :
    CurvatureLE 0 (MetricBouquet fun _ : ι => (0 : EuclideanSpace ℝ (Fin 2))) ∧
      IsCATSpace 0 (MetricBouquet fun _ : ι => (0 : EuclideanSpace ℝ (Fin 2))) :=
  ⟨inferInstance, inferInstance⟩

/-- **Example 4.2.6** (p. 110): two planes with their origins identified are homeomorphic to the
cone `x² + y² = z²` in `ℝ³`. The planes are copies of `ℂ`. -/
theorem example_4_2_6_homeomorph :
    Nonempty (MetricBouquet (fun _ : Bool => (0 : ℂ)) ≃ₜ doubleCone) :=
  nonempty_homeomorph_doubleCone

/-- **Example 4.2.6** (p. 110), the warning: the cone `x² + y² = z²` in `ℝ³` with its induced length
metric is neither nonpositively nor nonnegatively curved. -/
theorem example_4_2_6_warning {Y : Type*} [MetricSpace Y] (e : Y ≃ doubleCone)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) :
    ¬ CurvatureLE 0 Y ∧ ¬ CurvatureGE 0 Y :=
  ⟨not_curvatureLE_doubleCone e he, not_curvatureGE_doubleCone e he 0⟩

/-! ### Metric bouquets -/

section Bouquets

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

/-- **Definition 4.2.7** (p. 110): the metric bouquet of length spaces `X i` with marked points
`a i` is the metric quotient of their disjoint union by the identification of all marked points. It
is a length space. -/
theorem definition_4_2_7 [∀ i, IsLengthSpace (X i)] (a : ∀ i, X i) :
    MetricBouquet a = MetricQuotient (wedgeRel a) ∧ IsLengthSpace (MetricBouquet a) :=
  ⟨rfl, inferInstance⟩

/-- **Exercise 4.2.8** (p. 110): the spaces `X i` are mapped isometrically onto their images in the
bouquet. The distance of points of different spaces is the sum of the distances from the marked
points. -/
theorem exercise_4_2_8 (a : ∀ i, X i) :
    (∀ i, Isometry (MetricBouquet.mk a i)) ∧ ∀ i j, i ≠ j → ∀ x y,
      dist (MetricBouquet.mk a i x) (MetricBouquet.mk a j y) = dist x (a i) + dist (a j) y :=
  ⟨MetricBouquet.isometry_mk a, fun _ _ h => MetricBouquet.dist_mk_of_ne h⟩

/-- **Proposition 4.2.9** and **Exercise 4.2.10** (p. 111): the metric bouquet of finitely many
nonpositively curved spaces is nonpositively curved. The bound is an arbitrary real number `κ`. -/
theorem proposition_4_2_9 [Finite ι] {κ : ℝ} (h : ∀ i, CurvatureLE κ (X i)) (a : ∀ i, X i) :
    CurvatureLE κ (MetricBouquet a) :=
  curvatureLE_metricBouquet_of_finite a

/-- **Proposition 4.2.9** (p. 111) for arbitrary families: the bouquet has curvature at most `κ` if
the comparison of triangles holds in balls of the same radius about all marked points. -/
theorem proposition_4_2_9_family {κ : ℝ} (h : ∀ i, CurvatureLE κ (X i)) (a : ∀ i, X i)
    (hr : ∃ r > 0, ∀ i, IsCATOn κ (Metric.ball (a i) r)) : CurvatureLE κ (MetricBouquet a) :=
  curvatureLE_metricBouquet hr

/-- **Proposition 4.2.9** (p. 111) in the large: the metric bouquet of CAT(κ) spaces is a CAT(κ)
space. -/
theorem proposition_4_2_9_global {κ : ℝ} (h : ∀ i, IsCATSpace κ (X i)) (a : ∀ i, X i) :
    IsCATSpace κ (MetricBouquet a) :=
  inferInstance

/-- **Proposition 4.2.9** (p. 111): for infinite families the common radius cannot be omitted. The
bouquet of the circles of length `1 / (n + 1)`, `n ≥ 0`, is not nonpositively curved, although each
circle is. -/
theorem proposition_4_2_9_counterexample :
    (∀ n : ℕ, CurvatureLE 0 (AddCircle (1 / (n + 1) : ℝ))) ∧
      ¬ CurvatureLE 0 (MetricBouquet fun n : ℕ => (0 : AddCircle (1 / (n + 1) : ℝ))) :=
  ⟨fun n => have : Fact ((0 : ℝ) < 1 / (n + 1)) := ⟨by positivity⟩
    TopComb.AlexandrovLimits.curvatureLE_zero_addCircle _,
    not_curvatureLE_metricBouquet_addCircle (fun n => by positivity)
      (fun _ hε => exists_nat_one_div_lt hε) 0 _⟩

end Bouquets

/-! ### Notebooks -/

section Notebooks

theorem HalfPlane.isometry_boundary : Isometry HalfPlane.boundary :=
  Isometry.of_dist_eq fun x y => by
    rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
    simp [HalfPlane.boundary, Real.sqrt_sq_eq_abs, Real.dist_eq]

theorem HalfPlane.isConvexBelow_boundary : IsConvexBelow 0 (range HalfPlane.boundary) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ - m hm
  have h : Wbtw ℝ (HalfPlane.boundary x : EuclideanSpace ℝ (Fin 2)) m (HalfPlane.boundary y) :=
    dist_add_dist_eq_iff.1 hm
  obtain ⟨t, -, ht⟩ := h
  refine ⟨(m : EuclideanSpace ℝ (Fin 2)) 0, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · rfl
  · rw [← ht]
    simp [HalfPlane.boundary, AffineMap.lineMap_apply]

theorem HalfPlane.isCATSpace : IsCATSpace 0 HalfPlane := by
  refine isCATSpace_zero_of_convex (A := {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1}) ?_
  intro p hp q hq s t hs ht _
  have hp : 0 ≤ p 1 := hp
  have hq : 0 ≤ q 1 := hq
  change 0 ≤ (s • p + t • q) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

/-- The distance of the pages of a notebook. -/
noncomputable instance (ι : Type*) : MetricSpace (Notebook ι) :=
  commonMetricSpace (X := fun _ : ι => HalfPlane) fun _ => HalfPlane.boundary

/-- **Example 4.2.11** (p. 111): the notebook, that is, several half-planes glued together along
their edges, is nonpositively curved. The number of half-planes is arbitrary. -/
theorem example_4_2_11 (ι : Type*) : CurvatureLE 0 (Notebook ι) ∧ IsCATSpace 0 (Notebook ι) := by
  have := HalfPlane.isCATSpace
  have h : IsCATSpace 0 (Notebook ι) := isCATSpace_metricQuotient_commonRel
    (ι := ι) (X := fun _ => HalfPlane) (fun _ => HalfPlane.isometry_boundary)
      fun _ => HalfPlane.isConvexBelow_boundary
  exact ⟨inferInstance, h⟩

/-- **Example 4.2.11** and the proof of Theorem 4.2.14 (pp. 111, 112): a notebook with at least
three pages is not nonnegatively curved. Its curvature is not bounded below by any real number. -/
theorem example_4_2_11_three_pages {ι : Type*} {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (κ : ℝ) : ¬ CurvatureGE κ (Notebook ι) := by
  intro h
  have hgeo : IsGeodesicSpace (Notebook ι) :=
    have := (example_4_2_11 ι).2
    IsCATSpace.isGeodesicSpace (κ := 0) le_rfl
  let p : HalfPlane := ⟨!₂[0, 1], zero_le_one⟩
  let o : Notebook ι := Notebook.mk i (HalfPlane.boundary 0)
  have ho (a : ι) : dist (Notebook.mk a p) o = 1 := by
    rw [show o = Notebook.mk a (HalfPlane.boundary 0) from Notebook.mk_boundary_eq _ _ _,
      dist_edist, Notebook.edist_mk_same, ← dist_edist, Subtype.dist_eq, EuclideanSpace.dist_eq]
    simp [p, HalfPlane.boundary]
  -- points of different pages
  have hd {a b : ι} (hab : a ≠ b) : dist (Notebook.mk a p) (Notebook.mk b p) = 2 := by
    refine le_antisymm ?_ ?_
    · refine (dist_triangle_right _ _ o).trans (le_of_eq ?_)
      rw [ho, ho]
      norm_num
    · rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist, Notebook.edist_mk_of_ne hab]
      refine le_iInf fun z => ?_
      have h1 := Notebook.ofReal_sub_le_edist p (HalfPlane.boundary z)
      have h2 : ((p : EuclideanSpace ℝ (Fin 2)) 1 -
          (HalfPlane.boundary z : EuclideanSpace ℝ (Fin 2)) 1) = 1 := by
        simp [p, HalfPlane.boundary]
      rw [h2] at h1
      rw [← one_add_one_eq_two, ENNReal.ofReal_add zero_le_one zero_le_one]
      exact add_le_add h1 (by rwa [edist_comm])
  have h1 := TopComb.Globalization.dist_eq_sub_of_common_start κ (c := Notebook.mk i p) (e := o)
    (x := Notebook.mk j p) (y := Notebook.mk k p) (by rw [ho]; exact one_pos)
    (by rw [ho, dist_comm, ho, hd hij]; norm_num) (by rw [ho, dist_comm, ho, hd hik]; norm_num)
    (by rw [hd hij, hd hik])
  rw [hd hij, hd hik, hd hjk] at h1
  norm_num at h1

end Notebooks

/-- **Remark 4.2.12** (p. 111): the gluing theorem of Reshetnyak covers these examples. Here is the
form for families: let the spaces `X i` be CAT(κ) spaces that contain isometric copies of the same
complete space `Z`, convex below `π / √κ`. The space obtained by gluing all `X i` along `Z` is a
CAT(κ) space. -/
theorem remark_4_2_12 {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {Z : Type*}
    [MetricSpace Z] [CompleteSpace Z] [Nonempty Z] {κ : ℝ} {Φ : ∀ i, Z → X i}
    (h : ∀ i, IsCATSpace κ (X i)) (hΦ : ∀ i, Isometry (Φ i))
    (hC : ∀ i, IsConvexBelow κ (range (Φ i))) :
    letI := commonMetricSpace Φ
    IsCATSpace κ (MetricQuotient (commonRel Φ)) :=
  isCATSpace_metricQuotient_commonRel hΦ hC

end MetricGeometry
