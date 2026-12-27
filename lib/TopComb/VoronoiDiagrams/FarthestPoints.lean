module

public import Mathlib.Analysis.Convex.Strict.Extreme
public import TopComb.Polytopes.PointedPolyhedra
public import TopComb.VoronoiDiagrams.ParaboloidLifting

/-!
# Farthest-point Voronoi diagrams

The region of a point `p i` of a finite family in the farthest-point Voronoi diagram consists of the
points `x` for which `p i` has the greatest distance from `x`. The diagram is the projection of the
polyhedron of the points on or below all hyperplanes that are tangent to the paraboloid at the
points above the sites.

## Main definitions

* `farthestRegion p i`: the region of `i`.
* `lowerPolyhedron p`: the points on or below the lifted hyperplanes of all sites.

## Main results

* `farthestFaceOrderIso`: **the nonempty proper faces of this polyhedron correspond to the faces of
  the farthest-point diagram**.
* `farthestRegion_nonempty_iff`: **the region of `p i` is nonempty if and only if `p i` is a vertex
  of the convex hull**.
* `add_smul_mem_farthestRegion`, `not_isBounded_farthestRegion`: **a nonempty region is unbounded**;
  with a point `x` it contains the ray from `x` in the direction away from `p i`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes Filter
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

/-- The region of `p i` in the farthest-point Voronoi diagram: the points `x` for which `p i` has
the greatest distance from `x`. -/
def farthestRegion {ι X : Type*} [PseudoMetricSpace X] (p : ι → X) (i : ι) : Set X :=
  {x | ∀ j, dist x (p j) ≤ dist x (p i)}

/-- For a finite nonempty family of sites the regions cover the space. -/
theorem iUnion_farthestRegion {ι X : Type*} [PseudoMetricSpace X] [Finite ι] [Nonempty ι]
    (p : ι → X) : ⋃ i, farthestRegion p i = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => dist x (p j)
  exact mem_iUnion.2 ⟨i, hi⟩

variable {ι E : Type*} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℝ E] {p : ι → E} {i : ι} {x : E}

/-- With a point `x` the region of `p i` contains the ray from `x` in the direction away from `p i`.
-/
theorem add_smul_mem_farthestRegion (hx : x ∈ farthestRegion p i) {s : ℝ} (hs : 0 ≤ s) :
    x + s • (x - p i) ∈ farthestRegion p i := by
  intro j
  have h1 : dist (x + s • (x - p i)) (p i) = (1 + s) * dist x (p i) := by
    rw [dist_eq_norm, dist_eq_norm, show x + s • (x - p i) - p i = (1 + s) • (x - p i) by module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
  have h2 : dist (x + s • (x - p i)) x = s * dist x (p i) := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]
  calc dist (x + s • (x - p i)) (p j) ≤ dist (x + s • (x - p i)) x + dist x (p j) :=
        dist_triangle _ _ _
    _ ≤ s * dist x (p i) + dist x (p i) := by
        rw [h2]
        exact add_le_add_right (hx j) _
    _ = dist (x + s • (x - p i)) (p i) := by rw [h1]; ring

/-- **The nonempty regions of the farthest-point diagram are unbounded.** -/
theorem not_isBounded_farthestRegion [Nontrivial E] (h : (farthestRegion p i).Nonempty) :
    ¬ Bornology.IsBounded (farthestRegion p i) := by
  intro hb
  obtain ⟨x, hx⟩ := h
  by_cases hxi : x = p i
  · have h1 : farthestRegion p i = univ := by
      refine eq_univ_of_forall fun y j => ?_
      have h2 := hx j
      rw [hxi, dist_self] at h2
      rw [← dist_le_zero.1 h2]
    rw [h1] at hb
    exact NormedSpace.unbounded_univ ℝ E hb
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    have h0 : 0 < ‖x - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 hxi)
    have hR0 : 0 ≤ R := (norm_nonneg x).trans (hR x hx)
    have h1 := hR _ (add_smul_mem_farthestRegion hx (s := (2 * R + 1) / ‖x - p i‖) (by positivity))
    have h2 : ‖((2 * R + 1) / ‖x - p i‖) • (x - p i)‖ = 2 * R + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
    have h3 := norm_sub_le (x + ((2 * R + 1) / ‖x - p i‖) • (x - p i)) x
    rw [add_sub_cancel_left, h2] at h3
    linarith [hR x hx]

end Normed

variable [InnerProductSpace ℝ E] {p : ι → E} {i : ι} {x : E} {C : Set E}

/-- **The vertices of the convex hull and the farthest points**: the region of `p i` in the
farthest-point diagram is nonempty if and only if `p i` is a vertex of the convex hull of the sites.
-/
theorem farthestRegion_nonempty_iff [Finite ι] :
    (farthestRegion p i).Nonempty ↔ p i ∈ (convexHull ℝ (range p)).extremePoints ℝ := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : convexHull ℝ (range p) ⊆ Metric.closedBall x (dist x (p i)) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hx j
    refine inter_extremePoints_subset_extremePoints_of_subset h1
      ⟨subset_convexHull ℝ _ (mem_range_self i), ?_⟩
    exact StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _
      (by rw [Metric.mem_sphere, dist_comm])
  · intro h
    have := Fintype.ofFinite ι
    -- a linear form with the maximum at the vertex `p i` only
    obtain ⟨u, hu⟩ : ∃ u : E, ∀ j, p j ≠ p i → 0 < ⟪u, p i - p j⟫ := by
      let W := Submodule.span ℝ (range p)
      have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range p)
      let q : ι → W := fun j => ⟨p j, Submodule.subset_span (mem_range_self j)⟩
      have h1 : W.subtype '' convexHull ℝ (range q) = convexHull ℝ (range p) := by
        rw [W.subtype.image_convexHull, ← range_comp]
        rfl
      have h2 : q i ∈ (convexHull ℝ (range q)).extremePoints ℝ := by
        refine ⟨subset_convexHull ℝ _ (mem_range_self i), fun y hy z hz hyz => ?_⟩
        refine Subtype.ext (h.2 (h1 ▸ mem_image_of_mem _ hy) (h1 ▸ mem_image_of_mem _ hz) ?_)
        obtain ⟨a, b, ha, hb, hab, h3⟩ := hyz
        exact ⟨a, b, ha, hb, hab, congrArg W.subtype h3⟩
      have h3 : TauCeti.IsConvexPolyhedron (convexHull ℝ (range q)) := by
        refine (isPolytope_iff_isConvexPolyhedron_and_isBounded.1
          ⟨(finite_range q).toFinset, by simp⟩).1
      obtain ⟨l, hl⟩ := exists_strict_max_of_isConvexPolyhedron h3 h2
      refine ⟨((InnerProductSpace.toDual ℝ W).symm l : W), fun j hj => ?_⟩
      have h4 := hl (q j) (subset_convexHull ℝ _ (mem_range_self j)) fun h4 =>
        hj (congrArg Subtype.val h4)
      have h5 : ⟪(((InnerProductSpace.toDual ℝ W).symm l : W) : E), p i - p j⟫ =
          l (q i - q j) := by
        rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := q i - q j) (y := l)]
        rfl
      rw [h5, map_sub]
      linarith
    -- far away in the opposite direction `p i` is the farthest site
    have h1 : ∀ᶠ t : ℝ in atTop, ∀ j, ‖p i - p j‖ ^ 2 ≤ 2 * t * ⟪u, p i - p j⟫ := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : p j = p i
      · simp [hj]
      · have h2 := hu j hj
        filter_upwards [eventually_ge_atTop (‖p i - p j‖ ^ 2 / (2 * ⟪u, p i - p j⟫))] with t ht
        rw [div_le_iff₀ (by positivity)] at ht
        linarith
    obtain ⟨t, ht⟩ := h1.exists
    refine ⟨p i - t • u, fun j => ?_⟩
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_eq_norm, dist_eq_norm, sub_right_comm, norm_sub_sq_real, sub_sub_cancel_left, norm_neg,
      inner_smul_right, real_inner_comm]
    linarith [ht j]

/-! ### The polyhedron below the lifted hyperplanes -/

theorem farthestRegion_eq_envelopeRegion (p : ι → E) :
    farthestRegion p = envelopeRegion fun i => -liftedForm (p i) 0 := by
  ext i x
  refine forall_congr' fun j => ?_
  change _ ↔ -liftedForm (p j) 0 x ≤ -liftedForm (p i) 0 x
  rw [neg_le_neg_iff, liftedForm_le_iff, sub_zero, sub_zero, sq_le_sq₀ dist_nonneg dist_nonneg]

/-- The points of `E × ℝ` that lie on or below the lifted hyperplanes of all sites, with the weights
`0`. -/
def lowerPolyhedron (p : ι → E) : Set (E × ℝ) :=
  {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨ IsBelow z (liftedHyperplane (p i) 0)}

/-- The reflection `(x, t) ↦ (x, -t)` of `E × ℝ`. -/
def verticalReflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E × ℝ →ᵃ[ℝ] E × ℝ :=
  ((LinearMap.id : E →ₗ[ℝ] E).prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap

theorem verticalReflection_apply (z : E × ℝ) : verticalReflection E z = (z.1, -z.2) := rfl

theorem verticalReflection_verticalReflection (z : E × ℝ) :
    verticalReflection E (verticalReflection E z) = z := by
  simp [verticalReflection_apply]

theorem verticalReflection_injective : Function.Injective (verticalReflection E) :=
  Function.LeftInverse.injective verticalReflection_verticalReflection

theorem image_verticalReflection_image (S : Set (E × ℝ)) :
    verticalReflection E '' (verticalReflection E '' S) = S := by
  rw [image_image]
  simp [verticalReflection_verticalReflection]

theorem image_fst_verticalReflection (S : Set (E × ℝ)) :
    Prod.fst '' (verticalReflection E '' S) = Prod.fst '' S := by
  rw [image_image]
  rfl

theorem lowerPolyhedron_eq (p : ι → E) :
    lowerPolyhedron p = verticalReflection E '' envelopeEpigraph fun i => -liftedForm (p i) 0 := by
  ext z
  constructor
  · intro hz
    refine ⟨verticalReflection E z, fun i => ?_, verticalReflection_verticalReflection z⟩
    change -liftedForm (p i) 0 z.1 ≤ -z.2
    rw [neg_le_neg_iff, le_iff_eq_or_lt]
    simpa only [mem_liftedHyperplane, isBelow_liftedHyperplane] using hz i
  · rintro ⟨y, hy, rfl⟩ i
    rw [mem_liftedHyperplane, isBelow_liftedHyperplane, ← le_iff_eq_or_lt, verticalReflection_apply]
    have h : -liftedForm (p i) 0 y.1 ≤ y.2 := hy i
    change -y.2 ≤ liftedForm (p i) 0 y.1
    linarith

theorem isFace_verticalReflection_iff [FiniteDimensional ℝ E] (Q F : Set (E × ℝ)) :
    IsFace (verticalReflection E '' Q) F ∧ F.Nonempty ∧ F ≠ verticalReflection E '' Q ↔
      IsFace Q (verticalReflection E '' F) ∧ (verticalReflection E '' F).Nonempty ∧
        verticalReflection E '' F ≠ Q := by
  have h1 : verticalReflection E '' F = Q ↔ F = verticalReflection E '' Q := by
    constructor
    · rintro rfl
      exact (image_verticalReflection_image F).symm
    · rintro rfl
      exact image_verticalReflection_image Q
  have h2 : IsFace (verticalReflection E '' Q) F ↔ IsFace Q (verticalReflection E '' F) := by
    constructor
    · intro h
      have h3 : verticalReflection E '' F ⊆ Q :=
        (image_mono h.subset).trans (image_verticalReflection_image Q).subset
      rwa [← isFace_image_iff_of_injOn (f := verticalReflection E)
        verticalReflection_injective.injOn h3,
        image_verticalReflection_image]
    · intro h
      rwa [← isFace_image_iff_of_injOn (f := verticalReflection E)
        verticalReflection_injective.injOn h.subset,
        image_verticalReflection_image] at h
  rw [Ne, Ne, h1, h2, image_nonempty]

theorem isConvexPolyhedron_lowerPolyhedron [Finite ι] (p : ι → E) :
    TauCeti.IsConvexPolyhedron (lowerPolyhedron p) := by
  have h : lowerPolyhedron p = {z | ∀ i, ((ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap -
      (liftedForm (p i) 0).comp (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap) z ≤ 0} := by
    ext z
    refine forall_congr' fun i => ?_
    rw [mem_liftedHyperplane, isBelow_liftedHyperplane, ← le_iff_eq_or_lt]
    exact sub_nonpos.symm
  rw [h]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The vertical reflection as an isomorphism of the posets of the nonempty proper faces. -/
def verticalReflectionFaces [FiniteDimensional ℝ E] {P Q : Set (E × ℝ)}
    (h : P = verticalReflection E '' Q) :
    {F : Set (E × ℝ) // IsFace P F ∧ F.Nonempty ∧ F ≠ P} ≃o
      {F : Set (E × ℝ) // IsFace Q F ∧ F.Nonempty ∧ F ≠ Q} where
  toFun F := ⟨verticalReflection E '' F.1, (isFace_verticalReflection_iff Q F.1).1 (h ▸ F.2)⟩
  invFun F := ⟨verticalReflection E '' F.1, by
    rw [h, isFace_verticalReflection_iff, image_verticalReflection_image]
    exact F.2⟩
  left_inv F := Subtype.ext (image_verticalReflection_image F.1)
  right_inv F := Subtype.ext (image_verticalReflection_image F.1)
  map_rel_iff' {F G} := image_subset_image_iff verticalReflection_injective

/-- **The farthest-point diagram is the projection of a polyhedron** (J. Matoušek, *Lectures on
Discrete Geometry*, p. 120): the nonempty proper faces of the polyhedron of the points on or below
the lifted hyperplanes correspond to the faces of the diagram, by the projection to `E`. -/
noncomputable def farthestFaceOrderIso [Finite ι] [FiniteDimensional ℝ E] (p : ι → E) :
    {F : Set (E × ℝ) // IsFace (lowerPolyhedron p) F ∧ F.Nonempty ∧ F ≠ lowerPolyhedron p} ≃o
      diagramFaces (farthestRegion p) :=
  ((verticalReflectionFaces (lowerPolyhedron_eq p)).trans
    (envelopeFaceOrderIso fun i => -liftedForm (p i) 0)).trans
      (orderIsoOfEq _ _ (by rw [farthestRegion_eq_envelopeRegion]))

@[simp] theorem coe_farthestFaceOrderIso [Finite ι] [FiniteDimensional ℝ E] (p : ι → E)
    (F : {F : Set (E × ℝ) //
      IsFace (lowerPolyhedron p) F ∧ F.Nonempty ∧ F ≠ lowerPolyhedron p}) :
    (farthestFaceOrderIso p F : Set E) = Prod.fst '' F.1 :=
  image_fst_verticalReflection F.1

/-- The regions of the farthest-point diagram are convex polyhedra. -/
theorem isConvexPolyhedron_farthestRegion [Finite ι] (i : ι) :
    TauCeti.IsConvexPolyhedron (farthestRegion p i) := by
  rw [farthestRegion_eq_envelopeRegion]
  exact isConvexPolyhedron_envelopeRegion i

/-- The nonempty faces of a region are the faces of the farthest-point diagram that belong to sets
`σ` with `i ∈ σ`. -/
theorem isFace_farthestRegion_iff [Finite ι] (hC : C.Nonempty) : IsFace (farthestRegion p i) C ↔
    ∃ σ : Set ι, i ∈ σ ∧ C = ⋂ j ∈ σ, farthestRegion p j := by
  rw [farthestRegion_eq_envelopeRegion]
  exact isFace_envelopeRegion_iff hC

/-- The number of the faces of the farthest-point diagram of `n` points in dimension `d` is at most
`2^(d+2) C(n + d + 2, ⌈d/2⌉)`. -/
theorem ncard_faces_farthestRegion_le [Finite ι] [FiniteDimensional ℝ E] (p : ι → E) :
    (diagramFaces (farthestRegion p)).ncard ≤
      2 ^ (finrank ℝ E + 2) *
        (Nat.card ι + finrank ℝ E + 2).choose ((finrank ℝ E + 1) / 2) := by
  rw [farthestRegion_eq_envelopeRegion]
  exact ncard_faces_envelopeRegion_le _

end TopComb.VoronoiDiagrams
