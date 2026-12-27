module

public import TopComb.Convex.VerticalDuality
public import TopComb.PowerDiagrams.Cells
public import TopComb.VoronoiDiagrams.UpperEnvelopes

/-!
# Voronoi diagrams and the paraboloid

Let `E` be a Euclidean space, and let `U = {(x, ‖x‖ ^ 2)}` be the unit paraboloid in `E × ℝ`. For a
point `p` of `E` let `e(p)` be the hyperplane `t = 2 ⟪p, x⟫ - ‖p‖ ^ 2`, which is tangent to `U` at
`(p, ‖p‖ ^ 2)`. The vertical distance from the point of `U` above `x` to `e(p)` is the square of the
distance from `x` to `p`. So `p i` is a nearest site of `x` if and only if `e(p i)` is the highest
of the hyperplanes above `x`, and the Voronoi diagram is the projection of the polyhedron of the
points on or above all hyperplanes `e(p i)`. For sites with weights `w i` the hyperplane is lifted
by `w i`, and the projection is the power diagram.

## Main definitions

* `liftedForm p w`, `liftedHyperplane p w`: the affine function `2 ⟪p, x⟫ - ‖p‖ ^ 2 + w` and its
  graph.
* `liftedPolyhedron p w`: the points on or above the hyperplanes of all sites.

## Main results

* `sq_norm_sub_liftedForm`: **the vertical distance is `dist x p ^ 2 - w`**.
* `powerCell_eq_envelopeRegion`, `voronoiRegion_eq_envelopeRegion`.
* `powerFaceOrderIso`, `voronoiFaceOrderIso`: **the nonempty proper faces of the lifted polyhedron
  correspond to the faces of the diagram**.
* `image_fst_facets_voronoi`: **for different sites the regions are the projections of the facets**.
* `ncard_facets_voronoiRegion_le`: a region has at most `n - 1` facets.
* `ncard_faces_powerCell_le`, `ncard_faces_voronoiRegion_le`: **a diagram of `n` sites in dimension
  `d` has at most `2^(d+2) C(n + d + 2, ⌈d/2⌉)` faces**, and so at most
  `2^(d+2) (d+3)^⌈d/2⌉ n^⌈d/2⌉` faces.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes TopComb.PowerDiagrams
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ι → E} {w : ι → ℝ}
  {i : ι} {C : Set E}

/-! ### The lifted hyperplanes -/

/-- The affine function `x ↦ 2 ⟪p, x⟫ - ‖p‖ ^ 2 + w` of a site `p` with the weight `w`. -/
noncomputable def liftedForm (p : E) (w : ℝ) : E →ᴬ[ℝ] ℝ :=
  ((2 : ℝ) • innerSL ℝ p).toContinuousAffineMap + ContinuousAffineMap.const ℝ E (w - ‖p‖ ^ 2)

theorem liftedForm_apply (p : E) (w : ℝ) (x : E) :
    liftedForm p w x = 2 * ⟪p, x⟫ - ‖p‖ ^ 2 + w := by
  change 2 * ⟪p, x⟫ + (w - ‖p‖ ^ 2) = _
  ring

/-- The hyperplane `t = 2 ⟪p, x⟫ - ‖p‖ ^ 2 + w` of `E × ℝ`. For `w = 0` it is tangent to the
paraboloid `t = ‖x‖ ^ 2` at the point above `p`. -/
def liftedHyperplane (p : E) (w : ℝ) : AffineSubspace ℝ (E × ℝ) :=
  graphDual ((2 : ℝ) • p, ‖p‖ ^ 2 - w)

theorem mem_liftedHyperplane {p : E} {w : ℝ} {z : E × ℝ} :
    z ∈ liftedHyperplane p w ↔ z.2 = liftedForm p w z.1 := by
  rw [liftedHyperplane, mem_graphDual, liftedForm_apply]
  simp only [inner_smul_left, conj_trivial]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]

theorem isAbove_liftedHyperplane {p : E} {w : ℝ} {z : E × ℝ} :
    IsAbove z (liftedHyperplane p w) ↔ liftedForm p w z.1 < z.2 := by
  rw [liftedHyperplane, isAbove_graphDual, liftedForm_apply]
  simp only [inner_smul_left, conj_trivial]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]

theorem isBelow_liftedHyperplane {p : E} {w : ℝ} {z : E × ℝ} :
    IsBelow z (liftedHyperplane p w) ↔ z.2 < liftedForm p w z.1 := by
  rw [liftedHyperplane, isBelow_graphDual, liftedForm_apply]
  simp only [inner_smul_left, conj_trivial]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]

/-- **The vertical distance from the paraboloid to a lifted hyperplane** is the squared distance
from the site, minus the weight (J. Matoušek, *Lectures on Discrete Geometry*, Proposition 5.7.2).
-/
theorem sq_norm_sub_liftedForm (p : E) (w : ℝ) (x : E) :
    ‖x‖ ^ 2 - liftedForm p w x = dist x p ^ 2 - w := by
  rw [liftedForm_apply, dist_eq_norm, norm_sub_sq_real, real_inner_comm]
  ring

theorem liftedForm_le_iff {p q : E} {v w : ℝ} {x : E} :
    liftedForm p v x ≤ liftedForm q w x ↔ dist x q ^ 2 - w ≤ dist x p ^ 2 - v := by
  rw [← sq_norm_sub_liftedForm, ← sq_norm_sub_liftedForm, sub_le_sub_iff_left]

theorem powerCell_eq_envelopeRegion (p : ι → E) (w : ι → ℝ) :
    powerCell p w = envelopeRegion fun i => liftedForm (p i) (w i) := by
  ext i x
  exact forall_congr' fun j => liftedForm_le_iff.symm

omit [InnerProductSpace ℝ E] in
theorem voronoiRegion_eq_powerCell (p : ι → E) : voronoiRegion p = powerCell p 0 :=
  funext fun i => (powerCell_const 0 i).symm

theorem voronoiRegion_eq_envelopeRegion (p : ι → E) :
    voronoiRegion p = envelopeRegion fun i => liftedForm (p i) 0 := by
  rw [voronoiRegion_eq_powerCell, powerCell_eq_envelopeRegion]
  rfl

/-- The points of `E × ℝ` that lie on or above the hyperplanes of all sites. -/
def liftedPolyhedron (p : ι → E) (w : ι → ℝ) : Set (E × ℝ) :=
  {z | ∀ i, z ∈ liftedHyperplane (p i) (w i) ∨ IsAbove z (liftedHyperplane (p i) (w i))}

theorem liftedPolyhedron_eq (p : ι → E) (w : ι → ℝ) :
    liftedPolyhedron p w = envelopeEpigraph fun i => liftedForm (p i) (w i) := by
  ext z
  refine forall_congr' fun i => ?_
  rw [mem_liftedHyperplane, isAbove_liftedHyperplane, le_iff_eq_or_lt, eq_comm]

theorem isConvexPolyhedron_liftedPolyhedron [Finite ι] (p : ι → E) (w : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (liftedPolyhedron p w) := by
  rw [liftedPolyhedron_eq]
  exact isConvexPolyhedron_envelopeEpigraph

/-! ### The faces of the diagram -/

/-- **Power diagrams are projections of polyhedra**: the nonempty proper faces of the lifted
polyhedron correspond to the faces of the power diagram, by the projection to `E`. -/
noncomputable def powerFaceOrderIso [Finite ι] (p : ι → E) (w : ι → ℝ) :
    {F : Set (E × ℝ) // IsFace (liftedPolyhedron p w) F ∧ F.Nonempty ∧ F ≠ liftedPolyhedron p w} ≃o
      diagramFaces (powerCell p w) :=
  (orderIsoOfEq
      ({F | IsFace (liftedPolyhedron p w) F ∧ F.Nonempty ∧ F ≠ liftedPolyhedron p w})
      ({F | IsFace (envelopeEpigraph fun i => liftedForm (p i) (w i)) F ∧ F.Nonempty ∧
        F ≠ envelopeEpigraph fun i => liftedForm (p i) (w i)}) (by rw [liftedPolyhedron_eq])).trans
    ((envelopeFaceOrderIso fun i => liftedForm (p i) (w i)).trans
      (orderIsoOfEq _ _ (by rw [powerCell_eq_envelopeRegion])))

@[simp] theorem coe_powerFaceOrderIso [Finite ι] (p : ι → E) (w : ι → ℝ)
    (F : {F : Set (E × ℝ) //
      IsFace (liftedPolyhedron p w) F ∧ F.Nonempty ∧ F ≠ liftedPolyhedron p w}) :
    (powerFaceOrderIso p w F : Set E) = Prod.fst '' F.1 := rfl

/-- **Voronoi diagrams are projections of polyhedra** (J. Matoušek, *Lectures on Discrete Geometry*,
Corollary 5.7.3): the nonempty proper faces of the lifted polyhedron correspond to the faces of the
Voronoi diagram, by the projection to `E`. -/
noncomputable def voronoiFaceOrderIso [Finite ι] (p : ι → E) :
    {F : Set (E × ℝ) // IsFace (liftedPolyhedron p 0) F ∧ F.Nonempty ∧ F ≠ liftedPolyhedron p 0} ≃o
      diagramFaces (voronoiRegion p) :=
  (powerFaceOrderIso p 0).trans (orderIsoOfEq _ _ (by rw [voronoiRegion_eq_powerCell]))

@[simp] theorem coe_voronoiFaceOrderIso [Finite ι] (p : ι → E)
    (F : {F : Set (E × ℝ) //
      IsFace (liftedPolyhedron p 0) F ∧ F.Nonempty ∧ F ≠ liftedPolyhedron p 0}) :
    (voronoiFaceOrderIso p F : Set E) = Prod.fst '' F.1 := rfl

/-- The projection keeps the dimensions of the nonempty proper faces of the lifted polyhedron. -/
theorem affineDim_image_fst_liftedPolyhedron [Finite ι] {F : Set (E × ℝ)}
    (hF : IsFace (liftedPolyhedron p w) F) (hne : F.Nonempty) (hF' : F ≠ liftedPolyhedron p w) :
    affineDim (Prod.fst '' F) = affineDim F := by
  rw [liftedPolyhedron_eq] at hF hF'
  exact affineDim_image_fst hF hne hF'

/-- The cells of a power diagram are convex polyhedra. -/
theorem isConvexPolyhedron_powerCell [Finite ι] (i : ι) :
    TauCeti.IsConvexPolyhedron (powerCell p w i) := by
  rw [powerCell_eq_envelopeRegion]
  exact isConvexPolyhedron_envelopeRegion i

/-- The nonempty faces of a cell are the faces of the power diagram that belong to sets `σ` with
`i ∈ σ`. -/
theorem isFace_powerCell_iff [Finite ι] (hC : C.Nonempty) : IsFace (powerCell p w i) C ↔
    ∃ σ : Set ι, i ∈ σ ∧ C = ⋂ j ∈ σ, powerCell p w j := by
  rw [powerCell_eq_envelopeRegion]
  exact isFace_envelopeRegion_iff hC

/-- The regions of a Voronoi diagram are convex polyhedra. -/
theorem isConvexPolyhedron_voronoiRegion [Finite ι] (i : ι) :
    TauCeti.IsConvexPolyhedron (voronoiRegion p i) := by
  rw [voronoiRegion_eq_powerCell]
  exact isConvexPolyhedron_powerCell i

/-- The nonempty faces of a region are the faces of the Voronoi diagram that belong to sets `σ` with
`i ∈ σ`. -/
theorem isFace_voronoiRegion_iff [Finite ι] (hC : C.Nonempty) : IsFace (voronoiRegion p i) C ↔
    ∃ σ : Set ι, i ∈ σ ∧ C = ⋂ j ∈ σ, voronoiRegion p j := by
  rw [voronoiRegion_eq_powerCell]
  exact isFace_powerCell_iff hC

omit [InnerProductSpace ℝ E] in
/-- **A region of the Voronoi diagram** is the intersection of the half-spaces `dist x (p i) ≤
dist x (p j)` for `j ≠ i`. -/
theorem voronoiRegion_eq_iInter (p : ι → E) (i : ι) :
    voronoiRegion p i = ⋂ j ∈ {j | j ≠ i}, {x | dist x (p i) ≤ dist x (p j)} := by
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h j _ => h j, fun h j => ?_⟩
  by_cases hj : j = i
  · rw [hj]
  · exact h j hj

omit [InnerProductSpace ℝ E] in
/-- The site `p i` is an interior point of its region, if the sites are different. -/
theorem mem_interior_voronoiRegion [Finite ι] (hp : Function.Injective p) (i : ι) :
    p i ∈ interior (voronoiRegion p i) := by
  have h1 : IsOpen {x | ∀ j : {j // j ≠ i}, dist x (p i) < dist x (p j)} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : {x | ∀ j : {j // j ≠ i}, dist x (p i) < dist x (p j)} ⊆ voronoiRegion p i := by
    intro x hx j
    by_cases hj : j = i
    · rw [hj]
    · exact (hx ⟨j, hj⟩).le
  refine interior_maximal h2 h1 fun j => ?_
  rw [dist_self, dist_pos]
  exact hp.ne j.2.symm

variable [FiniteDimensional ℝ E]

/-- **A region of the Voronoi diagram of `n` points has at most `n - 1` facets** (J. Matoušek,
*Lectures on Discrete Geometry*, Observation 5.7.1). -/
theorem ncard_facets_voronoiRegion_le [Finite ι] (i : ι) :
    {H | IsFacet (voronoiRegion p i) H}.ncard ≤ Nat.card ι - 1 := by
  rw [voronoiRegion_eq_envelopeRegion]
  exact ncard_facets_envelopeRegion_le i

/-- For different sites the faces of the power diagram with interior points are the cells with
interior points. -/
theorem mem_diagramFaces_powerCell_interior_iff (hp : Function.Injective p) :
    C ∈ diagramFaces (powerCell p w) ∧ (interior C).Nonempty ↔
      ∃ i, C = powerCell p w i ∧ (interior (powerCell p w i)).Nonempty := by
  borelize E
  constructor
  · rintro ⟨⟨-, σ, ⟨i, hi⟩, rfl⟩, x, hx⟩
    have h1 : ∀ j ∈ σ, x ∈ interior (powerCell p w j) := fun j hj =>
      interior_mono (biInter_subset_of_mem hj) hx
    have h2 : σ = {i} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩
      by_contra h
      exact disjoint_left.1 (disjoint_interior_powerCell hp h) (h1 j hj) (h1 i hi)
    exact ⟨i, by simp [h2], x, h1 i hi⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨region_mem_diagramFaces (h.mono interior_subset), h⟩

/-- **The cells of a power diagram with interior points are the projections of the facets** of the
lifted polyhedron, if the sites are different. -/
theorem image_fst_facets_power [Finite ι] (hp : Function.Injective p) :
    (fun F => Prod.fst '' F) '' {F | IsFacet (liftedPolyhedron p w) F} =
      {C | ∃ i, C = powerCell p w i ∧ (interior (powerCell p w i)).Nonempty} := by
  ext C
  change C ∈ _ ↔ ∃ i, C = powerCell p w i ∧ (interior (powerCell p w i)).Nonempty
  rw [← mem_diagramFaces_powerCell_interior_iff hp, powerCell_eq_envelopeRegion,
    ← image_fst_faces, liftedPolyhedron_eq]
  constructor
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨h1, h2⟩ := isFacet_envelopeEpigraph_iff.1 hF
    exact ⟨⟨F, h1, rfl⟩, h2⟩
  · rintro ⟨⟨F, h1, rfl⟩, h2⟩
    exact ⟨F, isFacet_envelopeEpigraph_iff.2 ⟨h1, h2⟩, rfl⟩

/-- **The regions of the Voronoi diagram are the projections of the facets of the lifted
polyhedron**, if the sites are different (J. Matoušek, *Lectures on Discrete Geometry*, Corollary
5.7.3). -/
theorem image_fst_facets_voronoi [Finite ι] (hp : Function.Injective p) :
    (fun F => Prod.fst '' F) '' {F | IsFacet (liftedPolyhedron p 0) F} =
      range (voronoiRegion p) := by
  rw [image_fst_facets_power hp, ← voronoiRegion_eq_powerCell]
  ext C
  constructor
  · rintro ⟨i, rfl, -⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl, _, mem_interior_voronoiRegion hp i⟩

/-! ### The number of faces -/

/-- The number of the faces of an upper envelope of `n` affine functions. -/
theorem ncard_faces_envelopeRegion_le [Finite ι] (f : ι → E →ᴬ[ℝ] ℝ) :
    (diagramFaces (envelopeRegion f)).ncard ≤
      2 ^ (finrank ℝ E + 2) *
        (Nat.card ι + finrank ℝ E + 2).choose ((finrank ℝ E + 1) / 2) := by
  let g : ι → E × ℝ →ᴬ[ℝ] ℝ := fun i =>
    (f i).comp (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap -
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have h1 : envelopeEpigraph f = {z | ∀ i, g i z ≤ 0} := by
    ext z
    exact forall_congr' fun i => sub_nonpos.symm
  have hd : finrank ℝ (E × ℝ) = finrank ℝ E + 1 := by simp
  have h2 := ncard_nonempty_faces_le_choose g (h1 ▸ interior_envelopeEpigraph_nonempty)
    (by omega)
  rw [← h1, hd] at h2
  have h3 : {F | IsFace (envelopeEpigraph f) F ∧ F.Nonempty}.Finite :=
    isConvexPolyhedron_envelopeEpigraph.finite_setOf_isExposed.subset fun F hF => hF.1
  have h4 : {F | IsFace (envelopeEpigraph f) F ∧ F.Nonempty ∧ F ≠ envelopeEpigraph f} ⊆
      {F | IsFace (envelopeEpigraph f) F ∧ F.Nonempty} := fun F hF => ⟨hF.1, hF.2.1⟩
  rw [ncard_diagramFaces_eq]
  exact (ncard_le_ncard h4 h3).trans h2

/-- **The number of the faces of a power diagram** of `n` sites in dimension `d` is at most
`2^(d+2) C(n + d + 2, ⌈d/2⌉)`. -/
theorem ncard_faces_powerCell_le [Finite ι] (p : ι → E) (w : ι → ℝ) :
    (diagramFaces (powerCell p w)).ncard ≤
      2 ^ (finrank ℝ E + 2) *
        (Nat.card ι + finrank ℝ E + 2).choose ((finrank ℝ E + 1) / 2) := by
  rw [powerCell_eq_envelopeRegion]
  exact ncard_faces_envelopeRegion_le _

/-- **The number of the faces of a Voronoi diagram** of `n` points in dimension `d` is at most
`2^(d+2) C(n + d + 2, ⌈d/2⌉)` (J. Matoušek, *Lectures on Discrete Geometry*, Corollary 5.7.4). -/
theorem ncard_faces_voronoiRegion_le [Finite ι] (p : ι → E) :
    (diagramFaces (voronoiRegion p)).ncard ≤
      2 ^ (finrank ℝ E + 2) *
        (Nat.card ι + finrank ℝ E + 2).choose ((finrank ℝ E + 1) / 2) := by
  rw [voronoiRegion_eq_powerCell]
  exact ncard_faces_powerCell_le p 0

/-- **For fixed dimension `d` the number of the faces of a Voronoi diagram** of `n` points is
`O(n^⌈d/2⌉)` (J. Matoušek, *Lectures on Discrete Geometry*, Corollary 5.7.4). -/
theorem ncard_faces_voronoiRegion_le_pow [Finite ι] [Nonempty ι] (p : ι → E) :
    (diagramFaces (voronoiRegion p)).ncard ≤
      2 ^ (finrank ℝ E + 2) * (finrank ℝ E + 3) ^ ((finrank ℝ E + 1) / 2) *
        Nat.card ι ^ ((finrank ℝ E + 1) / 2) := by
  refine (ncard_faces_voronoiRegion_le p).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _))
  have : 1 ≤ Nat.card ι := Nat.card_pos
  nlinarith

end TopComb.VoronoiDiagrams
