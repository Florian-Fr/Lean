module

public import TopComb.Polytopes.FreeSums

/-!
# Bipyramids

Let `P` be a polytope, and let `x` and `y` be points outside the affine hull of `P` such that a
relative interior point of the segment from `x` to `y` is a relative interior point of `P`. The
convex hull of `P`, `x` and `y` is the bipyramid over `P`. It is the free sum of `P` and the
segment.

* `TopComb.Polytopes.IsBipyramidPair P x y`: the condition on the two apexes;
  `TopComb.Polytopes.bipyramid P x y`: the bipyramid.
* `TopComb.Polytopes.IsBipyramidPair.isFace_iff`: **the faces of the bipyramid other than itself are
  the faces `F ≠ P` of `P` and the pyramids over them with the apexes `x` and `y`**.
* `IsBipyramidPair.affineDim_bipyramid`, `ncard_extremePoints_bipyramid`, `ncard_facets_bipyramid`:
  dimension, number of vertices and number of facets.
* `IsBipyramidPair.nonempty_orderIso`: the combinatorial type does not depend on the apexes.
* `IsBipyramidPair.isSimplicial_iff`: the bipyramid is simplicial if and only if `P` is.
* `IsBipyramidPair.isCombinatoriallyPolar`: **prisms are polar to bipyramids**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P K : Set E} {x y : E}

/-- The condition on the **apexes of a bipyramid** over `P`: the points `x` and `y` are outside the
affine hull of `P`, and a relative interior point of the segment between them is a relative interior
point of `P` (G. M. Ziegler, *Lectures on Polytopes*, Example 0.5). -/
structure IsBipyramidPair (P : Set E) (x y : E) : Prop where
  /-- The first apex is outside the affine hull. -/
  left_notMem : x ∉ affineSpan ℝ P
  /-- The second apex is outside the affine hull. -/
  right_notMem : y ∉ affineSpan ℝ P
  /-- The open segment between the apexes meets the relative interior. -/
  exists_mem : ∃ z ∈ openSegment ℝ x y, z ∈ intrinsicInterior ℝ P

/-- The **bipyramid** over `P` with the apexes `x` and `y`. -/
def bipyramid (P : Set E) (x y : E) : Set E := convexHull ℝ (P ∪ {x, y})

theorem bipyramid_eq_convexHull_union_segment (P : Set E) (x y : E) :
    bipyramid P x y = convexHull ℝ (P ∪ segment ℝ x y) := by
  refine Subset.antisymm (convexHull_mono (union_subset_union_right P ?_))
    (convexHull_min (union_subset ?_ ?_) (convex_convexHull ℝ _))
  · exact insert_subset (left_mem_segment ℝ x y) (singleton_subset_iff.2 (right_mem_segment ℝ x y))
  · exact subset_union_left.trans (subset_convexHull ℝ _)
  · rw [← convexHull_pair]
    exact convexHull_mono subset_union_right

theorem isPolytope_bipyramid (hP : IsPolytope P) (x y : E) : IsPolytope (bipyramid P x y) := by
  rw [bipyramid_eq_convexHull_union_segment]
  exact isPolytope_convexHull_union hP (isPolytope_segment x y)

theorem IsBipyramidPair.symm (h : IsBipyramidPair P x y) : IsBipyramidPair P y x :=
  ⟨h.right_notMem, h.left_notMem, by rw [openSegment_symm]; exact h.exists_mem⟩

theorem IsBipyramidPair.ne (h : IsBipyramidPair P x y) : x ≠ y := by
  rintro rfl
  obtain ⟨z, hz, hzP⟩ := h.exists_mem
  rw [openSegment_same, mem_singleton_iff] at hz
  exact h.left_notMem (hz ▸ subset_affineSpan ℝ P (intrinsicInterior_subset hzP))

variable [FiniteDimensional ℝ E]

/-- A point of the open segment is a relative interior point of the segment. -/
theorem mem_intrinsicInterior_segment {z : E} (hz : z ∈ openSegment ℝ x y) :
    z ∈ intrinsicInterior ℝ (segment ℝ x y) := by
  have h1 := (tfae_mem_intrinsicInterior (isPolytope_segment x y)
    (openSegment_subset_segment ℝ x y hz) rfl).out 1 3
  refine h1.2 fun l c hl hc => ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hx := hl x (left_mem_segment ℝ x y)
  have hy := hl y (right_mem_segment ℝ x y)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hc
  have h2 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have h3 := mul_le_mul_of_nonneg_left hx ha.le
  have h4 := mul_le_mul_of_nonneg_left hy hb.le
  have h5 : l x = c := mul_left_cancel₀ ha.ne' (by linarith)
  have h6 : l y = c := mul_left_cancel₀ hb.ne' (by linarith)
  rintro _ ⟨s, t, -, -, hst, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h5, h6, ← add_mul, hst, one_mul]

/-- The base and the segment between the apexes form a free sum pair. -/
theorem IsBipyramidPair.exists_isFreeSumPair (h : IsBipyramidPair P x y) :
    ∃ z, IsFreeSumPair P (segment ℝ x y) z := by
  obtain ⟨z, hz, hzP⟩ := h.exists_mem
  refine ⟨z, hzP, mem_intrinsicInterior_segment hz, ?_⟩
  have h1 : vectorSpan ℝ (segment ℝ x y) = Submodule.span ℝ {y - x} := by
    rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_pair_rev]
    rfl
  rw [h1, Submodule.disjoint_span_singleton' (sub_ne_zero.2 h.ne.symm)]
  intro h2
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  refine h.left_notMem ?_
  rw [← direction_affineSpan] at h2
  have h3 := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ (-b) h2)
    (subset_affineSpan ℝ P (intrinsicInterior_subset hzP))
  have h4 : -b • (y - x) +ᵥ (a • x + b • y) = x := by
    rw [vadd_eq_add, neg_smul, smul_sub]
    calc -(b • y - b • x) + (a • x + b • y) = (a + b) • x := by rw [add_smul]; abel
      _ = x := by rw [hab, one_smul]
  rwa [h4] at h3

/-- **The dimension of a bipyramid** is `dim P + 1`. -/
theorem IsBipyramidPair.affineDim_bipyramid (h : IsBipyramidPair P x y) :
    affineDim (bipyramid P x y) = affineDim P + 1 := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  rw [bipyramid_eq_convexHull_union_segment, hz.affineDim_convexHull, affineDim_segment h.ne]

omit [FiniteDimensional ℝ E] in
/-- The extreme points of a segment are its end points. -/
theorem extremePoints_segment_eq (x y : E) : (segment ℝ x y).extremePoints ℝ = {x, y} := by
  have h1 : (segment ℝ x y).extremePoints ℝ ⊆ {x, y} := by
    rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  have key : ∀ a b : E, (segment ℝ a b).extremePoints ℝ ⊆ {a, b} →
      a ∈ (segment ℝ a b).extremePoints ℝ := fun a b h => by
    by_contra ha
    have h2 : (segment ℝ a b).extremePoints ℝ ⊆ {b} := fun v hv =>
      (h hv).resolve_left fun h' => ha (h' ▸ hv)
    have h3 := (isPolytope_segment a b).convexHull_extremePoints
    have h4 := h3.le (left_mem_segment ℝ a b)
    have h5 := convexHull_mono h2 h4
    rw [convexHull_singleton, mem_singleton_iff] at h5
    subst h5
    rw [segment_same, extremePoints_singleton] at ha
    exact ha rfl
  refine Subset.antisymm h1 (insert_subset (key x y h1) (singleton_subset_iff.2 ?_))
  rw [segment_symm]
  exact key y x (by rwa [segment_symm, pair_comm])

/-- The faces of a segment other than the segment are the empty set and the two end points. -/
theorem isFace_segment_and_ne_iff (hxy : x ≠ y) {F : Set E} :
    IsFace (segment ℝ x y) F ∧ F ≠ segment ℝ x y ↔ F = ∅ ∨ F = {x} ∨ F = {y} := by
  have hS := isPolytope_segment x y
  have hd := affineDim_segment hxy
  have hext : (segment ℝ x y).extremePoints ℝ = {x, y} := extremePoints_segment_eq x y
  constructor
  · rintro ⟨hF, hne⟩
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact Or.inl rfl
    · have h1 := affineDim_lt_of_isFace_ne hS.convex hF hFne hne
      obtain ⟨v, rfl⟩ := exists_eq_singleton_of_affineDim_eq_zero hFne (by omega)
      obtain ⟨w, hw, hwv⟩ := exists_extremePoint_mem hS hF hFne
      rw [hext, mem_singleton_iff.1 hwv] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · have key : ∀ v ∈ ({x, y} : Set E), IsFace (segment ℝ x y) {v} ∧ {v} ≠ segment ℝ x y :=
      fun v hv => ⟨isFace_vertex hS ⟨v, hext ▸ hv⟩, fun h => by
        rw [← h, affineDim_singleton] at hd
        omega⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨isFace_empty _, (nonempty_of_mem (left_mem_segment ℝ x y)).ne_empty.symm⟩
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inr rfl)

/-- **The faces of a bipyramid** other than itself are the faces `F ≠ P` of the base and the
pyramids over them with one of the two apexes; the empty face gives the apexes. -/
theorem IsBipyramidPair.isFace_iff (h : IsBipyramidPair P x y) (hP : IsPolytope P) :
    IsFace (bipyramid P x y) K ∧ K ≠ bipyramid P x y ↔
      ∃ F, (IsFace P F ∧ F ≠ P) ∧ (K = F ∨ K = pyramid F x ∨ K = pyramid F y) := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  rw [bipyramid_eq_convexHull_union_segment, hz.isFace_and_ne_iff hP (isPolytope_segment x y)]
  refine exists_congr fun F => ?_
  simp only [isFace_segment_and_ne_iff h.ne, pyramid_eq_convexHull_union]
  constructor
  · rintro ⟨G, hF, rfl | rfl | rfl, rfl⟩
    · rw [union_empty, (hF.1.convex hP.convex).convexHull_eq]
      exact ⟨hF, Or.inl rfl⟩
    · exact ⟨hF, Or.inr (Or.inl rfl)⟩
    · exact ⟨hF, Or.inr (Or.inr rfl)⟩
  · rintro ⟨hF, rfl | rfl | rfl⟩
    · exact ⟨∅, hF, Or.inl rfl, by rw [union_empty, (hF.1.convex hP.convex).convexHull_eq]⟩
    · exact ⟨{x}, hF, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨{y}, hF, Or.inr (Or.inr rfl), rfl⟩

theorem ncard_facets_segment (hxy : x ≠ y) : {H | IsFacet (segment ℝ x y) H}.ncard = 2 := by
  have h1 : {H | IsFacet (segment ℝ x y) H} = {{x}, {y}} := by
    ext H
    constructor
    · intro hH
      rcases (isFace_segment_and_ne_iff hxy).1 ⟨hH.1, hH.2.2.1⟩ with rfl | rfl | rfl
      · exact absurd rfl hH.2.1.ne_empty
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hH
      have h2 := (isFace_segment_and_ne_iff hxy).2 (Or.inr hH)
      have hd := affineDim_segment hxy
      rcases hH with rfl | rfl <;>
        exact ⟨h2.1, singleton_nonempty _, h2.2, by rw [affineDim_singleton, hd]⟩
  rw [h1, ncard_pair fun h => hxy (singleton_injective h)]

/-- **The bipyramid has two vertices more** than its base, if the base is not a point. -/
theorem IsBipyramidPair.ncard_extremePoints_bipyramid (h : IsBipyramidPair P x y)
    (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    ((bipyramid P x y).extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard + 2 := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  rw [bipyramid_eq_convexHull_union_segment, hz.ncard_extremePoints hP (isPolytope_segment x y) hd
    (affineDim_segment h.ne).ge, extremePoints_segment_eq, ncard_pair h.ne]

/-- **The bipyramid has twice as many facets** as its base, if the base is not a point. -/
theorem IsBipyramidPair.ncard_facets_bipyramid (h : IsBipyramidPair P x y) (hP : IsPolytope P)
    (hd : 1 ≤ affineDim P) :
    {H | IsFacet (bipyramid P x y) H}.ncard = {H | IsFacet P H}.ncard * 2 := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  rw [bipyramid_eq_convexHull_union_segment, hz.ncard_facets hP (isPolytope_segment x y) hd
    (affineDim_segment h.ne).ge, ncard_facets_segment h.ne]

/-- **A bipyramid is simplicial if and only if its base is simplicial.** -/
theorem IsBipyramidPair.isSimplicial_iff (h : IsBipyramidPair P x y) (hP : IsPolytope P) :
    IsSimplicial (bipyramid P x y) ↔ IsSimplicial P := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  rw [bipyramid_eq_convexHull_union_segment, hz.isSimplicial_iff hP (isPolytope_segment x y)]
  exact and_iff_left (isSimplicial_of_affineDim_le_two (isPolytope_segment x y)
    ((affineDim_segment h.ne).le.trans one_le_two))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q : Set E'} {x' y' : E'}

/-- All segments with different end points have isomorphic face lattices. -/
theorem nonempty_orderIso_segment (h : x ≠ y) (h' : x' ≠ y') :
    Nonempty (FaceLattice (segment ℝ x y) ≃o FaceLattice (segment ℝ x' y')) := by
  have hr : faceRank (segment ℝ x y) = faceRank (segment ℝ x' y') := by
    rw [faceRank_of_nonempty ⟨x, left_mem_segment ℝ x y⟩,
      faceRank_of_nonempty ⟨x', left_mem_segment ℝ x' y'⟩, affineDim_segment h,
      affineDim_segment h']
  exact (affinelyIsomorphic_of_affineDim_le_one (isPolytope_segment x y)
    (isPolytope_segment x' y') (affineDim_segment h).le hr).nonempty_orderIso
      (isPolytope_segment x y).convex

/-- **The combinatorial type of a bipyramid** is determined by the combinatorial type of the base;
it does not depend on the apexes. -/
theorem IsBipyramidPair.nonempty_orderIso (h : IsBipyramidPair P x y) (hP : IsPolytope P)
    (h' : IsBipyramidPair Q x' y') (hQ : IsPolytope Q) (e : FaceLattice P ≃o FaceLattice Q) :
    Nonempty (FaceLattice (bipyramid P x y) ≃o FaceLattice (bipyramid Q x' y')) := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  obtain ⟨z', hz'⟩ := h'.exists_isFreeSumPair
  obtain ⟨e'⟩ := nonempty_orderIso_segment h.ne h'.ne
  rw [bipyramid_eq_convexHull_union_segment, bipyramid_eq_convexHull_union_segment]
  exact hz.nonempty_orderIso hP (isPolytope_segment x y) hz' hQ (isPolytope_segment x' y') e e'

omit [FiniteDimensional ℝ E'] in
/-- **Prisms are polar to bipyramids** (G. M. Ziegler, *Lectures on Polytopes*, Example 0.5): if `Q`
is combinatorially polar to `P`, then a prism over `Q` is combinatorially polar to a bipyramid
over `P`. -/
theorem IsBipyramidPair.isCombinatoriallyPolar (h : IsBipyramidPair P x y) (hP : IsPolytope P)
    (hPQ : IsCombinatoriallyPolar P Q) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {a b : V} (hab : a ≠ b) :
    IsCombinatoriallyPolar (bipyramid P x y) (Q ×ˢ segment ℝ a b) := by
  obtain ⟨z, hz⟩ := h.exists_isFreeSumPair
  rw [bipyramid_eq_convexHull_union_segment]
  refine hz.isCombinatoriallyPolar hP (isPolytope_segment x y) hPQ ?_
  obtain ⟨R, hR, -, hd, hRS⟩ := exists_isCombinatoriallyPolar (isPolytope_segment x y)
    ⟨x, left_mem_segment ℝ x y⟩
  obtain ⟨c, d, hcd, hR'⟩ :=
    exists_eq_segment_of_affineDim_eq_one hR (hd.trans (affineDim_segment h.ne))
  subst hR'
  obtain ⟨e⟩ := nonempty_orderIso_segment hcd hab
  exact hRS.congr_right e

end TopComb.Polytopes
