module

public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.SimplexFaces

/-!
# Cutting off a simple vertex of a polytope

Let `v` be a vertex of the polytope `P` whose neighbours are the points `n i`, where the vectors
`n i - v` are linearly independent. On every edge `[v, n i]` a cutting point
`p i = v + s i • (n i - v)` with `0 < s i ≤ 1` is chosen; the end `n i` is allowed. The hyperplane
through the points `p i` divides `P` into the simplex with the vertices `v` and `p i` and the
remaining part `Q`.

* `TopComb.Polytopes.IsVertexCut P v n s f`: these data, together with a linear functional `f` that
  is `f v + 1` at the points `p i`. The remaining part is `upperPart P f (f v + 1)`.
* `TopComb.Polytopes.linearIndependent_neighbors`: the edges at a vertex with `dim P` neighbours are
  linearly independent.
* `TopComb.Polytopes.exists_isVertexCut`: such a functional exists for all `s`.
* `TopComb.Polytopes.IsVertexCut.extremePoints_upperPart`: the vertices of the remaining part are
  the vertices of `P` other than `v` and the points `p i`.
* `TopComb.Polytopes.IsVertexCut.isFace_segment_iff`: the edges of the remaining part with an end
  outside of the hyperplane are the edges of `P` that do not contain `v` and the segments
  `[p i, n i]`; `TopComb.Polytopes.IsVertexCut.isFace_segment_cutPoint`: any two of the points `p i`
  are joined by an edge.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 4.2.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Set E} {v x y : E} {n : ι → E} {s : ι → ℝ} {f : E →ₗ[ℝ] ℝ}

/-- If the neighbours of `v` are listed by an index type with `dim P` elements, then the vectors of
the edges at `v` are linearly independent. -/
theorem linearIndependent_neighbors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} {v : E} {ι : Type*} [Fintype ι] (hP : IsPolytope P)
    (hv : v ∈ P.extremePoints ℝ) {n : ι → E} (hn : range n = neighbors P v)
    (hc : Fintype.card ι = affineDim P) : LinearIndependent ℝ fun i => n i - v := by
  rw [linearIndependent_iff_card_eq_finrank_span, hc, affineDim_def, ← span_neighbors hP hv, ← hn,
    ← range_comp]
  rfl

/-- **The data of a cut at a simple vertex**: the neighbours of the vertex `v` of `P` are the points
`n i`, the vectors `n i - v` are linearly independent, and the functional `f` has the value
`f v + 1` at the point `v + s i • (n i - v)` of the edge `[v, n i]`, where `0 < s i ≤ 1`. -/
structure IsVertexCut (P : Set E) (v : E) (n : ι → E) (s : ι → ℝ) (f : E →ₗ[ℝ] ℝ) : Prop where
  isPolytope : IsPolytope P
  mem_extremePoints : v ∈ P.extremePoints ℝ
  range_eq : range n = neighbors P v
  linearIndependent : LinearIndependent ℝ fun i => n i - v
  pos : ∀ i, 0 < s i
  le_one : ∀ i, s i ≤ 1
  apply_eq : ∀ i, s i * f (n i - v) = 1

/-- The cutting point on the edge from `v` to `n i`. -/
def cutPoint (v : E) (n : ι → E) (s : ι → ℝ) (i : ι) : E := v + s i • (n i - v)

/-- The cutting points with parameter one are the ends of the edges. -/
theorem cutPoint_eq {i : ι} (hi : s i = 1) : cutPoint v n s i = n i := by
  rw [cutPoint, hi, one_smul, add_sub_cancel]

/-- **Existence of the cut** for all choices of the cutting points. -/
theorem exists_isVertexCut (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ)
    (hn : range n = neighbors P v) (hli : LinearIndependent ℝ fun i => n i - v)
    (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i ≤ 1) : ∃ f, IsVertexCut P v n s f := by
  obtain ⟨f, hf⟩ := ((Module.Basis.span hli).constr ℝ fun i => (s i)⁻¹).exists_extend
  refine ⟨f, hP, hv, hn, hli, h0, h1, fun i => ?_⟩
  have h2 : f (n i - v) = (s i)⁻¹ := by
    have h3 := LinearMap.congr_fun hf (Module.Basis.span hli i)
    rw [Module.Basis.constr_basis] at h3
    rw [← h3, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  rw [h2, mul_inv_cancel₀ (h0 i).ne']

namespace IsVertexCut

variable (h : IsVertexCut P v n s f)
include h

theorem neighbor_mem (i : ι) : n i ∈ neighbors P v := h.range_eq ▸ mem_range_self i

theorem apply_cutPoint (i : ι) : f (cutPoint v n s i) = f v + 1 := by
  rw [cutPoint, map_add, map_smul, smul_eq_mul, h.apply_eq]

theorem cutPoint_mem (i : ι) : cutPoint v n s i ∈ segment ℝ v (n i) := by
  rw [segment_eq_image']
  exact ⟨s i, ⟨(h.pos i).le, h.le_one i⟩, rfl⟩

theorem cutPoint_mem_polytope (i : ι) : cutPoint v n s i ∈ P :=
  (h.neighbor_mem i).2.2.subset (h.cutPoint_mem i)

theorem linearIndependent_cutPoint : LinearIndependent ℝ fun i => cutPoint v n s i - v := by
  have h1 := h.linearIndependent.units_smul fun i => Units.mk0 (s i) (h.pos i).ne'
  convert h1 using 2 with i
  rw [cutPoint, add_sub_cancel_left]
  rfl

theorem affineIndependent_cutPoint : AffineIndependent ℝ (cutPoint v n s) := by
  rw [affineIndependent_iff]
  intro t w hw h0 i hi
  refine linearIndependent_iff'.1 h.linearIndependent_cutPoint t w ?_ i hi
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, h0, zero_smul, sub_zero]

theorem cutPoint_injective : Function.Injective (cutPoint v n s) :=
  h.affineIndependent_cutPoint.injective

theorem finite_index : Finite ι :=
  have : Finite (P.extremePoints ℝ) := h.isPolytope.extremePoints_finite
  Finite.of_injective (β := P.extremePoints ℝ)
    (fun i => ⟨n i, (h.neighbor_mem i).1⟩) fun i j hij => by
      by_contra hne
      have h1 : n i - v = n j - v := by rw [show n i = n j from congrArg Subtype.val hij]
      exact hne (h.linearIndependent.injective h1)

/-- The cutting points in the interior of the edges are not vertices of `P`. -/
theorem eq_one_of_cutPoint_mem (i : ι) (hi : cutPoint v n s i ∈ P.extremePoints ℝ) : s i = 1 := by
  by_contra hne
  have h1 : cutPoint v n s i ∈ openSegment ℝ v (n i) := by
    rw [openSegment_eq_image']
    exact ⟨s i, ⟨h.pos i, (h.le_one i).lt_of_ne hne⟩, rfl⟩
  have h2 := hi.2 h.mem_extremePoints.1 (h.neighbor_mem i).1.1 h1
  have h3 := h.apply_cutPoint i
  rw [← h2] at h3
  linarith

section Finite

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Coordinates with respect to the vertex `v` and the cutting points. -/
theorem exists_coordinates (hx : x ∈ P) : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
    x = v + ∑ i, w i • (cutPoint v n s i - v) ∧ f x = f v + ∑ i, w i := by
  have h1 := sub_mem_hull_neighbors h.isPolytope h.mem_extremePoints hx
  rw [← h.range_eq, ← range_comp] at h1
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
  have h2 : x = v + ∑ i, ((w i : ℝ) * (s i)⁻¹) • (cutPoint v n s i - v) := by
    rw [← sub_eq_iff_eq_add', ← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cutPoint, add_sub_cancel_left, smul_smul, inv_mul_cancel_right₀ (h.pos i).ne']
    rfl
  refine ⟨fun i => w i * (s i)⁻¹, fun i => mul_nonneg (w i).2 (inv_nonneg.2 (h.pos i).le), h2, ?_⟩
  conv_lhs => rw [h2]
  rw [map_add, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_sub, h.apply_cutPoint, add_sub_cancel_left, smul_eq_mul, mul_one]

/-- The points of `P` on the side of `v` lie in the simplex with the vertices `v` and `p i`. -/
theorem mem_convexHull_insert (hx : x ∈ P) (hxc : f x ≤ f v + 1) :
    x ∈ convexHull ℝ (insert v (range (cutPoint v n s))) := by
  obtain ⟨w, hw, h1, h2⟩ := h.exists_coordinates hx
  have h3 : ∑ i, w i ≤ 1 := by linarith
  have h4 : x = ∑ o : Option ι, (o.elim (1 - ∑ i, w i) w) • o.elim v (cutPoint v n s) := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [h1]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    module
  rw [h4]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ fun o _ => subset_convexHull ℝ _ ?_
  · rcases o with _ | i
    exacts [sub_nonneg.2 h3, hw i]
  · rw [Fintype.sum_option]
    simp
  · rcases o with _ | i
    exacts [Or.inl rfl, Or.inr (mem_range_self i)]

/-- **The section** of `P` by the hyperplane is the simplex with the vertices `p i`. -/
theorem level_eq : {x ∈ P | f x = f v + 1} = convexHull ℝ (range (cutPoint v n s)) := by
  refine Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ ?_)
  · obtain ⟨w, hw, h1, h2⟩ := h.exists_coordinates hx.1
    have h3 : ∑ i, w i = 1 := by linarith [hx.2]
    have h4 : x = ∑ i, w i • cutPoint v n s i := by
      rw [h1]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h3, one_smul]
      abel
    rw [h4]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) h3
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)
  · rintro _ ⟨i, rfl⟩
    exact ⟨h.cutPoint_mem_polytope i, h.apply_cutPoint i⟩
  · refine h.isPolytope.convex.inter (convex_singleton (f v + 1) |>.linear_preimage f)

/-- The vertices of `P` other than `v` lie on the other side of the hyperplane or are cutting
points. -/
theorem le_apply_of_mem_extremePoints (hx : x ∈ P.extremePoints ℝ) (hxv : x ≠ v) :
    f v + 1 ≤ f x ∧ (f x = f v + 1 → ∃ i, s i = 1 ∧ x = n i) := by
  by_cases hle : f x ≤ f v + 1
  · have h1 := h.mem_convexHull_insert hx.1 hle
    have hsub : convexHull ℝ (insert v (range (cutPoint v n s))) ⊆ P := by
      refine convexHull_min (insert_subset h.mem_extremePoints.1 ?_) h.isPolytope.convex
      rintro _ ⟨i, rfl⟩
      exact h.cutPoint_mem_polytope i
    rcases extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨h1, hx⟩) with h2 | ⟨i, rfl⟩
    · exact absurd h2 hxv
    · have hi := h.eq_one_of_cutPoint_mem i hx
      exact ⟨(h.apply_cutPoint i).ge, fun _ => ⟨i, hi, cutPoint_eq hi⟩⟩
  · push Not at hle
    exact ⟨hle.le, fun h' => absurd h' hle.ne'⟩

theorem isFace_level : IsFace (upperPart P f (f v + 1))
    (convexHull ℝ (range (cutPoint v n s))) := by
  have h1 := Polytopes.isFace_level P f (f v + 1)
  convert h1 using 1
  rw [← h.level_eq]
  ext z
  exact ⟨fun h => ⟨⟨h.1, h.2.ge⟩, h.2.le⟩, fun h => ⟨h.1.1, h.2.antisymm h.1.2⟩⟩

omit [FiniteDimensional ℝ E] in
theorem isSimplex_level : IsSimplex (convexHull ℝ (range (cutPoint v n s))) := by
  classical
  refine isSimplex_iff_exists.2 ⟨Finset.univ.image (cutPoint v n s), ?_, by simp⟩
  have h1 : ((Finset.univ.image (cutPoint v n s) : Finset E) : Set E) = range (cutPoint v n s) := by
    simp
  exact h.affineIndependent_cutPoint.range.mono h1.le

omit [FiniteDimensional ℝ E] in
theorem extremePoints_level :
    (convexHull ℝ (range (cutPoint v n s))).extremePoints ℝ = range (cutPoint v n s) := by
  refine extremePoints_convexHull_subset.antisymm ?_
  rintro _ ⟨i, rfl⟩
  by_contra hi
  refine h.affineIndependent_cutPoint.notMem_affineSpan_sdiff i univ ?_
  have h1 := h.isSimplex_level.isPolytope.convexHull_extremePoints
  have h2 : cutPoint v n s i ∈ convexHull ℝ (range (cutPoint v n s)) :=
    subset_convexHull ℝ _ (mem_range_self i)
  rw [h1] at h2
  refine convexHull_subset_affineSpan _ (convexHull_mono (fun x hx => ?_) h2)
  obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx
  exact mem_image_of_mem _ ⟨mem_univ j, fun hj => hi (mem_singleton_iff.1 hj ▸ hx)⟩

/-- **The vertices of the remaining part** are the vertices of `P` other than `v` and the cutting
points. -/
theorem extremePoints_upperPart : (upperPart P f (f v + 1)).extremePoints ℝ =
    P.extremePoints ℝ \ {v} ∪ range (cutPoint v n s) := by
  have hP := h.isPolytope
  ext x
  constructor
  · intro hx
    by_cases hxc : f x = f v + 1
    · right
      rw [← h.extremePoints_level, mem_extremePoints_face h.isFace_level, ← h.level_eq]
      exact ⟨hx, hx.1.1, hxc⟩
    · left
      have hxc' : f v + 1 < f x := hx.1.2.lt_of_ne' hxc
      obtain ⟨F, hF, hFx⟩ := exists_isFace_of_isFace_upperPart hP.convex
        ((isFace_singleton_iff (isPolytope_upperPart hP f _)).2 hx) (mem_singleton x) hxc'
      have hxF : x ∈ F := (hFx ▸ mem_singleton x : x ∈ F ∩ _).1
      have h1 := affineDim_inter_halfspace (hP.of_isFace hF).convex hxF hxc'
      rw [← hFx, affineDim_singleton] at h1
      have h2 : F = {x} :=
        (affineDim_eq_zero_iff_subsingleton.1 h1.symm).eq_singleton_of_mem hxF
      refine ⟨(isFace_singleton_iff hP).1 (h2 ▸ hF), ?_⟩
      rintro rfl
      linarith
  · rintro (⟨hx, hxv⟩ | hx)
    · exact inter_extremePoints_subset_extremePoints_of_subset inter_subset_left
        ⟨⟨hx.1, (h.le_apply_of_mem_extremePoints hx hxv).1⟩, hx⟩
    · rw [← h.extremePoints_level] at hx
      exact ((mem_extremePoints_face h.isFace_level).1 hx).1

/-- Any two of the cutting points are joined by an edge of the remaining part. -/
theorem isFace_segment_cutPoint (i j : ι) :
    IsFace (upperPart P f (f v + 1)) (segment ℝ (cutPoint v n s i) (cutPoint v n s j)) := by
  rw [← convexHull_pair]
  refine h.isFace_level.trans (isPolytope_upperPart h.isPolytope f _)
    (h.isSimplex_level.isFace_convexHull ?_)
  rw [h.extremePoints_level]
  rintro _ (rfl | rfl)
  exacts [mem_range_self i, mem_range_self j]

/-- **The edges of the remaining part.** Let `x` be a vertex of `P` with `f x > f v + 1`, and let
`y` be a vertex of the remaining part. The segment from `x` to `y` is an edge of the remaining part
if and only if it is an edge of `P`, or `x` is a neighbour `n i` of `v` and `y` is the cutting point
on the edge from `v` to `n i`. -/
theorem isFace_segment_iff (hxc : f v + 1 < f x) (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ (upperPart P f (f v + 1)).extremePoints ℝ) (hxy : x ≠ y) :
    IsFace (upperPart P f (f v + 1)) (segment ℝ x y) ↔
      (y ∈ P.extremePoints ℝ ∧ IsFace P (segment ℝ x y)) ∨
        ∃ i, x = n i ∧ y = cutPoint v n s i := by
  have hP := h.isPolytope
  constructor
  · intro hS
    obtain ⟨F, hF, hFS⟩ := exists_isFace_of_isFace_upperPart hP.convex hS
      (left_mem_segment ℝ x y) hxc
    have hFp := hP.of_isFace hF
    have hxF : x ∈ F := (hFS ▸ left_mem_segment ℝ x y : x ∈ F ∩ _).1
    have h1 := affineDim_inter_halfspace hFp.convex hxF hxc
    rw [← hFS, affineDim_segment hxy] at h1
    obtain ⟨a, b, hab, hFab⟩ := exists_eq_segment_of_affineDim_eq_one hFp h1.symm
    -- the other end `z` of the edge `F`
    obtain ⟨z, hxz, hFz⟩ : ∃ z, x ≠ z ∧ F = segment ℝ x z := by
      have h2 := (mem_extremePoints_face hF).2 ⟨hx, hxF⟩
      rw [hFab, extremePoints_segment_eq] at h2
      rcases h2 with rfl | rfl
      · exact ⟨b, hab, hFab⟩
      · exact ⟨a, hab.symm, by rw [hFab, segment_symm]⟩
    have hz : z ∈ P.extremePoints ℝ := by
      refine ((mem_extremePoints_face hF).1 ?_).1
      rw [hFz, extremePoints_segment_eq]
      exact Or.inr rfl
    -- a vertex of the remaining part in `F` is an end of the edge
    have key {z' : E} (h3 : z' ∈ (upperPart P f (f v + 1)).extremePoints ℝ) (h4 : z' ∈ F)
        (h5 : z' ≠ x) : z' = y := by
      have h6 := (mem_extremePoints_face hS).2 ⟨h3, by rw [hFS]; exact ⟨h4, h3.1.2⟩⟩
      rw [extremePoints_segment_eq] at h6
      exact h6.resolve_left h5
    by_cases hzv : z = v
    · right
      subst hzv
      have hxn : x ∈ neighbors P z := ⟨hx, hxz, by rw [segment_symm, ← hFz]; exact hF⟩
      rw [← h.range_eq] at hxn
      obtain ⟨i, rfl⟩ := hxn
      refine ⟨i, rfl, (key ?_ ?_ ?_).symm⟩
      · rw [h.extremePoints_upperPart]
        exact Or.inr (mem_range_self i)
      · rw [hFz, segment_symm]
        exact h.cutPoint_mem i
      · intro h'
        rw [← h', h.apply_cutPoint] at hxc
        exact lt_irrefl _ hxc
    · left
      have hzy : z = y := by
        refine key ?_ (by rw [hFz]; exact right_mem_segment ℝ x z) hxz.symm
        rw [h.extremePoints_upperPart]
        exact Or.inl ⟨hz, hzv⟩
      subst hzy
      exact ⟨hz, hFz ▸ hF⟩
  · rintro (⟨hyP, hS⟩ | ⟨i, rfl, rfl⟩)
    · have h1 := isFace_inter_upperPart (f := f) (c := f v + 1) hS
      have h2 : segment ℝ x y ⊆ {x | f v + 1 ≤ f x} :=
        ((convex_Ici (f v + 1)).linear_preimage f).segment_subset hxc.le hy.1.2
      rwa [inter_eq_left.2 h2] at h1
    · have h1 := isFace_inter_upperPart (f := f) (c := f v + 1) (h.neighbor_mem i).2.2
      convert h1 using 1
      have hi := h.apply_eq i
      have hs := h.pos i
      have hval (t : ℝ) : f (v + t • (n i - v)) = f v + t * f (n i - v) := by
        rw [map_add, map_smul, smul_eq_mul]
      rw [segment_symm, segment_eq_image' ℝ v (n i), segment_eq_image' ℝ (cutPoint v n s i)]
      have hd : 0 < f (n i - v) := by
        by_contra! hcon
        linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hcon]
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h4 : cutPoint v n s i + t • (n i - cutPoint v n s i) =
            v + (s i + t * (1 - s i)) • (n i - v) := by
          rw [cutPoint]
          module
        have h5 : 0 ≤ t * (1 - s i) := mul_nonneg ht.1 (sub_nonneg.2 (h.le_one i))
        have h6 : t * (1 - s i) ≤ 1 - s i :=
          mul_le_of_le_one_left (sub_nonneg.2 (h.le_one i)) ht.2
        refine ⟨⟨_, ⟨by linarith, by linarith⟩, h4.symm⟩, ?_⟩
        rw [mem_ofPred_eq]
        beta_reduce
        rw [h4, hval, add_mul, hi]
        linarith [mul_nonneg h5 hd.le]
      · rintro ⟨⟨t, ht, rfl⟩, hz⟩
        rw [mem_ofPred_eq, hval, ← hi] at hz
        have h4 : s i ≤ t := le_of_mul_le_mul_right (by linarith) hd
        rcases (h.le_one i).eq_or_lt with h5 | h5
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          have h6 : t = 1 := le_antisymm ht.2 (h5 ▸ h4)
          beta_reduce
          rw [cutPoint, h5, h6, zero_smul, add_zero]
        · have h6 := sub_pos.2 h5
          refine ⟨(t - s i) / (1 - s i), ⟨div_nonneg (by linarith) h6.le,
            (div_le_one h6).2 (by linarith [ht.2])⟩, ?_⟩
          have h7 : t = s i + (t - s i) / (1 - s i) * (1 - s i) := by
            rw [div_mul_cancel₀ _ h6.ne']
            ring
          conv_rhs => rw [h7]
          rw [cutPoint]
          module

end Finite

end IsVertexCut

end TopComb.Polytopes
