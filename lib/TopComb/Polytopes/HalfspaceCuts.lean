module

public import TopComb.Polytopes.UpFaces
public import TopComb.Polytopes.AffineSections
public import TopComb.Polytopes.Facets
public import TopComb.CW.ConeChains

/-!
# Faces of a polytope that is cut by a half-space

Let `P` be a polytope, `f` a linear functional and `c` a number. The set `upperPart P f c` is the
part of `P` where `f ≥ c`. Its faces that contain a point with `f > c` correspond to the faces of
`P` with such a point.

* `TopComb.Polytopes.affineSpan_inter_halfspace`, `TopComb.Polytopes.affineDim_inter_halfspace`: a
  convex set with a point where `f > c` has the same affine hull as its part where `f ≥ c`.
* `TopComb.Polytopes.exists_isFace_of_isFace_upperPart`: every face of `upperPart P f c` with a
  point where `f > c` is the intersection of a face of `P` with the half-space.
* `TopComb.Polytopes.affineDim_level_add_one`: a hyperplane that properly separates two points of a
  polytope `P` meets `P` in a set of dimension `dim P - 1`.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G : Set E}
  {f : E →ₗ[ℝ] ℝ} {c : ℝ} {x y z : E}

/-- If `f y > c`, then the points of the segment from `y` to `z` near `y` satisfy `f ≥ c`. -/
theorem exists_lineMap_mem_halfspace (hy : c < f y) (z : E) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ c < f (AffineMap.lineMap y z t) := by
  have h (t : ℝ) : f (AffineMap.lineMap y z t) = f y + t * (f z - f y) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul,
      add_comm]
  simp only [h]
  have hc : ContinuousAt (fun t : ℝ => f y + t * (f z - f y)) 0 := by fun_prop
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := (((hc.eventually (lt_mem_nhds (by simpa using hy))).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos) |>.and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht1.2, ht⟩

/-- A convex set with a point where `f > c` has the same affine hull as its part where `f ≥ c`. -/
theorem affineSpan_inter_halfspace (hF : Convex ℝ F) (hy : y ∈ F) (hyc : c < f y) :
    affineSpan ℝ (F ∩ {x | c ≤ f x}) = affineSpan ℝ F := by
  refine le_antisymm (affineSpan_mono ℝ inter_subset_left) (affineSpan_le.2 fun z hz => ?_)
  obtain ⟨t, ht0, ht1, ht⟩ := exists_lineMap_mem_halfspace hyc z
  have h1 : AffineMap.lineMap y z t ∈ affineSpan ℝ (F ∩ {x | c ≤ f x}) :=
    subset_affineSpan ℝ _ ⟨hF.lineMap_mem hy hz ⟨ht0.le, ht1.le⟩, ht.le⟩
  have h2 : y ∈ affineSpan ℝ (F ∩ {x | c ≤ f x}) := subset_affineSpan ℝ _ ⟨hy, hyc.le⟩
  have h3 := AffineMap.lineMap_mem t⁻¹ h2 h1
  rwa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht0.ne', AffineMap.lineMap_apply_one] at h3

/-- A convex set with a point where `f > c` has the same dimension as its part where `f ≥ c`. -/
theorem affineDim_inter_halfspace (hF : Convex ℝ F) (hy : y ∈ F) (hyc : c < f y) :
    affineDim (F ∩ {x | c ≤ f x}) = affineDim F := by
  rw [affineDim_eq_finrank_direction_affineSpan, affineSpan_inter_halfspace hF hy hyc,
    ← affineDim_eq_finrank_direction_affineSpan]

/-- **The faces of a polytope that is cut by a half-space.** Every face of the part of the convex
set `P` where `f ≥ c` that has a point with `f > c` is the part of a face of `P`. -/
theorem exists_isFace_of_isFace_upperPart (hP : Convex ℝ P) (hG : IsFace (upperPart P f c) G)
    (hy : y ∈ G) (hyc : c < f y) : ∃ F, IsFace P F ∧ G = F ∩ {x | c ≤ f x} := by
  obtain ⟨l, hl⟩ := hG ⟨y, hy⟩
  have hy' := hy
  rw [hl] at hy'
  -- the maximum of `l` on `P` is attained at `y`
  have hmax : ∀ z ∈ P, l z ≤ l y := by
    intro z hz
    obtain ⟨t, ht0, ht1, ht⟩ := exists_lineMap_mem_halfspace hyc z
    have h1 := hy'.2 _ ⟨hP.lineMap_mem hy'.1.1 hz ⟨ht0.le, ht1.le⟩, ht.le⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
      smul_eq_mul] at h1
    by_contra! h
    have := mul_pos ht0 (sub_pos.2 h)
    linarith
  refine ⟨{x ∈ P | ∀ z ∈ P, l z ≤ l x}, fun _ => ⟨l, rfl⟩, ?_⟩
  rw [hl]
  ext x
  exact ⟨fun hx => ⟨⟨hx.1.1, fun z hz => (hmax z hz).trans (hx.2 y hy'.1)⟩, hx.1.2⟩,
    fun hx => ⟨⟨hx.1.1, hx.2⟩, fun z hz => hx.1.2 z hz.1⟩⟩

variable [FiniteDimensional ℝ E]

/-- **The dimension of a hyperplane section.** If the hyperplane `f = c` properly separates two
points of the polytope `P`, then it meets `P` in a set of dimension `dim P - 1`. -/
theorem affineDim_level_add_one (hP : IsPolytope P) (hx : x ∈ P) (hxc : f x < c) (hy : y ∈ P)
    (hyc : c < f y) : affineDim {z ∈ P | f z = c} + 1 = affineDim P := by
  -- a relative interior point `q` of `P` with `f q = c`
  obtain ⟨p, hp⟩ := (nonempty_of_mem hx).intrinsicInterior hP.convex
  have hpP := intrinsicInterior_subset hp
  have key : ∃ q ∈ intrinsicInterior ℝ P, f q = c := by
    have hcomb {a b : E} (ha : a ∈ P) (hb : b ∈ intrinsicInterior ℝ P) {t : ℝ} (h0 : 0 ≤ t)
        (h1 : t < 1) : AffineMap.lineMap b a t ∈ intrinsicInterior ℝ P := by
      rcases h0.eq_or_lt with rfl | h0
      · rwa [AffineMap.lineMap_apply_zero]
      · exact mem_intrinsicInterior_of_mem_openSegment hP.convex hb ha
          (lineMap_mem_openSegment h0 h1)
    have hval (a b : E) (t : ℝ) : f (AffineMap.lineMap b a t) = f b + t * (f a - f b) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
        smul_eq_mul, add_comm]
    rcases lt_trichotomy (f p) c with h | h | h
    · have hd : 0 < f y - f p := by linarith
      refine ⟨AffineMap.lineMap p y ((c - f p) / (f y - f p)), hcomb hy hp
        (div_nonneg (by linarith) hd.le) ((div_lt_one hd).2 (by linarith)), ?_⟩
      rw [hval, div_mul_cancel₀ _ hd.ne']
      ring
    · exact ⟨p, hp, h⟩
    · have hd : f x - f p < 0 := by linarith
      refine ⟨AffineMap.lineMap p x ((c - f p) / (f x - f p)), hcomb hx hp
        (div_nonneg_of_nonpos (by linarith) hd.le) ((div_lt_one_of_neg hd).2 (by linarith)), ?_⟩
      rw [hval, div_mul_cancel₀ _ hd.ne]
      ring
  obtain ⟨q, hq, hqc⟩ := key
  let A : AffineSubspace ℝ E := AffineSubspace.mk' q (LinearMap.ker f)
  have hA (z : E) : z ∈ A ↔ f z = c := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hqc, sub_eq_zero]
  have hset : {z ∈ P | f z = c} = P ∩ A := by
    ext z
    exact and_congr_right fun _ => (hA z).symm
  have hqA : q ∈ A := (hA q).2 hqc
  rw [hset, affineDim_eq_finrank_direction_affineSpan,
    affineSpan_inter_affineSubspace ⟨q, hq, hqA⟩,
    AffineSubspace.direction_inf_of_mem (subset_affineSpan ℝ P (intrinsicInterior_subset hq)) hqA,
    AffineSubspace.direction_mk', direction_affineSpan,
    CW.ConeChains.finrank_inf_ker_add_one _ f ⟨y - x, vsub_mem_vectorSpan ℝ hy hx, ?_⟩,
    affineDim_def]
  rw [map_sub]
  exact (sub_pos.2 (hxc.trans hyc)).ne'

end TopComb.Polytopes
