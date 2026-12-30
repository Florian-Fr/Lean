module

public import TopComb.Polytope.Surjective
public import TopComb.PolytopeSections.FacetNormals

/-!
# The combinatorial type of the projections of a polytope

Let `P` be a polytope in a Euclidean space and `u` a unit vector. The orthogonal projection to the
hyperplane `uᗮ` is `π_u x = x - ⟪u, x⟫ u`. A set is a face of `π_u(P)` if and only if it is the
image of a face of `P` on which a linear functional orthogonal to `u` is maximal. If `P` has
interior points, these faces of `P` depend only on the signs of the numbers `⟪n, u⟫` for the outer
normal vectors `n` of the facets of `P`.

* `TopComb.PolytopeSections.hyperplaneProj`: the projection `π_u`.
* `TopComb.PolytopeSections.IsFaceAlong`: a face on which a functional orthogonal to `u` is maximal.
* `TopComb.PolytopeSections.projectionOrderIso`: the face lattice of `π_u(P)`.
* `TopComb.PolytopeSections.isFaceAlong_iff`: the criterion in terms of the normal vectors of the
  facets that contain the face.
* `TopComb.PolytopeSections.SameFacetSigns.projectionOrderIso`: **directions in the same cell give
  projections with isomorphic face lattices**.
* `TopComb.PolytopeSections.extremePoints_hyperplaneProj_image`,
  `TopComb.PolytopeSections.SameFacetSigns.hyperplaneProj_mem_extremePoints_iff`: the vertices of
  `π_u(P)` are the images of a set of vertices of `P` that depends only on the cell of `u`.
* `TopComb.PolytopeSections.exists_vertices_projection`: **the statement for the chambers of the
  central arrangement of the polar polytope**.

The directions may be orthogonal to normal vectors of facets.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Lemma 2.17.
-/

@[expose] public section

open Set Convex TopComb.Polytopes InnerProductSpace
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P F G : Set E} {n u u' v x : E}

/-! ### The projection to a hyperplane -/

/-- The map `π_u x = x - ⟪u, x⟫ u`. For a unit vector `u` it is the orthogonal projection to the
hyperplane `uᗮ`. -/
noncomputable def hyperplaneProj (u : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (innerₗ E u).smulRight u

theorem hyperplaneProj_apply (u x : E) : hyperplaneProj u x = x - ⟪u, x⟫ • u := rfl

@[simp]
theorem hyperplaneProj_neg (u : E) : hyperplaneProj (-u) = hyperplaneProj u := by
  ext x
  simp [hyperplaneProj_apply]

theorem inner_hyperplaneProj (hu : ‖u‖ = 1) (x : E) : ⟪u, hyperplaneProj u x⟫ = 0 := by
  rw [hyperplaneProj_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem hyperplaneProj_self (hu : ‖u‖ = 1) : hyperplaneProj u u = 0 := by
  rw [hyperplaneProj_apply, real_inner_self_eq_norm_sq, hu]
  simp

theorem hyperplaneProj_of_inner_eq_zero (h : ⟪u, x⟫ = 0) : hyperplaneProj u x = x := by
  rw [hyperplaneProj_apply, h, zero_smul, sub_zero]

/-- For a unit vector `u` the map `hyperplaneProj u` is the orthogonal projection to `uᗮ`. -/
theorem hyperplaneProj_eq_starProjection (hu : ‖u‖ = 1) (x : E) :
    hyperplaneProj u x = (ℝ ∙ u)ᗮ.starProjection x := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hu,
    hyperplaneProj_apply]

/-- A functional orthogonal to `u` has the same values at `x` and `π_u x`. -/
theorem inner_hyperplaneProj_of_inner_eq_zero (h : ⟪n, u⟫ = 0) (x : E) :
    ⟪n, hyperplaneProj u x⟫ = ⟪n, x⟫ := by
  rw [hyperplaneProj_apply, inner_sub_right, real_inner_smul_right, h, mul_zero, sub_zero]

/-! ### The faces of a projection -/

/-- The set `G` is empty, or it is the set of the points of `P` at which a linear functional
orthogonal to `u` is maximal. -/
def IsFaceAlong (P : Set E) (u : E) (G : Set E) : Prop :=
  G = ∅ ∨ ∃ m : E, ⟪m, u⟫ = 0 ∧ G = {x ∈ P | ∀ z ∈ P, ⟪m, z⟫ ≤ ⟪m, x⟫}

theorem IsFaceAlong.isFace (h : IsFaceAlong P u G) : IsFace P G := by
  rcases h with rfl | ⟨m, -, rfl⟩
  · exact isFace_empty P
  · exact fun _ => ⟨innerSL ℝ m, by simp⟩

@[simp]
theorem isFaceAlong_neg : IsFaceAlong P (-u) G ↔ IsFaceAlong P u G := by
  simp [IsFaceAlong]

/-- A face along `u` is the set of all points of `P` with the same images under the projection. -/
theorem IsFaceAlong.inter_preimage_image (h : IsFaceAlong P u G) :
    P ∩ hyperplaneProj u ⁻¹' (hyperplaneProj u '' G) = G := by
  refine Subset.antisymm ?_ fun x hx => ⟨h.isFace.subset hx, mem_image_of_mem _ hx⟩
  rintro x ⟨hxP, y, hy, hyx⟩
  rcases h with rfl | ⟨m, hm, rfl⟩
  · exact hy.elim
  · refine ⟨hxP, fun z hz => (hy.2 z hz).trans_eq ?_⟩
    rw [← inner_hyperplaneProj_of_inner_eq_zero hm, hyx, inner_hyperplaneProj_of_inner_eq_zero hm]

/-- The projection maps faces along `u` to faces. -/
theorem IsFaceAlong.isFace_image (h : IsFaceAlong P u G) :
    IsFace (hyperplaneProj u '' P) (hyperplaneProj u '' G) := by
  rcases h with rfl | ⟨m, hm, rfl⟩
  · rw [image_empty]
    exact isFace_empty _
  · refine fun _ => ⟨innerSL ℝ m, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem _ hx.1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simpa only [innerSL_apply_apply, inner_hyperplaneProj_of_inner_eq_zero hm] using hx.2 z hz
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      refine ⟨x, ⟨hx, fun z hz => ?_⟩, rfl⟩
      simpa only [innerSL_apply_apply, inner_hyperplaneProj_of_inner_eq_zero hm] using
        h _ (mem_image_of_mem _ hz)

variable [FiniteDimensional ℝ E]

/-- The preimage of a face of the projection is a face along `u`. -/
theorem isFaceAlong_preimage (hu : ‖u‖ = 1) (hF : IsFace (hyperplaneProj u '' P) F) :
    IsFaceAlong P u (P ∩ hyperplaneProj u ⁻¹' F) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [IsFaceAlong]
  obtain ⟨l, rfl⟩ := hF hne
  -- the functional is replaced by its component orthogonal to `u`
  let m := (toDual ℝ E).symm l
  have hm (x : E) : ⟪hyperplaneProj u m, x⟫ = l (hyperplaneProj u x) := by
    have h1 : l (hyperplaneProj u x) = ⟪m, hyperplaneProj u x⟫ := by simp [m]
    rw [h1, hyperplaneProj_apply, hyperplaneProj_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm m u, mul_comm]
  refine Or.inr ⟨hyperplaneProj u m, by rw [hm, hyperplaneProj_self hu, map_zero], ?_⟩
  ext x
  simp only [hm, mem_inter_iff, mem_preimage, mem_ofPred_eq, forall_mem_image]
  exact and_congr_right fun hx => and_iff_right (mem_image_of_mem _ hx)

/-- **The face lattice of a projection** is isomorphic to the ordered set of the faces of `P` along
`u`. The isomorphism maps `G` to `π_u(G)`. -/
noncomputable def projectionOrderIso (P : Set E) (hu : ‖u‖ = 1) :
    {G : FaceLattice P // IsFaceAlong P u G.1} ≃o FaceLattice (hyperplaneProj u '' P) where
  toFun G := ⟨hyperplaneProj u '' G.1.1, G.2.isFace_image⟩
  invFun F := ⟨⟨P ∩ hyperplaneProj u ⁻¹' F.1, (isFaceAlong_preimage hu F.2).isFace⟩,
    isFaceAlong_preimage hu F.2⟩
  left_inv G := Subtype.ext (Subtype.ext G.2.inter_preimage_image)
  right_inv F := Subtype.ext <| by
    change hyperplaneProj u '' (P ∩ hyperplaneProj u ⁻¹' F.1) = F.1
    rw [image_inter_preimage, inter_eq_right]
    exact F.2.subset
  map_rel_iff' {G G'} := by
    refine ⟨fun h => ?_, fun h => image_mono h⟩
    have h1 : G.1.1 ⊆ G'.1.1 := by
      rw [← G.2.inter_preimage_image, ← G'.2.inter_preimage_image]
      exact inter_subset_inter_right _ (preimage_mono h)
    exact h1

@[simp]
theorem coe_projectionOrderIso (hu : ‖u‖ = 1) (G : {G : FaceLattice P // IsFaceAlong P u G.1}) :
    (projectionOrderIso P hu G).1 = hyperplaneProj u '' G.1.1 := rfl

/-! ### The faces along `u` and the normal vectors of the facets -/

/-- If `⟪n, u⟫ ≤ 0` for the normal vectors `n` of all facets that contain a nonempty face `G` along
`u`, then all these numbers are zero: a point in the relative interior of `G` can be moved in the
direction `u` inside of `P`, and it stays in `G`. -/
private theorem inner_eq_zero_of_forall_le (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (h : IsFaceAlong P u G) (hne : G.Nonempty)
    (hle : ∀ F n, IsFacetNormal P F n → G ⊆ F → ⟪n, u⟫ ≤ 0) (hn : IsFacetNormal P F n)
    (hGF : G ⊆ F) : ⟪n, u⟫ = 0 := by
  obtain ⟨a, c, ha, hF, hPa⟩ := exists_facetNormals hP hint
  have hGP := h.isFace.subset
  obtain ⟨x, hx⟩ := hne.intrinsicInterior (hP.of_isFace h.isFace).convex
  have hxG := intrinsicInterior_subset hx
  have hxP := hGP hxG
  have hfin : Finite {F // IsFacet P F} := finite_facets hP
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∀ F, ⟪a F, x + t • u⟫ ≤ c F := by
    refine Filter.eventually_all.2 fun F => ?_
    have h1 : ⟪a F, x⟫ ≤ c F := by
      rw [hPa] at hxP
      exact hxP F
    by_cases hGF' : G ⊆ F.1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      rw [inner_add_right, real_inner_smul_right]
      nlinarith [hle F.1 (a F) (ha F) hGF']
    · have h2 : ⟪a F, x⟫ < c F := by
        refine h1.lt_of_ne fun h3 => hGF' ?_
        refine Polytope.subset_of_isFace_of_mem_intrinsicInterior F.2.1 hGP ?_ hx
        rw [hF F]
        exact ⟨hxP, h3⟩
      have h3 : Continuous fun t : ℝ => ⟪a F, x + t • u⟫ := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_smul, add_zero] at h4
      exact (h4.eventually_lt_const h2).mono fun t ht => ht.le
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have hyP : x + t • u ∈ P := by
    rw [hPa]
    exact ht
  have hyG : x + t • u ∈ G := by
    rcases h with rfl | ⟨m, hm, rfl⟩
    · exact hxG.elim
    · refine ⟨hyP, fun z hz => ?_⟩
      rw [inner_add_right, real_inner_smul_right, hm, mul_zero, add_zero]
      exact hxG.2 z hz
  obtain ⟨b, hb, -⟩ := hn.exists_eq
  have h1 := hGF hxG
  have h2 := hGF hyG
  rw [hb] at h1 h2
  have h3 := h2.2
  rw [inner_add_right, h1.2, real_inner_smul_right, add_eq_left] at h3
  exact (mul_eq_zero.1 h3).resolve_left ht0.ne'

/-- **The faces of a projection and the normal vectors of the facets.** Let `P` be a polytope with
interior points and `G` a nonempty face. A linear functional orthogonal to `u` has `G` as its set of
maximal points if and only if `⟪n, u⟫ = 0` for the outer normal vectors `n` of all facets that
contain `G`, or there are facets that contain `G` with `⟪n, u⟫ > 0` and with `⟪n, u⟫ < 0`. -/
theorem isFaceAlong_iff (hP : IsPolytope P) (hint : (interior P).Nonempty) (hG : IsFace P G)
    (hne : G.Nonempty) : IsFaceAlong P u G ↔
      (∀ F n, IsFacetNormal P F n → G ⊆ F → ⟪n, u⟫ = 0) ∨
        (∃ F n, IsFacetNormal P F n ∧ G ⊆ F ∧ 0 < ⟪n, u⟫) ∧
          ∃ F n, IsFacetNormal P F n ∧ G ⊆ F ∧ ⟪n, u⟫ < 0 := by
  constructor
  · intro h
    by_contra! hcon
    obtain ⟨⟨F, n, hn, hGF, hn0⟩, h2⟩ := hcon
    by_cases h3 : ∃ F n, IsFacetNormal P F n ∧ G ⊆ F ∧ 0 < ⟪n, u⟫
    · refine hn0 (neg_eq_zero.1 ?_)
      rw [← inner_neg_right]
      refine inner_eq_zero_of_forall_le hP hint (isFaceAlong_neg.2 h) hne (fun F n hn hGF => ?_)
        hn hGF
      rw [inner_neg_right, neg_nonpos]
      exact h2 h3 F n hn hGF
    · push Not at h3
      exact hn0 (inner_eq_zero_of_forall_le hP hint h hne h3 hn hGF)
  · intro h
    classical
    obtain ⟨a, c, ha, hF, hPa⟩ := exists_facetNormals hP hint
    have hfin : Finite {F // IsFacet P F} := finite_facets hP
    have := Fintype.ofFinite {F // IsFacet P F}
    let S : Finset {F // IsFacet P F} := {F | G ⊆ F.1}
    have hS (F) : F ∈ S ↔ G ⊆ F.1 := by simp [S]
    set T := ∑ F ∈ S, ⟪a F, u⟫ with hT
    -- a multiple of one normal vector that cancels the sum
    obtain ⟨m, b, hm, hmle, hmG⟩ : ∃ (m : E) (b : ℝ), ⟪m, u⟫ = -T ∧ (∀ x ∈ P, ⟪m, x⟫ ≤ b) ∧
        ∀ x ∈ G, ⟪m, x⟫ = b := by
      have key {F : Set E} {n : E} (hn : IsFacetNormal P F n) (hGF : G ⊆ F) (h0 : ⟪n, u⟫ ≠ 0)
          (hs : 0 ≤ -T / ⟪n, u⟫) : ∃ (m : E) (b : ℝ), ⟪m, u⟫ = -T ∧ (∀ x ∈ P, ⟪m, x⟫ ≤ b) ∧
            ∀ x ∈ G, ⟪m, x⟫ = b := by
        obtain ⟨b, hb, hle⟩ := hn.exists_eq
        refine ⟨(-T / ⟪n, u⟫) • n, -T / ⟪n, u⟫ * b, ?_, fun x hx => ?_, fun x hx => ?_⟩
        · rw [real_inner_smul_left, div_mul_cancel₀ _ h0]
        · rw [real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (hle x hx) hs
        · have h1 := hGF hx
          rw [hb] at h1
          rw [real_inner_smul_left, h1.2]
      rcases h with h | ⟨⟨F₁, n₁, hn₁, hG₁, h₁⟩, F₂, n₂, hn₂, hG₂, h₂⟩
      · refine ⟨0, 0, ?_, by simp, by simp⟩
        rw [inner_zero_left, hT, Finset.sum_eq_zero fun F hF' => h F.1 (a F) (ha F) ((hS F).1 hF'),
          neg_zero]
      · rcases le_total 0 T with h3 | h3
        · exact key hn₂ hG₂ h₂.ne (div_nonneg_of_nonpos (neg_nonpos.2 h3) h₂.le)
        · exact key hn₁ hG₁ h₁.ne' (div_nonneg (neg_nonneg.2 h3) h₁.le)
    refine Or.inr ⟨∑ F ∈ S, a F + m, ?_, ?_⟩
    · rw [inner_add_left, sum_inner, hm, ← hT, add_neg_cancel]
    have hval (x : E) : ⟪∑ F ∈ S, a F + m, x⟫ = ∑ F ∈ S, ⟪a F, x⟫ + ⟪m, x⟫ := by
      rw [inner_add_left, sum_inner]
    have hle {x : E} (hx : x ∈ P) (F) : ⟪a F, x⟫ ≤ c F := by
      rw [hPa] at hx
      exact hx F
    have hGval {x : E} (hx : x ∈ G) : ⟪∑ F ∈ S, a F + m, x⟫ = ∑ F ∈ S, c F + b := by
      rw [hval, hmG x hx]
      congr 1
      refine Finset.sum_congr rfl fun F hF' => ?_
      have h1 := (hS F).1 hF' hx
      rw [hF F] at h1
      exact h1.2
    have hPval {x : E} (hx : x ∈ P) : ⟪∑ F ∈ S, a F + m, x⟫ ≤ ∑ F ∈ S, c F + b := by
      rw [hval]
      exact add_le_add (Finset.sum_le_sum fun F _ => hle hx F) (hmle x hx)
    ext x
    refine ⟨fun hx => ⟨hG.subset hx, fun z hz => (hPval hz).trans_eq (hGval hx).symm⟩, ?_⟩
    rintro ⟨hxP, hx⟩
    obtain ⟨y, hy⟩ := hne
    have h1 := hx y (hG.subset hy)
    rw [hGval hy, hval] at h1
    have h2 : ∑ F ∈ S, ⟪a F, x⟫ = ∑ F ∈ S, c F :=
      le_antisymm (Finset.sum_le_sum fun F _ => hle hxP F) (by linarith [hmle x hxP])
    have h3 := (Finset.sum_eq_sum_iff_of_le fun F _ => hle hxP F).1 h2
    rw [eq_inter_facets_of_nonempty hP hG ⟨y, hy⟩]
    refine ⟨hxP, fun H hH => ?_⟩
    have h4 := h3 ⟨H, hH.1⟩ ((hS _).2 hH.2)
    have h5 : x ∈ (⟨H, hH.1⟩ : {F // IsFacet P F}).1 := by
      rw [hF]
      exact ⟨hxP, h4⟩
    exact h5

/-- The faces along `u` depend only on the cell of `u`. -/
theorem SameFacetSigns.isFaceAlong_iff (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (h : SameFacetSigns P u u') : IsFaceAlong P u G ↔ IsFaceAlong P u' G := by
  have key {u u' : E} (h : SameFacetSigns P u u') (hG : IsFaceAlong P u G) :
      IsFaceAlong P u' G := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    have hf := hG.isFace
    rw [PolytopeSections.isFaceAlong_iff hP hint hf hne] at hG ⊢
    refine hG.imp (fun h1 F n hn hGF => (h.eq_zero_iff hn).2 (h1 F n hn hGF)) ?_
    rintro ⟨⟨F₁, n₁, hn₁, hG₁, h₁⟩, F₂, n₂, hn₂, hG₂, h₂⟩
    exact ⟨⟨F₁, n₁, hn₁, hG₁, (h.pos_iff hn₁).2 h₁⟩, F₂, n₂, hn₂, hG₂, (h.neg_iff hn₂).2 h₂⟩
  exact ⟨key h, key h.symm⟩

/-- **The face lattice of a projection depends only on the cell of the direction** (compare Lemma
2.17 of arXiv:2304.14239): let `P` be a polytope with interior points, and let `u` and `u'` be unit
vectors such that `⟪n, u⟫` and `⟪n, u'⟫` have the same sign for each outer normal vector `n` of a
facet of `P`. Then the face lattices of `π_u(P)` and `π_{u'}(P)` are isomorphic. The isomorphism
maps `π_u(G)` to `π_{u'}(G)` for each face `G` of `P` along `u`, see
`SameFacetSigns.coe_projectionOrderIso`. -/
noncomputable def SameFacetSigns.projectionOrderIso (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (h : SameFacetSigns P u u') (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    FaceLattice (hyperplaneProj u '' P) ≃o FaceLattice (hyperplaneProj u' '' P) :=
  let e : {G : FaceLattice P // IsFaceAlong P u G.1} ≃o
      {G : FaceLattice P // IsFaceAlong P u' G.1} :=
    ⟨Equiv.subtypeEquivRight fun _ => h.isFaceAlong_iff hP hint, Iff.rfl⟩
  ((PolytopeSections.projectionOrderIso P hu).symm.trans e).trans
    (PolytopeSections.projectionOrderIso P hu')

theorem SameFacetSigns.coe_projectionOrderIso (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (h : SameFacetSigns P u u') (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hG : IsFaceAlong P u G) {F : FaceLattice (hyperplaneProj u '' P)}
    (hF : F.1 = hyperplaneProj u '' G) :
    (h.projectionOrderIso hP hint hu hu' F).1 = hyperplaneProj u' '' G := by
  have h1 : (PolytopeSections.projectionOrderIso P hu).symm F = ⟨⟨G, hG.isFace⟩, hG⟩ := by
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext hF
  unfold SameFacetSigns.projectionOrderIso
  simp only [OrderIso.trans_apply, h1]
  rfl

/-! ### The vertices of a projection -/

/-- A point `v` of `P` is mapped to a vertex of `π_u(P)` if and only if it lies in a minimal
nonempty face along `u`. -/
theorem hyperplaneProj_mem_extremePoints_iff (hP : IsPolytope P) (hu : ‖u‖ = 1) (hv : v ∈ P) :
    hyperplaneProj u v ∈ (hyperplaneProj u '' P).extremePoints ℝ ↔
      ∃ G, v ∈ G ∧ Minimal (fun G => IsFaceAlong P u G ∧ G.Nonempty) G := by
  have hQ := hP.image_linearMap (hyperplaneProj u)
  constructor
  · intro h
    have h1 := isFaceAlong_preimage hu ((isFace_singleton_iff hQ).2 h)
    refine ⟨P ∩ hyperplaneProj u ⁻¹' {hyperplaneProj u v}, ⟨hv, rfl⟩, ⟨h1, v, hv, rfl⟩,
      fun G' hG' hle x hx => ?_⟩
    rw [← hG'.1.inter_preimage_image]
    obtain ⟨y, hy⟩ := hG'.2
    refine ⟨hx.1, y, hy, ?_⟩
    have h2 : hyperplaneProj u y = hyperplaneProj u v := (hle hy).2
    have h3 : hyperplaneProj u x = hyperplaneProj u v := hx.2
    rw [h2, h3]
  · rintro ⟨G, hvG, hG, hmin⟩
    obtain ⟨y, hy, hyG⟩ := exists_extremePoint_mem hQ hG.1.isFace_image (hG.2.image _)
    have h1 := isFaceAlong_preimage hu ((isFace_singleton_iff hQ).2 hy)
    obtain ⟨x, hx, rfl⟩ := hyG
    have h2 := hmin ⟨h1, x, hG.1.isFace.subset hx, rfl⟩ (fun z hz => by
      rw [← hG.1.inter_preimage_image]
      exact ⟨hz.1, x, hx, hz.2.symm⟩) hvG
    have h3 : hyperplaneProj u v = hyperplaneProj u x := h2.2
    rwa [h3]

/-- **The vertices of `π_u(P)` are images of vertices of `P`.** -/
theorem extremePoints_hyperplaneProj_image (hP : IsPolytope P) (hu : ‖u‖ = 1) :
    (hyperplaneProj u '' P).extremePoints ℝ = hyperplaneProj u ''
      {v ∈ P.extremePoints ℝ | hyperplaneProj u v ∈ (hyperplaneProj u '' P).extremePoints ℝ} := by
  refine Subset.antisymm (fun y hy => ?_) (by rintro _ ⟨v, hv, rfl⟩; exact hv.2)
  have h1 := isFaceAlong_preimage hu
    ((isFace_singleton_iff (hP.image_linearMap (hyperplaneProj u))).2 hy)
  obtain ⟨x, hx, hxy⟩ := hy.1
  obtain ⟨v, hv, hvy⟩ := exists_extremePoint_mem hP h1.isFace ⟨x, hx, hxy⟩
  have h2 : hyperplaneProj u v = y := hvy.2
  exact ⟨v, ⟨hv, by rwa [h2]⟩, h2⟩

/-- **The vertices of a projection depend only on the cell of the direction** (compare Lemma 2.17 of
arXiv:2304.14239): if `u` and `u'` lie in the same cell, a point of `P` is mapped to a vertex of
`π_u(P)` if and only if it is mapped to a vertex of `π_{u'}(P)`. -/
theorem SameFacetSigns.hyperplaneProj_mem_extremePoints_iff (hP : IsPolytope P)
    (hint : (interior P).Nonempty) (h : SameFacetSigns P u u') (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hv : v ∈ P) : hyperplaneProj u v ∈ (hyperplaneProj u '' P).extremePoints ℝ ↔
      hyperplaneProj u' v ∈ (hyperplaneProj u' '' P).extremePoints ℝ := by
  rw [PolytopeSections.hyperplaneProj_mem_extremePoints_iff hP hu hv,
    PolytopeSections.hyperplaneProj_mem_extremePoints_iff hP hu' hv]
  simp only [h.isFaceAlong_iff hP hint]

/-- If `u` is not orthogonal to a normal vector of a facet and the dimension is at least two, then
each vertex of `π_u(P)` is the image of only one point of `P`. -/
theorem eq_of_hyperplaneProj_eq (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hE : 2 ≤ Module.finrank ℝ E) (hu : ‖u‖ = 1)
    (h : ∀ F n, IsFacetNormal P F n → ⟪n, u⟫ ≠ 0) {x y : E} (hx : x ∈ P) (hy : y ∈ P)
    (hv : hyperplaneProj u x ∈ (hyperplaneProj u '' P).extremePoints ℝ)
    (hxy : hyperplaneProj u y = hyperplaneProj u x) : y = x := by
  have hQ := hP.image_linearMap (hyperplaneProj u)
  have h1 := isFaceAlong_preimage hu ((isFace_singleton_iff hQ).2 hv)
  set G := P ∩ hyperplaneProj u ⁻¹' {hyperplaneProj u x}
  have hsub {a b : E} (hab : hyperplaneProj u a = hyperplaneProj u b) :
      a - b = ⟪u, a - b⟫ • u := by
    rw [hyperplaneProj_apply, hyperplaneProj_apply] at hab
    rw [inner_sub_right, sub_smul, sub_eq_sub_iff_sub_eq_sub]
    exact hab
  -- `G` is a proper face
  have hGP : G ≠ P := by
    intro hGP
    have h2 : vectorSpan ℝ P ≤ ℝ ∙ u := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← hGP] at ha hb
      have h3 : hyperplaneProj u a = hyperplaneProj u b := ha.2.trans (Eq.symm hb.2)
      exact Submodule.mem_span_singleton.2 ⟨_, (hsub h3).symm⟩
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
    have h3 := (Submodule.finrank_mono h2).trans (finrank_span_singleton hu0).le
    have h4 := affineDim_eq_finrank hint
    rw [affineDim_def] at h4
    omega
  have hxG : x ∈ G := ⟨hx, rfl⟩
  obtain ⟨H, hH, hGH⟩ : ∃ H, IsFacet P H ∧ G ⊆ H := by
    obtain ⟨z, hz, hzG⟩ := exists_of_ssubset (h1.isFace.subset.ssubset_of_ne hGP)
    obtain ⟨H, hH, hGH, -⟩ := exists_isFacet_notMem hP h1.isFace ⟨x, hxG⟩ hz hzG
    exact ⟨H, hH, hGH⟩
  obtain ⟨n, hn⟩ := exists_isFacetNormal hP hint hH
  obtain ⟨c, hc, -⟩ := hn.exists_eq
  have h2 := hGH hxG
  have h3 : y ∈ H := hGH ⟨hy, hxy⟩
  rw [hc] at h2 h3
  have h4 : ⟪n, y - x⟫ = 0 := by rw [inner_sub_right, h2.2, h3.2, sub_self]
  rw [hsub hxy, real_inner_smul_right] at h4
  rw [← sub_eq_zero, hsub hxy, (mul_eq_zero.1 h4).resolve_right (h H n hn), zero_smul]

/-! ### Chambers of the arrangement of the polar polytope -/

/-- **Projections along the directions in a chamber** (Lemma 2.17 of arXiv:2304.14239): let `P` be a
polytope with the origin in its interior and let `C` be a connected set that contains no vector
orthogonal to a vertex of the polar polytope `P°`, for example an open chamber of the central
arrangement of `P°`. There is a set `V` of vertices of `P` such that, for all unit vectors `u` in
`C`, the vertices of `π_u(P)` are the points `π_u(v)`, `v ∈ V`. If the dimension is at least two,
each of these vertices is the image of only one point of `P`. For the unit vectors in `C` the
polytopes `π_u(P)` are combinatorially equivalent. -/
theorem exists_vertices_projection (hP : IsPolytope P) (h0 : 0 ∈ interior P) {C : Set E}
    (hC : IsPreconnected C)
    (hw : ∀ u ∈ C, ∀ w ∈ (oneSidedPolar P).extremePoints ℝ, ⟪w, u⟫ ≠ 0) :
    (∃ V ⊆ P.extremePoints ℝ, ∀ u ∈ C, ‖u‖ = 1 →
      (hyperplaneProj u '' P).extremePoints ℝ = hyperplaneProj u '' V ∧
        (2 ≤ Module.finrank ℝ E →
          ∀ v ∈ V, ∀ x ∈ P, hyperplaneProj u x = hyperplaneProj u v → x = v)) ∧
      ∀ u ∈ C, ∀ u' ∈ C, ‖u‖ = 1 → ‖u'‖ = 1 →
        Nonempty (FaceLattice (hyperplaneProj u '' P) ≃o
          FaceLattice (hyperplaneProj u' '' P)) := by
  have hint : (interior P).Nonempty := ⟨0, h0⟩
  have hs {u u' : E} (hu : u ∈ C) (hu' : u' ∈ C) : SameFacetSigns P u u' :=
    sameFacetSigns_of_isPreconnected hP h0 hC hw hu hu'
  refine ⟨?_, fun u hu u' hu' h1 h1' => ⟨(hs hu hu').projectionOrderIso hP hint h1 h1'⟩⟩
  by_cases hne : ∃ u ∈ C, ‖u‖ = 1
  · obtain ⟨u₀, hu₀, h₀⟩ := hne
    refine ⟨{v ∈ P.extremePoints ℝ |
      hyperplaneProj u₀ v ∈ (hyperplaneProj u₀ '' P).extremePoints ℝ}, sep_subset _ _,
      fun u hu h1 => ?_⟩
    have h2 : {v ∈ P.extremePoints ℝ |
        hyperplaneProj u₀ v ∈ (hyperplaneProj u₀ '' P).extremePoints ℝ} =
        {v ∈ P.extremePoints ℝ | hyperplaneProj u v ∈ (hyperplaneProj u '' P).extremePoints ℝ} := by
      ext v
      exact and_congr_right fun hv =>
        (hs hu₀ hu).hyperplaneProj_mem_extremePoints_iff hP hint h₀ h1 hv.1
    rw [h2]
    refine ⟨extremePoints_hyperplaneProj_image hP h1, fun hE v hv x hx hxv => ?_⟩
    refine eq_of_hyperplaneProj_eq hP hint hE h1 (fun F n hn => ?_) hv.1.1 hx hv.2 hxv
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨w, hw', t, ht, rfl⟩ := (isFacetNormal_iff_polar hP h0).1 ⟨F, hn⟩
    rw [real_inner_smul_left]
    exact mul_ne_zero ht.ne' (hw u hu w hw')
  · push Not at hne
    exact ⟨∅, empty_subset _, fun u hu h1 => (hne u hu h1).elim⟩

end TopComb.PolytopeSections
