module

public import TopComb.Polytopes.BeyondFaces
public import TopComb.Polytopes.FacetRepresentation
public import TopComb.Polytopes.ProjectiveEquivalence

/-!
# The central projection of a polytope to a facet

Let `F = {x ∈ P | l x = c}` be a facet of a polytope `P`, given by a valid inequality `l x ≤ c`, and
let `y` be a point beyond `F`. The central projection from `y` sends a point `x` of `P` to the point
of the line through `y` and `x` on the hyperplane `l = c`.

* `TopComb.Polytopes.centralProjection l c y`: the projection, `y + r x • (x - y)` with the ratio
  `r x = (c - l y) / (l x - l y)` (`TopComb.Polytopes.projectionRatio`). On the half-space `l ≤ c`
  the ratio lies in `(0, 1]`, and it is `1` exactly at the points of the hyperplane.
* `TopComb.Polytopes.centralProjection_eq_projectiveMap`: **the projection is a projective map.**
* `TopComb.Polytopes.exists_affineMap_ratio`: for every nonempty face `G ≠ P, F` there is an affine
  function `ℓ` with `ℓ (p x) ≤ r x - 1` on `P`, with equality exactly on `G`. Hence the projection
  is injective on the union of these faces (`TopComb.Polytopes.injOn_centralProjection`).
* `TopComb.Polytopes.image_centralProjection`: **the union of the faces `G ≠ P, F` is mapped onto
  the facet `F`.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.2.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G G' : Set E}
  {l : StrongDual ℝ E} {c : ℝ} {x x' y : E}

/-- The ratio `(c - l y) / (l x - l y)` of the distances of `y` to the hyperplanes `l = c` and
`l = l x`. -/
noncomputable def projectionRatio (l : StrongDual ℝ E) (c : ℝ) (y x : E) : ℝ :=
  (c - l y) / (l x - l y)

/-- **The central projection** from the point `y` to the hyperplane `l = c`. -/
noncomputable def centralProjection (l : StrongDual ℝ E) (c : ℝ) (y x : E) : E :=
  y + projectionRatio l c y x • (x - y)

theorem projectionRatio_pos (hy : c < l y) (hx : l x ≤ c) : 0 < projectionRatio l c y x :=
  div_pos_of_neg_of_neg (by linarith) (by linarith)

theorem projectionRatio_le_one (hy : c < l y) (hx : l x ≤ c) : projectionRatio l c y x ≤ 1 := by
  rw [projectionRatio, div_le_one_of_neg (by linarith)]
  linarith

/-- The ratio is one exactly at the points of the hyperplane. -/
theorem projectionRatio_eq_one_iff (hy : c < l y) (hx : l x ≤ c) :
    projectionRatio l c y x = 1 ↔ l x = c := by
  rw [projectionRatio, div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

/-- The projection has values in the hyperplane `l = c`. -/
theorem apply_centralProjection (hy : c < l y) (hx : l x ≤ c) :
    l (centralProjection l c y x) = c := by
  have h : l x - l y ≠ 0 := by linarith
  rw [centralProjection, map_add, map_smul, map_sub, smul_eq_mul, projectionRatio,
    div_mul_cancel₀ _ h, add_sub_cancel]

/-- The projection fixes the points of the hyperplane. -/
theorem centralProjection_of_eq (hy : c < l y) (hx : l x = c) : centralProjection l c y x = x := by
  rw [centralProjection, (projectionRatio_eq_one_iff hy hx.le).2 hx, one_smul, add_sub_cancel]

/-- The projection of `x` lies on the line through `y` and `x`. -/
theorem centralProjection_eq_lineMap (l : StrongDual ℝ E) (c : ℝ) (y x : E) :
    centralProjection l c y x = AffineMap.lineMap y x (projectionRatio l c y x) := by
  rw [centralProjection, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- **The projection of `x` is the only point of the line through `y` and `x` on the hyperplane.**
-/
theorem eq_centralProjection_of_mem (hy : c < l y) (hx : l x ≤ c) {t : ℝ}
    (h : l (AffineMap.lineMap y x t) = c) :
    AffineMap.lineMap y x t = centralProjection l c y x := by
  have h0 : l x - l y ≠ 0 := by linarith
  have h1 : t = projectionRatio l c y x := by
    rw [projectionRatio, eq_div_iff h0]
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
      smul_eq_mul] at h
    linarith
  rw [h1, centralProjection_eq_lineMap]

theorem affineMap_centralProjection (g : E →ᵃ[ℝ] ℝ) (l : StrongDual ℝ E) (c : ℝ) (y x : E) :
    g (centralProjection l c y x) = g y + projectionRatio l c y x * (g x - g y) := by
  rw [centralProjection_eq_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add, smul_eq_mul, add_comm]

/-- Points with the same projection and the same ratio are equal. -/
theorem eq_of_centralProjection_eq (hy : c < l y) (hx : l x ≤ c)
    (h : centralProjection l c y x = centralProjection l c y x')
    (hr : projectionRatio l c y x = projectionRatio l c y x') : x = x' := by
  have h1 := smul_right_injective E (projectionRatio_pos hy hx).ne'
    ((add_right_injective y h).trans (congrArg (· • (x' - y)) hr.symm))
  exact sub_left_injective h1

/-- The linear map of `E × ℝ` that induces the central projection. -/
noncomputable def centralProjectionLinear (l : StrongDual ℝ E) (c : ℝ) (y : E) :
    E × ℝ →ₗ[ℝ] E × ℝ :=
  projectiveBlock ((l y - c) • LinearMap.id - (l : E →ₗ[ℝ] ℝ).smulRight y) (c • y)
    (-(l : E →ₗ[ℝ] ℝ)) (l y)

theorem mem_projectiveDomain_centralProjectionLinear :
    x ∈ projectiveDomain (centralProjectionLinear l c y) ↔ l x < l y := by
  rw [mem_projectiveDomain, centralProjectionLinear, projectiveDenom_projectiveBlock]
  change 0 < -l x + l y ↔ _
  constructor <;> intro h <;> linarith

/-- **The central projection is a projective map** on the half-space `l < l y`. -/
theorem centralProjection_eq_projectiveMap (hx : l x < l y) :
    centralProjection l c y x = projectiveMap (centralProjectionLinear l c y) x := by
  rw [centralProjectionLinear, projectiveMap_projectiveBlock]
  have h : -l x + l y ≠ 0 := by linarith
  have h' : l x - l y ≠ 0 := by linarith
  change _ = (-l x + l y)⁻¹ • ((l y - c) • x - l x • y + c • y)
  rw [eq_inv_smul_iff₀ h, centralProjection, projectionRatio, smul_add, smul_smul]
  have h1 : (-l x + l y) * ((c - l y) / (l x - l y)) = l y - c := by
    field_simp
    ring
  rw [h1]
  module

section Polytope

variable [FiniteDimensional ℝ E]

/-- **A nonempty face different from `P` and `F` lies in a hyperplane that strictly separates `P`
from the point beyond `F`**, up to the points of the face. -/
theorem exists_affineMap_neg_of_isBeyond (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) (hG : IsFace P G) (hne : G.Nonempty) (hGP : G ≠ P) (hGF : G ≠ F) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, g x ≤ 0) ∧ G = {x ∈ P | g x = 0} ∧ g y < 0 := by
  -- a facet different from `F` that contains `G`
  obtain ⟨H, hH, hGH, hHF⟩ : ∃ H, IsFacet P H ∧ G ⊆ H ∧ H ≠ F := by
    by_contra! h
    obtain ⟨H, hH, hGH⟩ := exists_isFacet_superset hP hG hne hGP
    have h1 : {H | IsFacet P H ∧ G ⊆ H} = {F} :=
      Subset.antisymm (fun K hK => h K hK.1 hK.2) (singleton_subset_iff.2 (h H hH hGH ▸ ⟨hH, hGH⟩))
    have h2 := eq_sInter_facets hP hG hne hGP
    rw [h1, sInter_singleton] at h2
    exact hGF h2
  obtain ⟨m, b, hm, rfl⟩ := exists_functional_of_isFacet hH
  have hmy : m y < b := hy.apply_lt hm hH fun h =>
    hHF (hF.eq_of_subset hP hH.1 hH.2.2.1 fun x hx => ⟨hF.1.subset hx, h x hx⟩).symm
  obtain ⟨g, hg, hGg⟩ := exists_affineMap_of_isFace hG
  -- add a large multiple of the inequality of the facet
  set N : ℝ := (|g y| + 1) / (b - m y) with hN
  have hN0 : 0 < N := div_pos (by positivity) (by linarith)
  refine ⟨g + N • (m.toLinearMap.toAffineMap - AffineMap.const ℝ E b), fun x hx => ?_, ?_, ?_⟩
  · change g x + N * (m x - b) ≤ 0
    have := mul_nonpos_of_nonneg_of_nonpos hN0.le (sub_nonpos.2 (hm x hx))
    linarith [hg x hx]
  · ext x
    constructor
    · intro hx
      have h1 : g x = 0 := (hGg.subset hx).2
      refine ⟨hG.subset hx, ?_⟩
      change g x + N * (m x - b) = 0
      rw [h1, (hGH hx).2, sub_self, mul_zero, add_zero]
    · rintro ⟨hx, h0⟩
      change g x + N * (m x - b) = 0 at h0
      have := mul_nonpos_of_nonneg_of_nonpos hN0.le (sub_nonpos.2 (hm x hx))
      rw [hGg]
      exact ⟨hx, by linarith [hg x hx]⟩
  · change g y + N * (m y - b) < 0
    have h1 : N * (m y - b) = -(|g y| + 1) := by
      have : b - m y ≠ 0 := by linarith
      rw [hN, div_mul_eq_mul_div, div_eq_iff this]
      ring
    rw [h1]
    linarith [le_abs_self (g y)]

variable (hP : IsPolytope P) (hl : ∀ x ∈ P, l x ≤ c) (hF : IsFacet P F)
  (hFl : F = {x ∈ P | l x = c}) (hy : IsBeyond P F y)

include hl hF hFl hy in
omit [FiniteDimensional ℝ E] in
theorem lt_apply_of_isBeyond : c < l y :=
  hy.lt_apply hl (hFl ▸ hF) fun _ hx => (hFl.subset hx).2

include hP hl hF hFl hy

/-- **The supporting affine functions of the projection**: for a nonempty face `G ≠ P, F` there is
an affine function `ℓ` such that `ℓ (p x) ≤ r x - 1` for the projection `p x` and the ratio `r x` of
every point `x` of `P`, with equality exactly at the points of `G`. -/
theorem exists_affineMap_ratio (hG : IsFace P G) (hne : G.Nonempty) (hGP : G ≠ P) (hGF : G ≠ F) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ x ∈ P, ℓ (centralProjection l c y x) ≤ projectionRatio l c y x - 1 ∧
      (ℓ (centralProjection l c y x) = projectionRatio l c y x - 1 ↔ x ∈ G) := by
  have hly := lt_apply_of_isBeyond hl hF hFl hy
  obtain ⟨g, hg, hGg, hgy⟩ := exists_affineMap_neg_of_isBeyond hP hF hy hG hne hGP hGF
  refine ⟨(-(g y)⁻¹) • g, fun x hx => ?_⟩
  have hr := projectionRatio_pos hly (hl x hx)
  have key : ((-(g y)⁻¹) • g : E →ᵃ[ℝ] ℝ) (centralProjection l c y x) =
      projectionRatio l c y x - 1 - projectionRatio l c y x * (g x * (g y)⁻¹) := by
    change -(g y)⁻¹ * g (centralProjection l c y x) = _
    rw [affineMap_centralProjection]
    have := hgy.ne
    field_simp
    ring
  rw [key]
  have h1 : 0 ≤ g x * (g y)⁻¹ := mul_nonneg_of_nonpos_of_nonpos (hg x hx) (inv_nonpos.2 hgy.le)
  refine ⟨by linarith [mul_nonneg hr.le h1], ?_⟩
  rw [sub_eq_self, mul_eq_zero, or_iff_right hr.ne', mul_eq_zero, inv_eq_zero, or_iff_left hgy.ne]
  conv_rhs => rw [hGg]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-- **The central projection is injective on the union of the faces different from `P` and `F`.** -/
theorem injOn_centralProjection : InjOn (centralProjection l c y)
    (⋃₀ {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F}) := by
  have key : ∀ {x x' G}, IsFace P G → G ≠ P → G ≠ F → x ∈ G → x' ∈ P →
      centralProjection l c y x = centralProjection l c y x' →
      projectionRatio l c y x ≤ projectionRatio l c y x' := by
    intro x x' G hG hGP hGF hx hx' h
    obtain ⟨ℓ, hℓ⟩ := exists_affineMap_ratio hP hl hF hFl hy hG ⟨x, hx⟩ hGP hGF
    have h1 := (hℓ x (hG.subset hx)).2.2 hx
    have h2 := (hℓ x' hx').1
    rw [← h, h1] at h2
    linarith
  rintro x ⟨G, ⟨hG, -, hGP, hGF⟩, hx⟩ x' ⟨G', ⟨hG', -, hGP', hGF'⟩, hx'⟩ h
  exact eq_of_centralProjection_eq (lt_apply_of_isBeyond hl hF hFl hy) (hl x (hG.subset hx)) h
    ((key hG hGP hGF hx (hG'.subset hx') h).antisymm (key hG' hGP' hGF' hx' (hG.subset hx) h.symm))

/-- **The central projection from a point beyond the facet `F` maps `P` into `F`.** -/
theorem centralProjection_mem (hx : x ∈ P) : centralProjection l c y x ∈ F := by
  have hly := lt_apply_of_isBeyond hl hF hFl hy
  have hr := projectionRatio_pos hly (hl x hx)
  have hr1 := projectionRatio_le_one hly (hl x hx)
  obtain ⟨m, b, hm, hPm⟩ := (isPolytope_iff_facet_inequalities.1 hP).2.2
  have hmH : ∀ H, ∀ z ∈ P, m H z ≤ b H := fun H z hz => (hPm.subset hz).2 H
  rw [hFl]
  refine ⟨?_, apply_centralProjection hly (hl x hx)⟩
  rw [hPm]
  refine ⟨?_, fun H => ?_⟩
  · rw [centralProjection_eq_lineMap]
    exact AffineMap.lineMap_mem _ hy.1 (subset_affineSpan ℝ P hx)
  · by_cases hH : H.1 = F
    · have h1 := apply_centralProjection hly (hl x hx)
      -- the inequality of `F` is a positive multiple of `l ≤ c`
      obtain ⟨t, ht, h2⟩ := eq_smul_of_isFacet hF (h := functionalSub l c)
        (h' := functionalSub (m H) (b H)) (fun z hz => by simpa using hl z hz)
        (fun z hz => by simpa using hmH H z hz) (by simpa [sub_eq_zero] using hFl)
        (by simpa [sub_eq_zero, hH] using hm H)
      have h3 := h2 (centralProjection l c y x) (by
        rw [centralProjection_eq_lineMap]
        exact AffineMap.lineMap_mem _ hy.1 (subset_affineSpan ℝ P hx))
      rw [functionalSub_apply, functionalSub_apply, h1, sub_self, mul_zero, sub_eq_zero] at h3
      exact h3.le
    · have h1 : m H y < b H := hy.apply_lt (hmH H) (hm H ▸ H.2) fun h => hH
        (hF.eq_of_subset hP H.2.1 H.2.2.2.1 fun z hz => by
          rw [hm H]; exact ⟨hF.1.subset hz, h z hz⟩).symm
      have h2 := hmH H x hx
      rw [centralProjection, map_add, map_smul, map_sub, smul_eq_mul]
      nlinarith

/-- **Every point of the facet `F` is the projection of a point of a face different from `P` and
`F`**: the last point of `P` on the ray from `y` through the point. -/
theorem image_centralProjection :
    centralProjection l c y '' ⋃₀ {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F} = F := by
  have hly := lt_apply_of_isBeyond hl hF hFl hy
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, ⟨G, hG, hx⟩, rfl⟩
    exact centralProjection_mem hP hl hF hFl hy (hG.1.subset hx)
  have hxP := hF.1.subset hx
  have hxl : l x = c := (hFl.subset hx).2
  have hxy : x ≠ y := fun h => by rw [h] at hxl; linarith
  -- the parameters of the points of `P` on the ray
  let γ : ℝ → E := fun t => y + t • (x - y)
  have hγ : Continuous γ := by fun_prop
  have hγl : ∀ t, l (γ t) = l y + t * (c - l y) := fun t => by
    simp only [γ, map_add, map_smul, map_sub, smul_eq_mul, hxl]
  have hcomp : IsCompact (γ ⁻¹' P) := by
    refine Topology.IsClosedEmbedding.isCompact_preimage ?_ hP.isCompact
    exact (Homeomorph.addLeft y).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (sub_ne_zero.2 hxy))
  obtain ⟨t, ht, hmax⟩ :=
    hcomp.exists_isMaxOn ⟨1, by simpa [γ] using hxP⟩ continuous_id.continuousOn
  have hmax : ∀ s, γ s ∈ P → s ≤ t := fun s hs => hmax hs
  have ht1 : 1 ≤ t := hmax 1 (by simpa [γ] using hxP)
  have hγx : centralProjection l c y (γ t) = x := by
    have h1 : l (AffineMap.lineMap y (γ t) t⁻¹) = c := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hγl,
        smul_eq_mul]
      field_simp
      ring
    rw [← eq_centralProjection_of_mem hly (hl _ ht) h1, AffineMap.lineMap_apply]
    simp [γ, smul_smul, inv_mul_cancel₀ (by linarith : t ≠ 0)]
  refine ⟨γ t, ?_, hγx⟩
  -- otherwise all inequalities of other facets are strict at `γ t`, and `t` is not maximal
  by_contra hU
  obtain ⟨m, b, hm, hPm⟩ := (isPolytope_iff_facet_inequalities.1 hP).2.2
  have hmH : ∀ H, ∀ z ∈ P, m H z ≤ b H := fun H z hz => (hPm.subset hz).2 H
  have hfin : Finite {H // IsFacet P H} := (finite_facets hP).to_subtype
  have hstrict : ∀ H : {H // IsFacet P H}, H.1 ≠ F → m H (γ t) < b H := fun H hH =>
    (hmH H _ ht).lt_of_ne fun h => hU ⟨H.1, ⟨H.2.1, H.2.2.1, H.2.2.2.1, hH⟩, by
      rw [hm H]; exact ⟨ht, h⟩⟩
  have hev : ∀ᶠ s in 𝓝 t, ∀ H : {H // IsFacet P H}, H.1 ≠ F → m H (γ s) < b H := by
    refine eventually_all.2 fun H => ?_
    by_cases hH : H.1 = F
    · exact Eventually.of_forall fun _ h => (h hH).elim
    · exact (((m H).continuous.comp hγ).tendsto t).eventually (gt_mem_nhds (hstrict H hH)) |>.mono
        fun _ h _ => h
  obtain ⟨s, hs, hts⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t, s ∈ Ioi t)).exists
  refine (hmax s ?_).not_gt hts
  rw [hPm]
  refine ⟨add_smul_sub_mem hy.1 (subset_affineSpan ℝ P hxP) s, fun H => ?_⟩
  by_cases hH : H.1 = F
  · obtain ⟨u, hu, h2⟩ := eq_smul_of_isFacet hF (h := functionalSub l c)
      (h' := functionalSub (m H) (b H)) (fun z hz => by simpa using hl z hz)
      (fun z hz => by simpa using hmH H z hz) (by simpa [sub_eq_zero] using hFl)
      (by simpa [sub_eq_zero, hH] using hm H)
    have h3 := h2 (γ s) (add_smul_sub_mem hy.1 (subset_affineSpan ℝ P hxP) s)
    rw [functionalSub_apply, functionalSub_apply, hγl] at h3
    have h4 : l y + s * (c - l y) - c ≤ 0 := by
      have : (1 : ℝ) ≤ s := ht1.trans hts.le
      nlinarith
    linarith [mul_nonpos_of_nonneg_of_nonpos hu.le h4]
  · exact (hs H hH).le

end Polytope

end TopComb.Polytopes
