module

public import TopComb.Polytopes.FaceTruncations
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.HomogenizationFaces

/-!
# Coordinates at a vertex of a simple polytope

Let `v` be a vertex of a simple polytope `Q` of dimension `n`, and let `σ` be the set of the `n`
facets through `v`. For every facet `F` there is an affine function that is zero on `F` and positive
at the other points of `Q`. The `n` functions of the facets in `σ` are affine coordinates on the
affine hull of `Q`. In these coordinates the points of `Q` that lie on no other facet form an open
subset of the orthant `[0, ∞)ⁿ`.

## Main results

* `TopComb.Polytopes.IsSimple.card_facets_eq`: a vertex lies on `n` facets.
* `TopComb.Polytopes.IsSimple.exists_vertex_coordinates`: the coordinates and the inverse map.
-/

@[expose] public section

open Set Convex Module

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E}
  {v : E}

/-- A vertex of a simple polytope of dimension `n` lies on `n` facets. -/
theorem IsSimple.card_facets_eq (hQ : IsPolytope Q) (hs : IsSimple Q) (hv : v ∈ Q.extremePoints ℝ)
    {σ : Finset {F // IsFacet Q F}} (hσ : ∀ F, F ∈ σ ↔ v ∈ F.1) : σ.card = affineDim Q := by
  rw [← (isSimpleVertex_iff_ncard_facets hQ hv).1 (hs.isSimpleVertex hv),
    ← Finset.card_map (Function.Embedding.subtype _), ← ncard_coe_finset]
  congr 1
  ext H
  simp only [Finset.mem_coe, Finset.mem_map, hσ, mem_ofPred_eq]
  exact ⟨fun ⟨F, hF, hFH⟩ => hFH ▸ ⟨F.2, hF⟩, fun ⟨hH, hv⟩ => ⟨⟨H, hH⟩, hv, rfl⟩⟩

/-- **Coordinates at a vertex.** For every facet `F` of a simple polytope `Q` there is a continuous
function `m F` that is not negative on `Q` and zero exactly on `F`. For the facets through a vertex
`v` the values of these functions determine the point, by a continuous map `B`, and the values can
be prescribed as long as the functions of the other facets remain positive. -/
theorem IsSimple.exists_vertex_coordinates (hQ : IsPolytope Q) (hs : IsSimple Q)
    (hv : v ∈ Q.extremePoints ℝ) {σ : Finset {F // IsFacet Q F}} (hσ : ∀ F, F ∈ σ ↔ v ∈ F.1) :
    ∃ (m : {F // IsFacet Q F} → E → ℝ) (B : (σ → ℝ) → E), (∀ F, Continuous (m F)) ∧
      Continuous B ∧ (∀ F, ∀ p ∈ Q, 0 ≤ m F p ∧ (m F p = 0 ↔ p ∈ F.1)) ∧
      (∀ p ∈ Q, B (fun F : σ => m F p) = p) ∧
      ∀ x : σ → ℝ, (∀ F, 0 ≤ x F) → (∀ F ∉ σ, 0 < m F (B x)) →
        B x ∈ Q ∧ ∀ F : σ, m F (B x) = x F := by
  have hfin : Finite {F // IsFacet Q F} := finite_facets hQ
  obtain ⟨l, c, hl, hQl⟩ := exists_facet_inequalities (isConvexPolyhedron_of_isPolytope hQ)
  have hle (F) {p : E} (hp : p ∈ Q) : l F p ≤ c F := by
    rw [hQl] at hp
    exact hp.2 F
  have hzero (F) {p : E} (hp : p ∈ Q) : c F - l F p = 0 ↔ p ∈ F.1 := by
    rw [hl F, sub_eq_zero, eq_comm]
    exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  have hvσ (F : σ) : l F v = c F := (sub_eq_zero.1 ((hzero F hv.1).2 ((hσ F).1 F.2))).symm
  let T : vectorSpan ℝ Q →ₗ[ℝ] σ → ℝ :=
    LinearMap.pi fun F => -((l F : E →ₗ[ℝ] ℝ) ∘ₗ (vectorSpan ℝ Q).subtype)
  have hT (w : vectorSpan ℝ Q) (F : σ) : T w F = -l F w := rfl
  have hvspan {w : E} (hw : w ∈ vectorSpan ℝ Q) : w + v ∈ affineSpan ℝ Q :=
    vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ Q hv.1) hw
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw => ?_
    have h0 (F : σ) : l F w = 0 := neg_eq_zero.1 ((hT w F).symm.trans (congrFun hw F))
    -- small multiples of `w` lead from `v` to points of `Q`
    have hev : ∀ᶠ t : ℝ in nhds 0, ∀ F, v ∉ F.1 → l F (t • (w : E) + v) < c F := by
      refine Filter.eventually_all.2 fun F => ?_
      by_cases hF : v ∈ F.1
      · exact Filter.Eventually.of_forall fun t h => absurd hF h
      · have h1 : Continuous fun t : ℝ => l F (t • (w : E) + v) := by fun_prop
        have h2 : l F ((0 : ℝ) • (w : E) + v) < c F := by
          rw [zero_smul, zero_add]
          exact lt_of_le_of_ne (hle F hv.1) fun h => hF ((hzero F hv.1).1 (sub_eq_zero.2 h.symm))
        exact (h1.continuousAt.eventually_lt continuousAt_const h2).mono fun t ht _ => ht
    have hmem {t : ℝ} (ht : ∀ F, v ∉ F.1 → l F (t • (w : E) + v) < c F) : t • (w : E) + v ∈ Q := by
      refine hQl.symm.subset ⟨hvspan (Submodule.smul_mem _ _ w.2), fun F => ?_⟩
      by_cases hF : v ∈ F.1
      · have h1 := h0 ⟨F, (hσ F).2 hF⟩
        have h2 := hvσ ⟨F, (hσ F).2 hF⟩
        rw [map_add, map_smul, h1, h2, smul_zero, zero_add]
      · exact (ht F hF).le
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 : (ε / 2) • (w : E) + v ∈ Q := hmem (hball (by
      rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith))
    have h2 : (-(ε / 2)) • (w : E) + v ∈ Q := hmem (hball (by
      rw [dist_zero_right, norm_neg, Real.norm_of_nonneg (by linarith)]; linarith))
    have h3 := (mem_extremePoints.1 hv).2 _ h1 _ h2
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h4 : (ε / 2) • (w : E) = 0 := by simpa using h3
    exact Subtype.ext ((smul_eq_zero.1 h4).resolve_left (by linarith))
  have hdim : finrank ℝ (vectorSpan ℝ Q) = finrank ℝ (σ → ℝ) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe, hs.card_facets_eq hQ hv hσ, affineDim]
  let e : vectorSpan ℝ Q ≃ₗ[ℝ] σ → ℝ := LinearMap.linearEquivOfInjective T hinj hdim
  have he (w : vectorSpan ℝ Q) (F : σ) : e w F = -l F w := rfl
  have hB (x : σ → ℝ) (F : σ) : c F - l F (e.symm x + v) = x F := by
    have h1 := he (e.symm x) F
    rw [e.apply_symm_apply] at h1
    rw [map_add, hvσ F, h1]
    ring
  refine ⟨fun F p => c F - l F p, fun x => e.symm x + v, fun F => by fun_prop, ?_,
    fun F p hp => ⟨sub_nonneg.2 (hle F hp), hzero F hp⟩, fun p hp => ?_, fun x hx hpos => ?_⟩
  · exact (continuous_subtype_val.comp
      (e.symm : (σ → ℝ) →ₗ[ℝ] vectorSpan ℝ Q).continuous_of_finiteDimensional).add continuous_const
  · have h1 : e ⟨p - v, vsub_mem_vectorSpan ℝ hp hv.1⟩ = fun F : σ => c F - l F p := by
      funext F
      rw [he, map_sub, hvσ F]
      ring
    change (e.symm (fun F : σ => c F - l F p) : E) + v = p
    rw [← h1, e.symm_apply_apply]
    exact sub_add_cancel p v
  · refine ⟨?_, hB x⟩
    refine hQl.symm.subset ⟨hvspan (e.symm x).2, fun F => ?_⟩
    by_cases hF : F ∈ σ
    · exact sub_nonneg.1 ((hx ⟨F, hF⟩).trans_eq (hB x ⟨F, hF⟩).symm)
    · exact (sub_pos.1 (hpos F hF)).le

end TopComb.Polytopes
