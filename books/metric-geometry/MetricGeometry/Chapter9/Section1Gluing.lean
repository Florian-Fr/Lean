module

public import TopComb.CurvatureOfGluings.LocalGluing

/-!
# Chapter 9, Section 1: Reshetnyak's gluing theorem

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.1.5, p. 316: Theorem
9.1.21 and Remark 9.1.22.

A set is convex if the restricted metric is strictly intrinsic and finite (Definition 3.6.5,
`IsMetricallyConvex`). The space obtained from `X₁` and `X₂` by attaching them along an isometry
`f : C₁ ≃ᵢ C₂` of nonempty subsets is Mathlib's `Metric.GlueSpace`; it is isometric to the metric
quotient of the disjoint union of Section 3.1 (`theorem_9_1_21_metric`).
-/

@[expose] public section

open Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricGluing
  TopComb.MetricCones TopComb.CurvatureOfGluings

namespace MetricGeometry

section TwoSpaces

variable {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂] {C₁ : Set X₁} {C₂ : Set X₂}
  [Nonempty C₁]

/-- The space obtained from `X₁` and `X₂` by attaching them along the isometry `f : C₁ ≃ᵢ C₂` of
subsets. -/
abbrev Attached (f : C₁ ≃ᵢ C₂) : Type _ :=
  GlueSpace (Φ := ((↑) : C₁ → X₁)) (Ψ := fun c => (f c : X₂)) isometry_subtype_coe
    (isometry_subtype_coe.comp f.isometry)

/-- **Theorem 9.1.21** (p. 316), the space: the spaces `X₁` and `X₂` are embedded isometrically in
the glued space `X`, they cover `X`, the point `c` of `C₁` is identified with `f c`, and the
distance of `x ∈ X₁` and `y ∈ X₂` is the infimum of `d(x, c) + d(f c, y)` for `c ∈ C₁`. The space
`X` is isometric to the metric quotient of the disjoint union by the relation `c ∼ f c`. -/
theorem theorem_9_1_21_metric (f : C₁ ≃ᵢ C₂) :
    ∃ (i₁ : X₁ → Attached f) (i₂ : X₂ → Attached f), Isometry i₁ ∧ Isometry i₂ ∧
      range i₁ ∪ range i₂ = univ ∧ (∀ c : C₁, i₁ c = i₂ (f c)) ∧
      (∀ x y, dist (i₁ x) (i₂ y) = ⨅ c : C₁, dist x (c : X₁) + dist y (f c : X₂)) ∧
      Nonempty (Attached f ≃ᵢ Amalgam ((↑) : C₁ → X₁) fun c => (f c : X₂)) :=
  ⟨toGlueL _ _, toGlueR _ _, toGlueL_isometry _ _, toGlueR_isometry _ _,
    range_toGlueL_union_range_toGlueR _ _, toGlueL_eq_toGlueR _ _, dist_toGlueL_toGlueR _ _,
    ⟨(Amalgam.isometryEquivGlueSpace _ _).symm⟩⟩

omit [Nonempty C₁] in
private theorem range_coe_comp (f : C₁ ≃ᵢ C₂) : (range fun c => (f c : X₂)) = C₂ := by
  rw [show (fun c => (f c : X₂)) = Subtype.val ∘ f from rfl, f.surjective.range_comp,
    Subtype.range_coe]

/-- **Theorem 9.1.21** (p. 316), **Reshetnyak's gluing theorem**: let `X₁` and `X₂` be complete
length spaces of curvature at most `k`, and let `f : C₁ → C₂` be an isometry of nonempty convex
subsets. The space obtained by attaching `X₁` and `X₂` along `f` is a length space of curvature at
most `k`. Local compactness is not needed, and the sets `C₁` and `C₂` need not be closed. -/
theorem theorem_9_1_21 {k : ℝ} [CompleteSpace X₁] [CompleteSpace X₂] [IsLengthSpace X₁]
    [IsLengthSpace X₂] [CurvatureLE k X₁] [CurvatureLE k X₂] (h₁ : IsMetricallyConvex C₁)
    (h₂ : IsMetricallyConvex C₂) (f : C₁ ≃ᵢ C₂) :
    IsLengthSpace (Attached f) ∧ CurvatureLE k (Attached f) :=
  ⟨isLengthSpace_glueSpace _ _, curvatureLE_glueSpace_of_isMetricallyConvex _ _
    (by rwa [Subtype.range_coe]) (by rwa [range_coe_comp])⟩

/-- **Theorem 9.1.21** (p. 316) without completeness of the spaces: it suffices that `C₁` (and hence
`C₂`) is complete, and that the two sets are locally convex (Definition 3.6.6). -/
theorem theorem_9_1_21_locallyConvex {k : ℝ} [CompleteSpace C₁] [IsLengthSpace X₁]
    [IsLengthSpace X₂] [CurvatureLE k X₁] [CurvatureLE k X₂] (h₁ : IsLocallyMetricallyConvex C₁)
    (h₂ : IsLocallyMetricallyConvex C₂) (f : C₁ ≃ᵢ C₂) :
    IsLengthSpace (Attached f) ∧ CurvatureLE k (Attached f) :=
  ⟨isLengthSpace_glueSpace _ _, curvatureLE_glueSpace _ _
    (by rwa [Subtype.range_coe]) (by rwa [range_coe_comp])⟩

/-- **Remark 9.1.22** (p. 316), iteration: the space of Theorem 9.1.21 is complete, and it is
locally compact if `X₁` and `X₂` are locally compact. So it satisfies again the assumptions of the
theorem, and further spaces can be attached to it. This covers any finite number of components,
glued along different convex sets. -/
theorem remark_9_1_22 {k : ℝ} [CompleteSpace X₁] [CompleteSpace X₂] [IsLengthSpace X₁]
    [IsLengthSpace X₂] [CurvatureLE k X₁] [CurvatureLE k X₂] (h₁ : IsMetricallyConvex C₁)
    (h₂ : IsMetricallyConvex C₂) (f : C₁ ≃ᵢ C₂) :
    CompleteSpace (Attached f) ∧ IsLengthSpace (Attached f) ∧ CurvatureLE k (Attached f) ∧
      (LocallyCompactSpace X₁ → LocallyCompactSpace X₂ → LocallyCompactSpace (Attached f)) := by
  refine ⟨completeSpace_glueSpace _ _, (theorem_9_1_21 (k := k) h₁ h₂ f).1,
    (theorem_9_1_21 h₁ h₂ f).2,
    fun _ _ => ?_⟩
  have := properSpace_of_completeSpace (X := X₁)
  have := properSpace_of_completeSpace (X := X₂)
  have := properSpace_glueSpace (Φ := ((↑) : C₁ → X₁)) (Ψ := fun c => (f c : X₂))
    isometry_subtype_coe (isometry_subtype_coe.comp f.isometry)
  infer_instance

end TwoSpaces

section Families

variable {ι Z : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, IsLengthSpace (X i)]
  [MetricSpace Z] [CompleteSpace Z] [Nonempty Z] {Φ : ∀ i, Z → X i} {k : ℝ}

/-- **Remark 9.1.22** (p. 316), finitely many components with one common convex set: let the length
spaces `X i` of curvature at most `k` contain isometric copies of the complete space `Z`, which are
locally convex. The space obtained by gluing all `X i` along `Z` is a length space of curvature at
most `k`. -/
theorem remark_9_1_22_finite [Finite ι] [∀ i, CurvatureLE k (X i)] (hΦ : ∀ i, Isometry (Φ i))
    (h : ∀ i, IsLocallyMetricallyConvex (range (Φ i))) :
    letI := commonMetricSpace Φ
    IsLengthSpace (MetricQuotient (commonRel Φ)) ∧ CurvatureLE k (MetricQuotient (commonRel Φ)) :=
  ⟨inferInstance, curvatureLE_metricQuotient_commonRel_of_finite hΦ h⟩

/-- **Remark 9.1.22** (p. 316), countably many components: any number of spaces of curvature at most
`k` can be glued along one common complete set `Z` if every point of `Z` has a radius `r > 0` such
that in all components the comparison of triangles holds in the ball of radius `r` around this
point, and the copy of `Z` contains the points between two of its points in the ball. By
`proposition_4_2_9_counterexample` a common radius is necessary already for one point `Z`. -/
theorem remark_9_1_22_family [∀ i, CurvatureLE k (X i)] (hΦ : ∀ i, Isometry (Φ i))
    (h : ∀ z, ∃ r > 0, ∀ i, IsCATOn k (ball (Φ i z) r) ∧
      ∀ a ∈ range (Φ i) ∩ ball (Φ i z) r, ∀ b ∈ range (Φ i) ∩ ball (Φ i z) r,
        ∀ m, dist a m + dist m b = dist a b → m ∈ range (Φ i)) :
    letI := commonMetricSpace Φ
    IsLengthSpace (MetricQuotient (commonRel Φ)) ∧ CurvatureLE k (MetricQuotient (commonRel Φ)) :=
  ⟨inferInstance, curvatureLE_metricQuotient_commonRel hΦ h⟩

end Families

end MetricGeometry
