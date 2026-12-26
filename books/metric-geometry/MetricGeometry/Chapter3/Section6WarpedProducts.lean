module

public import TopComb.WarpedProducts.Overview

/-!
# Chapter 3, Section 6: warped products

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.6.4, pp. 95–96.

The warped product `X ×_f Y` is `WarpedProduct f Y`, for metric spaces `X` and `Y` and a continuous
function `f : C(X, ℝ)`; the point with the coordinates `x` and `y` is `WarpedProduct.mk f x y`. The
speeds of the coordinates are the metric derivatives `metricDerivative`. The function can have
zeros, and points at distance zero are identified. The completeness of the factors is assumed only
where it is used.

The Euclidean cone is `KCone 0 X` and the spherical suspension is `KCone 1 X`, with the distance of
`X` truncated at `π`.
-/

@[expose] public section

open Real Set MeasureTheory TauCeti TopComb.LengthSpaces TopComb.LengthStructures
open TopComb.MetricCones TopComb.WarpedProducts
open scoped ENNReal NNReal

namespace MetricGeometry

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **The length structure of the warped product** (p. 95): the admissible paths are the Lipschitz
paths `γ` in `X × Y`, and the length is `∫ √(|γ₁'|² + f(γ₁)² |γ₂'|²) dt`. -/
theorem warped_product_length (f : C(X, ℝ)) (γ : ℝ → X × Y) (a b : ℝ) :
    ((warpedStructure f Y).Adm γ a b ↔ a ≤ b ∧ ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b)) ∧
      (warpedStructure f Y).len γ a b = ∫⁻ t in Ioc a b,
        (metricDerivative (fun s => (γ s).1) t ^ 2 +
          (‖f (γ t).1‖ₑ * metricDerivative (fun s => (γ s).2) t) ^ 2) ^ (1 / 2 : ℝ) :=
  ⟨adm_iff, rfl⟩

/-- **The metric of the warped product** (p. 95): it is the infimum of the lengths of the Lipschitz
paths with the given ends. -/
theorem warped_product_metric (f : C(X, ℝ)) (x x' : X) (y y' : Y) {r : ℝ≥0∞} :
    r ≤ edist (WarpedProduct.mk f x y) (WarpedProduct.mk f x' y') ↔
      ∀ (γ : ℝ → X × Y) (a b : ℝ) (K : ℝ≥0), a ≤ b → LipschitzOnWith K γ (Icc a b) →
        γ a = (x, y) → γ b = (x', y') → r ≤ warpedLength f γ a b := by
  rw [WarpedProduct.edist_mk]
  exact le_warpedEDist_iff

/-- **The warped product is a length space** (p. 95). For a function without zeros its topology is
the topology of the product. -/
theorem warped_product_length_space [IsLengthSpace X] [IsLengthSpace Y] (f : C(X, ℝ)) :
    IsLengthSpace (WarpedProduct f Y) ∧ ((∀ x, f x ≠ 0) →
      ∃ F : X × Y ≃ₜ WarpedProduct f Y, ∀ x y, F (x, y) = WarpedProduct.mk f x y) :=
  ⟨inferInstance, fun hf => ⟨WarpedProduct.homeomorph f hf, fun _ _ => rfl⟩⟩

/-- The warped product of complete length spaces is complete (p. 95). -/
theorem warped_product_complete [IsLengthSpace X] [IsLengthSpace Y] [CompleteSpace X]
    [CompleteSpace Y] (f : C(X, ℝ)) : CompleteSpace (WarpedProduct f Y) :=
  inferInstance

/-- The length of a Lipschitz path for the metric of the warped product is its length in the length
structure (p. 95). -/
theorem warped_product_length_eq [IsLengthSpace X] [IsLengthSpace Y] (f : C(X, ℝ)) {γ : ℝ → X × Y}
    {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    eVariationOn (fun t => WarpedProduct.mk f (γ t).1 (γ t).2) (Icc a b) = warpedLength f γ a b :=
  WarpedProduct.eVariationOn_mk f hab hγ

/-- **Direct products are warped products** (p. 95), with the function `f = 1`. -/
theorem warped_product_direct [IsLengthSpace X] [IsLengthSpace Y] :
    ∃ F : WarpedProduct (1 : C(X, ℝ)) Y ≃ᵢ WithLp 2 (X × Y),
      ∀ x y, F (WarpedProduct.mk 1 x y) = WithLp.toLp 2 (x, y) :=
  ⟨WarpedProduct.directProductEquiv 1 (by simp), fun _ _ => rfl⟩

/-- **Functions with zeros** (p. 96): two points of `X × Y` are identified if and only if they are
equal or lie in the same fibre over a zero of `f`. -/
theorem warped_product_zeros [IsLengthSpace Y] (f : C(X, ℝ)) (x x' : X) (y y' : Y) :
    WarpedProduct.mk f x y = WarpedProduct.mk f x' y' ↔ x = x' ∧ (y = y' ∨ f x = 0) :=
  WarpedProduct.mk_eq_mk_iff'

/-- The distance in the warped product depends on the fibre only through the distance of the
coordinates in the fibre. -/
theorem warped_product_fibre [IsLengthSpace Y] {Y' : Type*} [MetricSpace Y'] [IsLengthSpace Y']
    (f : C(X, ℝ)) (x x' : X) {y y' : Y} {z z' : Y'} (h : edist z z' = edist y y') :
    edist (WarpedProduct.mk f x z) (WarpedProduct.mk f x' z') =
      edist (WarpedProduct.mk f x y) (WarpedProduct.mk f x' y') := by
  rw [WarpedProduct.edist_mk, WarpedProduct.edist_mk]
  exact warpedEDist_eq_of_edist_eq f x x' h

/-- **Shortest paths of the warped product**, for a function without zeros along the path: the
projection to the fibre is a shortest path up to the parametrization, and the projection `α` to the
base is also the projection of shortest paths in the warped products with other fibres, for ends at
the same distance in the fibre. -/
theorem warped_product_shortest [IsLengthSpace X] [IsLengthSpace Y] {f : C(X, ℝ)}
    {Γ : ℝ → WarpedProduct f Y} {p q : WarpedProduct f Y} (hΓ : IsGeodesicSegment Γ p q)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f (WarpedProduct.fst (Γ t)) ≠ 0) :
    ∃ (α : ℝ → X) (β : ℝ → Y), ContinuousOn α (Icc 0 1) ∧ ContinuousOn β (Icc 0 1) ∧
      (∀ t, Γ t = WarpedProduct.mk f (α t) (β t)) ∧
      eVariationOn β (Icc 0 1) = edist (β 0) (β 1) ∧
      ∀ {Y' : Type*} [MetricSpace Y'] [IsStrictlyIntrinsic Y'] (z z' : Y'),
        edist z z' = edist (β 0) (β 1) → ∃ η : ℝ → Y', ContinuousOn η (Icc 0 1) ∧ η 0 = z ∧
          η 1 = z' ∧ eVariationOn (fun t => WarpedProduct.mk f (α t) (η t)) (Icc 0 1) =
            edist (WarpedProduct.mk f (α 0) z) (WarpedProduct.mk f (α 1) z') :=
  WarpedProduct.exists_components hΓ hf

/-- **Exercise 3.6.23** (p. 96): the cone over a length space `X` is the warped product
`[0, ∞) ×_f X` with `f t = t`. The diameter of `X` is arbitrary. -/
theorem exercise_3_6_23 [Nonempty X] [IsLengthSpace X] (f : C(Ici (0 : ℝ), ℝ)) (hf : ∀ t, f t = t) :
    ∃ F : WarpedProduct f X ≃ᵢ KCone 0 X, ∀ t x, F (WarpedProduct.mk f t x) = KCone.mk 0 t x := by
  obtain rfl : f = coneFunction := ContinuousMap.ext hf
  exact ⟨euclideanConeEquiv X, euclideanConeEquiv_mk⟩

/-- **Exercise 3.6.24** (p. 96): the spherical suspension of a length space `X` is the warped
product `[0, π] ×_f X` with `f t = sin t`. -/
theorem exercise_3_6_24 [Nonempty X] [IsLengthSpace X] (f : C(Icc 0 π, ℝ))
    (hf : ∀ t, f t = sin t) :
    ∃ F : WarpedProduct f X ≃ᵢ KCone 1 X, ∀ t x, F (WarpedProduct.mk f t x) = KCone.mk 1 t x := by
  obtain rfl : f = suspensionFunction := ContinuousMap.ext hf
  exact ⟨suspensionEquiv X, suspensionEquiv_mk⟩

/-- The cones of any curvature `κ` over length spaces are warped products, with the function
`curvatureSine κ` on the interval of the radii (addition to Exercises 3.6.23 and 3.6.24). -/
theorem exercise_3_6_23_curvature (κ : ℝ) [Nonempty X] [IsLengthSpace X] :
    ∃ F : WarpedProduct (radiusSine κ) X ≃ᵢ KCone κ X,
      ∀ r x, F (WarpedProduct.mk (radiusSine κ) r x) = KCone.mk κ r x :=
  ⟨coneEquiv κ X, coneEquiv_mk⟩

end MetricGeometry
