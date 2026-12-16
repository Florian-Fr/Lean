module

public import TopComb.TransformationGroups.HaarIntegral

/-!
# Integral operators with a kernel `h(xy⁻¹)` on a compact group

Lemma 0.4.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972). For a compact group `G`, a continuous `h : G → ℝ` and a real normed space `E` (the book
takes `E = ℝⁿ`), the operator

  `(K f)(x) = ∫ h(x y⁻¹) f(y) dy`

on `C(G, E)`, integrating against the normalized Haar measure `TauCeti.haarProb G`, commutes with
the right translations `(R_y f)(x) = f(x y)`, with composition `f ↦ A ∘ f` by a continuous linear
`A : E →L[ℝ] E`, and, when `h` is a class function, with the left translations
`(L_y f)(x) = f(y⁻¹ x)`.

* `kernelOperator h : C(G, E) →ₗ[ℝ] C(G, E)` and `kernelOperator_apply`;
* `kernelOperator_comp_mulRight`, `kernelOperator_comp_clm` and `kernelOperator_comp_mulLeft`:
  the three commutation rules of Lemma 0.4.1.
-/

@[expose] public section

open MeasureTheory

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous function on a compact group is integrable for its normalized Haar measure. -/
theorem integrable_haarProb {F : Type*} [NormedAddCommGroup F] {f : G → F} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb G) := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact' (μ := TauCeti.haarProb G) isCompact_univ
      MeasurableSet.univ

/-- **The integral operator with kernel `h(x y⁻¹)`** on `C(G, E)`: `(K f)(x) = ∫ h(x y⁻¹) f(y) dy`
for the normalized Haar measure. -/
noncomputable def kernelOperator (h : C(G, ℝ)) : C(G, E) →ₗ[ℝ] C(G, E) where
  toFun f := ⟨fun x => ∫ y, h (x * y⁻¹) • f y ∂TauCeti.haarProb G,
    continuous_integral_of_compactSpace (fun p : G × G => h (p.2 * p.1⁻¹) • f p.1)
      (by fun_prop)⟩
  map_add' f g := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, smul_add]
    exact integral_add (integrable_haarProb (by fun_prop)) (integrable_haarProb (by fun_prop))
  map_smul' c f := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply,
      smul_comm (h _) c]
    exact integral_smul c _

/-- The value of the kernel operator: `(K f)(x) = ∫ h(x y⁻¹) f(y) dy`. -/
theorem kernelOperator_apply (h : C(G, ℝ)) (f : C(G, E)) (x : G) :
    kernelOperator h f x = ∫ y, h (x * y⁻¹) • f y ∂TauCeti.haarProb G :=
  rfl

/-- **Lemma 0.4.1, right translations**: the kernel operator commutes with right translation,
`K (R_y f) = R_y (K f)` where `(R_y f)(x) = f(x y)`. See Bredon, *Introduction to Compact
Transformation Groups*, Lemma 0.4.1 (p. 16). -/
theorem kernelOperator_comp_mulRight (h : C(G, ℝ)) (y : G) (f : C(G, E)) :
    kernelOperator h (f.comp (ContinuousMap.mulRight y)) =
      (kernelOperator h f).comp (ContinuousMap.mulRight y) := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulRight, kernelOperator_apply]
  rw [← integral_mul_right_eq_self (fun z => h (x * y * z⁻¹) • f z) y]
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- **Lemma 0.4.1, linear maps**: the kernel operator commutes with composition by a continuous
linear map `A`, `K (A ∘ f) = A ∘ K f`. See Bredon, *Introduction to Compact Transformation
Groups*, Lemma 0.4.1 (p. 16). -/
theorem kernelOperator_comp_clm [CompleteSpace E] (h : C(G, ℝ)) (A : E →L[ℝ] E) (f : C(G, E)) :
    kernelOperator h ((A : C(E, E)).comp f) = (A : C(E, E)).comp (kernelOperator h f) := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, kernelOperator_apply]
  rw [← A.integral_comp_comm (integrable_haarProb (by fun_prop))]
  simp only [map_smul]

/-- **Lemma 0.4.1, left translations**: if `h` is a class function, `h(y x y⁻¹) = h(x)`, the
kernel operator commutes with left translation, `K (L_y f) = L_y (K f)` where
`(L_y f)(x) = f(y⁻¹ x)`. See Bredon, *Introduction to Compact Transformation Groups*,
Lemma 0.4.1 (p. 16). -/
theorem kernelOperator_comp_mulLeft (h : C(G, ℝ)) (hconj : ∀ x y : G, h (y * x * y⁻¹) = h x)
    (y : G) (f : C(G, E)) :
    kernelOperator h (f.comp (ContinuousMap.mulLeft y⁻¹)) =
      (kernelOperator h f).comp (ContinuousMap.mulLeft y⁻¹) := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, kernelOperator_apply]
  rw [← integral_mul_left_eq_self (fun z => h (y⁻¹ * x * z⁻¹) • f z) y⁻¹]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  congr 1
  rw [← hconj (x * z⁻¹) y⁻¹]
  group

end TopComb
