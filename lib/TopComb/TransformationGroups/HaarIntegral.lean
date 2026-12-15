module

public import TauCeti.RepresentationTheory.Compact.Averaging
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Haar integral on a compact group

The Haar integral of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Chapter 0, Section 3:

* `haarIntegral G : C(G, ℝ) →ₗ[ℝ] ℝ` is integration against TauCeti's normalized Haar measure
  `TauCeti.haarProb G` (`haarIntegral_eq_integral`);
* `existsUnique_haarIntegral`: it is the unique positive, normalized, left- and
  right-invariant linear functional on `C(G, ℝ)` (Theorem 0.3.1 of the book);
  `eq_haarIntegral_of_isMulLeftInvariant` proves uniqueness among left-invariant functionals,
  through the Riesz–Markov–Kakutani theorem and the uniqueness of Haar measure;
* `continuous_integral_of_compactSpace`: integrals of continuous functions over a compact space
  depend continuously on a parameter (Proposition 0.3.2);
* `hasDerivAt_integral_of_compactSpace`: differentiation under the integral sign
  (Theorem 0.3.3).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace TopComb

section Parametric

variable {X A E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Integrals over a compact space with a finite measure depend continuously on a parameter:
for continuous `f : X × A → E`, the map `a ↦ ∫ f (x, a) dμ(x)` is continuous, for an arbitrary
parameter space `A` (Proposition 0.3.2 of Bredon, *Introduction to Compact Transformation
Groups*, for the Haar measure of a compact group). -/
theorem continuous_integral_of_compactSpace (f : X × A → E) (hf : Continuous f) :
    Continuous fun a : A => ∫ x, f (x, a) ∂μ := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun a x => f (x, a)) (k := univ)
    isCompact_univ ?_ fun _ _ _ hx => absurd (mem_univ _) hx
  exact (hf.comp continuous_swap).continuousOn

/-- Differentiation under the integral sign over a compact space with a finite measure: if
`f : X × ℝ → E` and its derivative `f'` in the real variable are continuous, then
`t ↦ ∫ f (x, t) dμ(x)` has derivative `∫ f' (x, t) dμ(x)` (Theorem 0.3.3 of Bredon,
*Introduction to Compact Transformation Groups*, for the Haar measure of a compact group). -/
theorem hasDerivAt_integral_of_compactSpace (f f' : X × ℝ → E) (hf : Continuous f)
    (hf' : Continuous f') (hderiv : ∀ x t, HasDerivAt (fun s => f (x, s)) (f' (x, t)) t)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ x, f (x, s) ∂μ) (∫ x, f' (x, t) ∂μ) t := by
  -- Bound `f'` on the compact set `X × [t - 1, t + 1]`.
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := t - 1) (b := t + 1)))
    |>.exists_bound_of_continuousOn hf'.continuousOn
  have hint : ∀ g : X → E, Continuous g → Integrable g μ := fun g hg => by
    simpa only [integrableOn_univ] using
      hg.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ
  have hcont : ∀ s : ℝ, Continuous fun x => f (x, s) := fun s => by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun s x => f (x, s)) (F' := fun s x => f' (x, s)) (bound := fun _ => C)
    (s := Ioo (t - 1) (t + 1)) (x₀ := t) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hint _ (hcont s)).aestronglyMeasurable) (hint _ (hcont t))
    (hint _ (by fun_prop : Continuous fun x => f' (x, t))).aestronglyMeasurable
    (ae_of_all _ fun x s hs => hC (x, s) ⟨mem_univ _, Ioo_subset_Icc_self hs⟩)
    (integrable_const C) (ae_of_all _ fun x s _ => hderiv x s)).2

end Parametric

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The Haar integral of a compact group: integration of continuous real functions against
the normalized Haar measure `TauCeti.haarProb G` for the Borel structure of `G`. -/
noncomputable def haarIntegral : C(G, ℝ) →ₗ[ℝ] ℝ :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  (TauCeti.haarAverage G (𝕜 := ℝ) (V := ℝ)).toLinearMap

variable {G}

/-- For any Borel structure on `G`, the Haar integral is the integral against the normalized
Haar measure. -/
theorem haarIntegral_eq_integral [MeasurableSpace G] [BorelSpace G] (f : C(G, ℝ)) :
    haarIntegral G f = ∫ g, f g ∂TauCeti.haarProb G := by
  rcases ‹BorelSpace G› with ⟨h⟩
  subst h
  let : MeasurableSpace G := borel G
  exact TauCeti.haarAverage_apply G f

/-- The Haar integral of a nonnegative function is nonnegative. -/
theorem haarIntegral_nonneg (f : C(G, ℝ)) (hf : ∀ g, 0 ≤ f g) : 0 ≤ haarIntegral G f := by
  borelize G
  rw [haarIntegral_eq_integral]
  exact integral_nonneg hf

/-- The Haar integral of the constant function `1` is `1`. -/
theorem haarIntegral_one : haarIntegral G 1 = 1 := by
  borelize G
  rw [haarIntegral_eq_integral]
  simp

/-- The Haar integral is invariant under left translation of the argument. -/
theorem haarIntegral_comp_mulLeft (h : G) (f : C(G, ℝ)) :
    haarIntegral G (f.comp (ContinuousMap.mulLeft h)) = haarIntegral G f := by
  borelize G
  rw [haarIntegral_eq_integral, haarIntegral_eq_integral]
  exact integral_mul_left_eq_self f h

/-- The Haar integral is invariant under right translation of the argument. -/
theorem haarIntegral_comp_mulRight (h : G) (f : C(G, ℝ)) :
    haarIntegral G (f.comp (ContinuousMap.mulRight h)) = haarIntegral G f := by
  borelize G
  rw [haarIntegral_eq_integral, haarIntegral_eq_integral]
  exact integral_mul_right_eq_self f h

/-- **Uniqueness of the Haar integral.** A positive linear functional on `C(G, ℝ)` that is
invariant under left translations and takes the value `1` at `1` is the Haar integral. The
Riesz–Markov–Kakutani theorem represents it by a regular measure; this measure is left-invariant,
hence a multiple of the Haar measure, and the normalization fixes the multiple. -/
theorem eq_haarIntegral_of_isMulLeftInvariant [T2Space G] (I : C(G, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(G, ℝ), (∀ g, 0 ≤ f g) → 0 ≤ I f) (hone : I 1 = 1)
    (hleft : ∀ (h : G) (f : C(G, ℝ)), I (f.comp (ContinuousMap.mulLeft h)) = I f) :
    I = haarIntegral G := by
  borelize G
  let Λ : CompactlySupportedContinuousMap G ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => I f.toContinuousMap
      map_add' := fun f g => I.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => I.map_smul c f.toContinuousMap }
    (fun f hf => hpos _ fun g => hf g)
  let ν : Measure G := RealRMK.rieszMeasure Λ
  have hν : ∀ f : C(G, ℝ), ∫ g, f g ∂ν = I f := fun f =>
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  -- The Riesz measure is left-invariant.
  have hinv : ν.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    have := Measure.Regular.map (μ := ν) (Homeomorph.mulLeft h)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    rw [show (fun x => h * x) = ⇑(Homeomorph.mulLeft h) from rfl,
      ← Homeomorph.toMeasurableEquiv_coe, integral_map_equiv]
    exact (hν (f.toContinuousMap.comp (ContinuousMap.mulLeft h))).trans
      ((hleft h f.toContinuousMap).trans (hν f.toContinuousMap).symm)
  -- Hence it is a multiple of the normalized Haar measure, by the factor `1`.
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν (TauCeti.haarProb G)
  set c := Measure.haarScalarFactor ν (TauCeti.haarProb G)
  have hc : (c : ℝ) = 1 := by
    have h1 := hν 1
    rw [hone, hsmul, integral_smul_nnreal_measure] at h1
    simpa [NNReal.smul_def] using h1
  ext f
  rw [haarIntegral_eq_integral, ← hν f, hsmul, integral_smul_nnreal_measure, NNReal.smul_def,
    hc, one_smul]

/-- **The Haar integral** (Theorem 0.3.1 of Bredon, *Introduction to Compact Transformation
Groups*). On a compact Hausdorff group there is exactly one linear functional `I` on `C(G, ℝ)`
that is positive, takes the value `1` at `1`, and is invariant under right and left translations
`f ↦ f(· h)` and `f ↦ f(h⁻¹ ·)`; it is `haarIntegral G`. -/
theorem existsUnique_haarIntegral [T2Space G] :
    ∃! I : C(G, ℝ) →ₗ[ℝ] ℝ, (∀ f : C(G, ℝ), (∀ g, 0 ≤ f g) → 0 ≤ I f) ∧ I 1 = 1 ∧
      ∀ (h : G) (f : C(G, ℝ)), I (f.comp (ContinuousMap.mulRight h)) = I f ∧
        I (f.comp (ContinuousMap.mulLeft h⁻¹)) = I f := by
  refine ⟨haarIntegral G, ⟨haarIntegral_nonneg, haarIntegral_one, fun h f =>
    ⟨haarIntegral_comp_mulRight h f, haarIntegral_comp_mulLeft h⁻¹ f⟩⟩, ?_⟩
  rintro I ⟨hpos, hone, hinv⟩
  refine eq_haarIntegral_of_isMulLeftInvariant I hpos hone fun h f => ?_
  simpa using (hinv h⁻¹ f).2

end TopComb
