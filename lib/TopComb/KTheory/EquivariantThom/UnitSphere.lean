module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TopComb.KTheory.EquivariantThom.Quantization
public import TopComb.KTheory.EquivariantThom.SphereIntegrals

/-!
# The quantization of the unit sphere of a hermitian space

Let `W` be a hermitian space of dimension `d ≥ 1`. Its unit sphere `TopComb.UnitSphere W`
carries the normalized invariant measure. The kernels `Kₙ(s, t) = C(n + d - 1, d - 1) ⟪s, t⟫ⁿ` are
the kernels of the projections onto the homogeneous polynomials of degree `n` in the conjugate
coordinates of `s`.
This gives a quantization of the unit sphere over the space `TopComb.UnitSphere.ProjSpace W` of the
lines in `W`. If a group acts on `W` by unitary maps, the quantization is invariant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace Pointwise

namespace TopComb

/-- The unit sphere of a normed space, with the topology and the measure defined below. -/
def UnitSphere (W : Type) [NormedAddCommGroup W] : Type := sphere (0 : W) 1

namespace UnitSphere

variable {W : Type} [NormedAddCommGroup W]

/-- The vector of a point of the unit sphere. -/
@[coe]
def toVec (s : UnitSphere W) : W := Subtype.val s

instance : CoeOut (UnitSphere W) W := ⟨toVec⟩

instance : TopologicalSpace (UnitSphere W) := inferInstanceAs (TopologicalSpace (sphere (0 : W) 1))

instance : T2Space (UnitSphere W) := inferInstanceAs (T2Space (sphere (0 : W) 1))

theorem continuous_coe : Continuous fun s : UnitSphere W ↦ (s : W) := continuous_subtype_val

@[ext]
theorem ext {s t : UnitSphere W} (h : (s : W) = t) : s = t := Subtype.ext h

theorem norm_coe (s : UnitSphere W) : ‖(s : W)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2

/-- A unit vector as a point of the unit sphere. -/
def mk (w : W) (h : ‖w‖ = 1) : UnitSphere W := ⟨w, mem_sphere_zero_iff_norm.2 h⟩

/-! ### The measure -/

section Measure

variable [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

variable (W) in
/-- The Borel sets of the space `W`. -/
@[instance_reducible]
def borelSpace : MeasurableSpace W := borel W

attribute [local instance] borelSpace

/-- The Borel sets of `W` form the Borel structure of `W`. -/
local instance : BorelSpace W := ⟨rfl⟩

instance : CompactSpace (UnitSphere W) := inferInstanceAs (CompactSpace (sphere (0 : W) 1))

instance : MeasurableSpace (UnitSphere W) := inferInstanceAs (MeasurableSpace (sphere (0 : W) 1))

variable (W) in
/-- The measure on the unit sphere given by the Haar measure of `W`. -/
def sphereMeasure : Measure (UnitSphere W) := (Measure.addHaar : Measure W).toSphere

theorem sphereMeasure_apply {A : Set (UnitSphere W)} (hA : MeasurableSet A) :
    sphereMeasure W A = Module.finrank ℝ W *
      (Measure.addHaar : Measure W) (Set.Ioo (0 : ℝ) 1 • ((fun s : UnitSphere W ↦ (s : W)) '' A)) :=
  Measure.toSphere_apply' _ hA

/-- The normalized invariant measure on the unit sphere. -/
instance : MeasureSpace (UnitSphere W) where
  volume := (sphereMeasure W Set.univ)⁻¹ • sphereMeasure W

instance [Nontrivial W] : CompactProbabilitySpace (UnitSphere W) where
  toBorelSpace := inferInstanceAs (BorelSpace (sphere (0 : W) 1))
  toSecondCountableTopology :=
    have : ProperSpace W := FiniteDimensional.proper ℂ W
    inferInstanceAs (SecondCountableTopology (sphere (0 : W) 1))
  toIsProbabilityMeasure := ⟨by
    have h0 : sphereMeasure W Set.univ ≠ 0 :=
      (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
    have h1 : sphereMeasure W Set.univ ≠ ⊤ := measure_ne_top (Measure.toSphere _) _
    exact ENNReal.inv_mul_cancel h0 h1⟩

theorem measurePreserving_addHaar (e : W ≃ₗᵢ[ℂ] W) :
    MeasurePreserving e (Measure.addHaar : Measure W) Measure.addHaar := by
  let μ : Measure W := Measure.addHaar
  let ν : Measure W := μ.map e
  have : ν.IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  have h1 : ν = Measure.addHaarScalarFactor ν μ • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  have h2 : ν (ball 0 1) = μ (ball 0 1) := by
    have h3 : e ⁻¹' ball 0 1 = ball 0 1 := by
      ext w
      simp
    change μ.map e _ = _
    rw [Measure.map_apply e.continuous.measurable measurableSet_ball, h3]
  refine ⟨e.continuous.measurable, ?_⟩
  change ν = μ
  have h4 : (Measure.addHaarScalarFactor ν μ : ENNReal) = 1 := by
    have h5 := h2
    rw [h1] at h5
    have h6 : (Measure.addHaarScalarFactor ν μ : ENNReal) * μ (ball 0 1) = 1 * μ (ball 0 1) := by
      rw [one_mul]
      exact h5
    exact (ENNReal.mul_left_inj (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne).1 h6
  rw [h1, ENNReal.coe_eq_one.1 h4, one_smul]

/-- The map of the unit sphere given by a unitary map. -/
def mapSphere (e : W ≃ₗᵢ[ℂ] W) (s : UnitSphere W) : UnitSphere W :=
  mk (e s) (by rw [e.norm_map, norm_coe])

omit [FiniteDimensional ℂ W] in
theorem continuous_mapSphere (e : W ≃ₗᵢ[ℂ] W) : Continuous (mapSphere e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _

/-- The measure of the unit sphere is invariant under unitary maps. -/
theorem measurePreserving_mapSphere (e : W ≃ₗᵢ[ℂ] W) : MeasurePreserving (mapSphere e) := by
  have : BorelSpace (UnitSphere W) := inferInstanceAs (BorelSpace (sphere (0 : W) 1))
  have hm : Measurable (mapSphere e) := (continuous_mapSphere e).measurable
  suffices h : MeasurePreserving (mapSphere e) (sphereMeasure W) (sphereMeasure W) from
    h.smul_measure _
  refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm hA, sphereMeasure_apply hA, sphereMeasure_apply (hm hA)]
  congr 1
  have h1 := (measurePreserving_addHaar e).measure_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (Set.Ioo (0 : ℝ) 1 • ((fun s : UnitSphere W ↦ (s : W)) '' A))
  refine Eq.trans (congrArg _ ?_) h1
  ext w
  constructor
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨mapSphere e s, hs, rfl⟩,
      ((e.toLinearEquiv.restrictScalars ℝ).map_smul r _).symm⟩
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, h⟩
    refine ⟨r, hr, _, ⟨mapSphere e.symm s, ?_, rfl⟩, e.injective ?_⟩
    · have : mapSphere e (mapSphere e.symm s) = s := ext (e.apply_symm_apply _)
      change mapSphere e (mapSphere e.symm s) ∈ A
      rwa [this]
    · refine Eq.trans ?_ h
      refine ((e.toLinearEquiv.restrictScalars ℝ).map_smul r _).trans ?_
      exact congrArg (r • ·) (e.apply_symm_apply _)

end Measure

/-! ### The integrals of monomials -/

section Monomials

variable [InnerProductSpace ℂ W]

variable (W) in
/-- The dimension of the projective space of the lines in `W`. -/
def projDim : ℕ := Module.finrank ℂ W - 1

variable (W) in
/-- The number `C(n + d - 1, d - 1)`, the dimension of the space of homogeneous polynomials of
degree `n` in `d` variables. -/
def polyDim (n : ℕ) : ℕ := (n + projDim W).choose (projDim W)

omit [InnerProductSpace ℂ W] in
theorem polyDim_pos [InnerProductSpace ℂ W] (n : ℕ) : 0 < polyDim W n :=
  Nat.choose_pos (Nat.le_add_left _ _)

variable [FiniteDimensional ℂ W] {ι : Type*} [Fintype ι]

/-- The monomial `∏ᵢ xᵢ ^ αᵢ` in the coordinates of an orthonormal basis. -/
def coordMonomial (b : OrthonormalBasis ι ℂ W) (α : ι → ℕ) (s : UnitSphere W) : ℂ :=
  ∏ i, b.repr (s : W) i ^ α i

omit [FiniteDimensional ℂ W] in
theorem continuous_coordMonomial (b : OrthonormalBasis ι ℂ W) (α : ι → ℕ) :
    Continuous (coordMonomial b α) :=
  continuous_finsetProd _ fun i _ ↦ (((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ]
    ℂ).continuous.comp b.repr.continuous).comp continuous_coe).pow _

/-- **Orthogonality of the monomials** of degree `n` on the unit sphere. -/
theorem integral_conj_monomial_mul [Nontrivial W] [DecidableEq (ι → ℕ)] (b : OrthonormalBasis ι ℂ W)
    {n : ℕ} {α β : ι → ℕ} (hα : ∑ i, α i = n) (hβ : ∑ i, β i = n) :
    ∫ s, conj (coordMonomial b α s) * coordMonomial b β s =
      if α = β then ((polyDim W n : ℂ) * Nat.multinomial Finset.univ α)⁻¹ else 0 := by
  let := borelSpace W
  have : BorelSpace W := ⟨rfl⟩
  obtain ⟨c, hc, h⟩ := SphereIntegrals.integral_sphere_monomials (Measure.addHaar : Measure W) b
  let κ : ℝ := ((sphereMeasure W Set.univ)⁻¹).toReal
  have h1 (α β : ι → ℕ) (hαβ : ∑ i, α i = ∑ i, β i) :
      ∫ s, conj (coordMonomial b α s) * coordMonomial b β s = if α = β then
        κ * (c * (∏ i, ((α i).factorial : ℂ)) /
          ((∑ i, α i + Fintype.card ι - 1).factorial : ℂ)) else 0 := by
    have h2 : ∫ s, conj (coordMonomial b α s) * coordMonomial b β s =
        κ • ∫ s, conj (coordMonomial b α s) * coordMonomial b β s ∂sphereMeasure W :=
      integral_smul_measure _ _
    have h3 : ∫ s, conj (coordMonomial b α s) * coordMonomial b β s ∂sphereMeasure W =
        ∫ s : sphere (0 : W) 1, SphereIntegrals.bimonomial b α β s ∂Measure.addHaar.toSphere := by
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      change conj (∏ i, _) * ∏ i, _ = ∏ i, _
      rw [map_prod, ← Finset.prod_mul_distrib]
      simp only [map_pow]
      rfl
    rw [h2, h3, h α β hαβ]
    split_ifs
    · rfl
    · exact smul_zero _
  -- the normalization
  have hd : Fintype.card ι - 1 = projDim W := by
    rw [projDim, Module.finrank_eq_card_basis b.toBasis]
  have hd0 : 0 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact Module.finrank_pos
  have h4 : (κ : ℂ) * c = (projDim W).factorial := by
    have h5 := h1 0 0 rfl
    have h6 : ((projDim W).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp only [coordMonomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, map_one, mul_one,
      integral_const, probReal_univ, one_smul, ite_true, Finset.sum_const_zero, zero_add, hd,
      Nat.factorial_zero, Nat.cast_one] at h5
    field_simp at h5
    exact h5.symm
  rw [h1 α β (hα.trans hβ.symm)]
  refine if_congr Iff.rfl ?_ rfl
  rw [hα, mul_div_assoc', ← mul_assoc, h4, Nat.add_sub_assoc hd0, hd]
  have h7 := Nat.multinomial_spec Finset.univ α
  rw [hα] at h7
  have h8 := Nat.add_choose_mul_factorial_mul_factorial n (projDim W)
  have h9 : ((polyDim W n : ℂ) * n.factorial * (projDim W).factorial) =
      (n + projDim W).factorial := by
    rw [polyDim]
    exact_mod_cast h8
  have h10 : (∏ i, ((α i).factorial : ℂ)) * Nat.multinomial Finset.univ α = n.factorial := by
    exact_mod_cast h7
  have e1 : ((n + projDim W).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  refine eq_inv_of_mul_eq_one_left ?_
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq e1, ← h9, ← h10]
  ring

omit [FiniteDimensional ℂ W] in
/-- The kernel given by the monomials of degree `n` is a multiple of a power of the hermitian
product. -/
theorem sum_monomials (b : OrthonormalBasis ι ℂ W) (n : ℕ) [DecidableEq ι] (s t : UnitSphere W) :
    ∑ α ∈ Finset.univ.piAntidiag n, conj (coordMonomial b α s) *
      ((polyDim W n * Nat.multinomial Finset.univ α : ℂ) * coordMonomial b α t) =
        polyDim W n * ⟪(s : W), (t : W)⟫_ℂ ^ n := by
  have h : ⟪(s : W), (t : W)⟫_ℂ = ∑ i, conj (b.repr (s : W) i) * b.repr (t : W) i := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [coordMonomial, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
  ring

end Monomials

end UnitSphere

end TopComb
