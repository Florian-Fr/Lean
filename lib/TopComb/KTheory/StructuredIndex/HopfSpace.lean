module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.KTheory.EquivariantThom.LineBundles
public import TopComb.KTheory.StructuredIndex.PoleSpheres
public import TopComb.KTheory.StructuredIndex.QuantizationSymmetry

/-!
# The hermitian space of the equivariant quaternionic Hopf map

Let `W = ℂ⁴` with the involution `diag(1, 1, -1, -1)`, written as an action of the group
`TopComb.TwoGroup` of order two, and with the quaternionic structure
`j(s₀, s₁, s₂, s₃) = (-s̄₁, s̄₀, -s̄₃, s̄₂)`. The map `j` commutes with the involution. On the unit
sphere of `W` it preserves the measure and conjugates the kernels
`C(n + 3, 3) ⟪s, t⟫ⁿ`, so that it is a conjugate symmetry of the quantization
(`TopComb.HopfSpace.symmetry`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace Pointwise

namespace TopComb

/-! ### Real isometries of the unit sphere -/

namespace UnitSphere

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

attribute [local instance] borelSpace

/-- The Borel sets of `W` form the Borel structure of `W`. -/
local instance : BorelSpace W := ⟨rfl⟩

theorem measurePreserving_addHaar_real (e : W ≃ₗᵢ[ℝ] W) :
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

/-- The homeomorphism of the unit sphere given by a real-linear isometry. -/
def realIsometry (e : W ≃ₗᵢ[ℝ] W) : UnitSphere W ≃ₜ UnitSphere W where
  toFun s := mk (e s) (by rw [e.norm_map, norm_coe])
  invFun s := mk (e.symm s) (by rw [e.symm.norm_map, norm_coe])
  left_inv s := ext (e.symm_apply_apply _)
  right_inv s := ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℂ W] in
theorem coe_realIsometry (e : W ≃ₗᵢ[ℝ] W) (s : UnitSphere W) :
    (realIsometry e s : W) = e s := rfl

omit [FiniteDimensional ℂ W] in
theorem coe_realIsometry_symm (e : W ≃ₗᵢ[ℝ] W) (s : UnitSphere W) :
    ((realIsometry e).symm s : W) = e.symm s := rfl

/-- The measure of the unit sphere is invariant under real-linear isometries. -/
theorem measurePreserving_realIsometry (e : W ≃ₗᵢ[ℝ] W) : MeasurePreserving (realIsometry e) := by
  have : BorelSpace (UnitSphere W) := inferInstanceAs (BorelSpace (sphere (0 : W) 1))
  have hm : Measurable (realIsometry e) := (realIsometry e).continuous.measurable
  suffices h : MeasurePreserving (realIsometry e) (sphereMeasure W) (sphereMeasure W) from
    h.smul_measure _
  refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm hA, sphereMeasure_apply hA, sphereMeasure_apply (hm hA)]
  congr 1
  have h1 := (measurePreserving_addHaar_real e).measure_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (Set.Ioo (0 : ℝ) 1 • ((fun s : UnitSphere W ↦ (s : W)) '' A))
  refine Eq.trans (congrArg _ ?_) h1
  ext w
  constructor
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨realIsometry e s, hs, rfl⟩, (e.map_smul r _).symm⟩
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, h⟩
    refine ⟨r, hr, _, ⟨(realIsometry e).symm s, ?_, rfl⟩, e.injective ?_⟩
    · change realIsometry e ((realIsometry e).symm s) ∈ A
      rwa [Homeomorph.apply_symm_apply]
    · refine Eq.trans ?_ h
      exact (e.map_smul r _).trans (congrArg (r • ·) (e.apply_symm_apply _))

end UnitSphere

/-! ### The group of order two -/

/-- The group of order two, as a copy of `ℤˣ`. The type does not inherit the actions of the units of
the integers on abelian groups. -/
def TwoGroup : Type := ℤˣ

namespace TwoGroup

instance : CommGroup TwoGroup := inferInstanceAs (CommGroup ℤˣ)

instance : Finite TwoGroup := inferInstanceAs (Finite ℤˣ)

instance : DecidableEq TwoGroup := inferInstanceAs (DecidableEq ℤˣ)

/-- The isomorphism with the units of the integers. -/
def sign : TwoGroup →* ℤˣ := MonoidHom.id ℤˣ

/-- The nontrivial element. -/
def gen : TwoGroup := (-1 : ℤˣ)

theorem sign_gen : sign gen = -1 := rfl

theorem gen_ne_one : gen ≠ 1 := show (-1 : ℤˣ) ≠ 1 by decide

theorem gen_mul_gen : gen * gen = 1 := rfl

theorem eq_one_or (g : TwoGroup) : g = 1 ∨ g = gen := Int.units_eq_one_or g

end TwoGroup

instance (E : Type*) [NormedAddCommGroup E] : MulAction TwoGroup (PoleSphere E) :=
  MulAction.compHom _ TwoGroup.sign

theorem PoleSphere.twoGroup_smul {E : Type*} [NormedAddCommGroup E] (g : TwoGroup)
    (p : PoleSphere E) : g • p = g.sign • p := rfl

instance (E : Type*) [NormedAddCommGroup E] : ContinuousConstSMul TwoGroup (PoleSphere E) where
  continuous_const_smul g := continuous_const_smul (Γ := ℤˣ) (T := PoleSphere E) g.sign

theorem PoleSphere.twoGroup_smul_plusPole {E : Type*} [NormedAddCommGroup E] (g : TwoGroup) :
    g • plusPole E = plusPole E := smul_plusPole g.sign

theorem PoleSphere.twoGroup_smul_minusPole {E : Type*} [NormedAddCommGroup E] (g : TwoGroup) :
    g • minusPole E = minusPole E := smul_minusPole g.sign

/-! ### The space `W` -/

/-- The hermitian space `ℂ⁴` with the involution `diag(1, 1, -1, -1)`. -/
def HopfSpace : Type := EuclideanSpace ℂ (Fin 4)

namespace HopfSpace

open UnitSphere

instance : NormedAddCommGroup HopfSpace :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 4)))

instance : InnerProductSpace ℂ HopfSpace :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 4)))

instance : FiniteDimensional ℂ HopfSpace :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 4)))

instance : Nontrivial HopfSpace := inferInstanceAs (Nontrivial (EuclideanSpace ℂ (Fin 4)))

/-- The coordinates of a vector. -/
def coord (w : HopfSpace) (i : Fin 4) : ℂ := WithLp.ofLp (p := 2) w i

/-- The vector with the given coordinates. -/
def ofCoord (f : Fin 4 → ℂ) : HopfSpace := WithLp.toLp 2 f

@[simp]
theorem coord_ofCoord (f : Fin 4 → ℂ) (i : Fin 4) : (ofCoord f).coord i = f i := rfl

@[ext]
theorem ext {v w : HopfSpace} (h : ∀ i, v.coord i = w.coord i) : v = w :=
  WithLp.ofLp_injective 2 (funext h)

@[simp]
theorem coord_add (v w : HopfSpace) (i : Fin 4) : (v + w).coord i = v.coord i + w.coord i := rfl

@[simp]
theorem coord_smul (c : ℂ) (w : HopfSpace) (i : Fin 4) : (c • w).coord i = c * w.coord i := rfl

@[simp]
theorem coord_zero (i : Fin 4) : (0 : HopfSpace).coord i = 0 := rfl

@[simp]
theorem coord_neg (w : HopfSpace) (i : Fin 4) : (-w).coord i = -w.coord i := rfl

theorem continuous_coord (i : Fin 4) : Continuous fun w : HopfSpace ↦ w.coord i :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).continuous

theorem inner_eq (v w : HopfSpace) :
    ⟪v, w⟫_ℂ = ∑ i, conj (v.coord i) * w.coord i := by
  have h : ⟪v, w⟫_ℂ = ∑ i, ⟪v.coord i, w.coord i⟫_ℂ := PiLp.inner_apply _ _
  rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The eigenvalues `(1, 1, g, g)` of the element `g` of the group of order two. -/
def weight (g : TwoGroup) (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else ((g.sign : ℤ) : ℂ)

theorem weight_one (i : Fin 4) : weight 1 i = 1 := by simp [weight]

theorem weight_mul (g h : TwoGroup) (i : Fin 4) : weight (g * h) i = weight g i * weight h i := by
  unfold weight
  split_ifs <;> simp

theorem conj_weight (g : TwoGroup) (i : Fin 4) : conj (weight g i) = weight g i := by
  unfold weight
  split_ifs <;> simp

theorem weight_mul_self (g : TwoGroup) (i : Fin 4) : weight g i * weight g i = 1 := by
  rw [← weight_mul, show g * g = 1 from Int.units_mul_self g, weight_one]

instance : DistribMulAction TwoGroup HopfSpace where
  smul g w := ofCoord fun i ↦ weight g i * w.coord i
  one_smul w := ext fun i ↦ by
    change weight 1 i * w.coord i = _
    rw [weight_one, one_mul]
  mul_smul g h w := ext fun i ↦ by
    change weight (g * h) i * w.coord i = weight g i * (weight h i * w.coord i)
    rw [weight_mul, mul_assoc]
  smul_zero g := ext fun i ↦ mul_zero _
  smul_add g v w := ext fun i ↦ mul_add _ _ _

@[simp]
theorem coord_units_smul (g : TwoGroup) (w : HopfSpace) (i : Fin 4) :
    (g • w).coord i = weight g i * w.coord i := rfl

instance : SMulCommClass TwoGroup ℂ HopfSpace where
  smul_comm _ _ _ := ext fun _ ↦ mul_left_comm _ _ _

theorem inner_units_smul (g : TwoGroup) (v w : HopfSpace) : ⟪g • v, g • w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [inner_eq, inner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coord_units_smul, coord_units_smul, map_mul, conj_weight, mul_mul_mul_comm, weight_mul_self,
    one_mul]

instance : IsIsometricSMul TwoGroup HopfSpace where
  isometry_smul g := by
    refine Isometry.of_dist_eq fun v w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, @norm_eq_sqrt_re_inner ℂ, inner_units_smul,
      ← @norm_eq_sqrt_re_inner ℂ]

/-! ### The quaternionic structure -/

/-- The coordinates of `j(w)`. -/
def quatFun (w : HopfSpace) : Fin 4 → ℂ :=
  ![-conj (w.coord 1), conj (w.coord 0), -conj (w.coord 3), conj (w.coord 2)]

/-- The quaternionic structure `j` of `W`. -/
def quat (w : HopfSpace) : HopfSpace := ofCoord w.quatFun

theorem coord_quat (w : HopfSpace) (i : Fin 4) : w.quat.coord i = w.quatFun i := rfl

theorem quat_quat (w : HopfSpace) : w.quat.quat = -w := by
  ext i
  rw [coord_quat, coord_neg]
  fin_cases i <;> simp [quatFun, coord_quat]

theorem inner_quat_quat (v w : HopfSpace) : ⟪v.quat, w.quat⟫_ℂ = conj ⟪v, w⟫_ℂ := by
  rw [inner_eq, inner_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [coord_quat, quatFun, Matrix.cons_val, map_add, map_mul, map_neg, Complex.conj_conj]
  ring

theorem inner_quat_self (w : HopfSpace) : ⟪w, w.quat⟫_ℂ = 0 := by
  rw [inner_eq, Fin.sum_univ_four]
  simp only [coord_quat, quatFun, Matrix.cons_val]
  ring

theorem quat_units_smul (g : TwoGroup) (w : HopfSpace) : (g • w).quat = g • w.quat := by
  ext i
  rw [coord_quat, coord_units_smul, coord_quat]
  fin_cases i <;> simp [quatFun, weight]

/-- The quaternionic structure as a real-linear isometry. -/
def quatIsometry : HopfSpace ≃ₗᵢ[ℝ] HopfSpace where
  toFun := quat
  invFun w := -w.quat
  left_inv w := by
    change -w.quat.quat = w
    rw [quat_quat, neg_neg]
  right_inv w := by
    have h : (-w.quat).quat = -w.quat.quat := by
      ext i
      rw [coord_quat, coord_neg, coord_quat]
      fin_cases i <;> simp [quatFun]
    rw [h, quat_quat, neg_neg]
  map_add' v w := by
    ext i
    rw [coord_add, coord_quat, coord_quat, coord_quat]
    fin_cases i <;> simp [quatFun] <;> ring
  map_smul' r w := by
    ext i
    have h (v : HopfSpace) (i) : (r • v).coord i = r * v.coord i := by
      rw [show (r • v : HopfSpace) = (r : ℂ) • v from (Complex.coe_smul r v).symm, coord_smul]
    rw [RingHom.id_apply, h, coord_quat, coord_quat]
    fin_cases i <;> simp [quatFun, h]
  norm_map' w := by
    change ‖w.quat‖ = ‖w‖
    rw [@norm_eq_sqrt_re_inner ℂ, inner_quat_quat, RCLike.conj_re, ← @norm_eq_sqrt_re_inner ℂ]

/-- **The quaternionic structure on the unit sphere** as a conjugate symmetry of the
quantization. -/
def symmetry : Quantization.ConjSymmetry (UnitSphere HopfSpace) where
  toHomeomorph := realIsometry quatIsometry
  measurePreserving := measurePreserving_realIsometry _
  kernel_conj n s t := by
    rw [kernel_eq, kernel_eq, map_mul, map_pow, map_natCast]
    exact congrArg (fun z : ℂ ↦ (polyDim HopfSpace n : ℂ) * z ^ n) (inner_quat_quat _ _)
  mon_square n k s := by
    have h : (((realIsometry quatIsometry).symm ((realIsometry quatIsometry).symm s) :
        UnitSphere HopfSpace) : HopfSpace) = (-1 : ℂ) • (s : HopfSpace) := by
      change -(-(s : HopfSpace).quat).quat = _
      have h1 := quatIsometry.map_neg (s : HopfSpace).quat
      change (-(s : HopfSpace).quat).quat = -(s : HopfSpace).quat.quat at h1
      rw [h1, neg_neg, quat_quat, neg_one_smul]
    change conj _ = _ * conj _
    rw [EquivariantThom.coordMonomial_of_eq_smul h, map_mul, map_pow, map_neg, map_one]

theorem symmetry_smul (g : TwoGroup) (s : UnitSphere HopfSpace) :
    symmetry.toHomeomorph (g • s) = g • symmetry.toHomeomorph s :=
  UnitSphere.ext (quat_units_smul g s)

end HopfSpace

end TopComb
