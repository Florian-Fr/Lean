module

public import TopComb.CechBorel.InvolutionExamples.SymmetricUnitaryColumn
public import TopComb.CechBorel.FixedPointExercises.RealProjectiveCohomology
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# The symmetric space `SU(3)/SO(3)`

The subgroup `SO(3)` of `SU(3)` is the fixed point set of the complex conjugation `A ↦ Ā`, and
`A SO(3) ↦ Ā SO(3)` is the canonical involution of the symmetric space `SU(3)/SO(3)`.

* `TopComb.realSpecialUnitary`: the subgroup of the matrices fixed by the conjugation;
  `TopComb.range_specialOrthogonalHom`: this is the image of `SO(3)`.
* `TopComb.quotientSymmetricHomeomorph`: the map `A SO(3) ↦ A Aᵀ` is a homeomorphism of
  `SU(3)/SO(3)` and the space of the symmetric matrices in `SU(3)`.
* `TopComb.contMDiff_canonicalInvolution`: the canonical involution is smooth.
* `TopComb.fixedConjHomeomorph`: the fixed point set of the canonical involution is the disjoint
  union of a point and a real projective plane.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.8 (p. 414).
-/

@[expose] public section

noncomputable section

open Matrix Metric Function Module MulAction Set Manifold
open TauCeti (RealProjectiveSpace)
open scoped ContDiff

namespace TopComb

/-- The group `SU(3)`. -/
local notation "G₃" => specialUnitaryGroup (Fin 3) ℂ

/-- **The subgroup `SO(3)` of `SU(3)`**: the matrices with `Ā = A`. -/
def realSpecialUnitary : Subgroup G₃ := specialUnitaryConj.eqLocus (.id _)

theorem mem_realSpecialUnitary {A : G₃} : A ∈ realSpecialUnitary ↔ specialUnitaryConj A = A :=
  Iff.rfl

theorem isClosed_realSpecialUnitary : IsClosed (realSpecialUnitary : Set G₃) :=
  isClosed_eq continuous_specialUnitaryConj continuous_id

/-- The inclusion `SO(3) → SU(3)`. -/
def specialOrthogonalHom : specialOrthogonalGroup (Fin 3) ℝ →* G₃ where
  toFun A := ⟨A.1.map Complex.ofRealHom, by
    obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 A.2
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ ↦ B.map Complex.ofRealHom)
        (mem_orthogonalGroup_iff (Fin 3) ℝ |>.1 h1)
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
      refine Eq.trans (congrArg (A.1.map Complex.ofRealHom * ·) ?_) h
      ext i j
      exact Complex.conj_ofReal _
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h2, map_one]⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

/-- **The real matrices in `SU(3)`** are the image of `SO(3)`. -/
theorem range_specialOrthogonalHom : specialOrthogonalHom.range = realSpecialUnitary := by
  ext A
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨B, rfl⟩
    refine Subtype.ext ?_
    ext i j
    exact Complex.conj_ofReal _
  · have hA : (A.1.map Complex.re).map Complex.ofRealHom = A.1 := by
      ext i j
      exact Complex.conj_eq_iff_re.1 (congrFun₂ (congrArg Subtype.val h) i j)
    obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 A.2
    refine ⟨⟨A.1.map Complex.re, mem_specialOrthogonalGroup_iff.2
      ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_, ?_⟩⟩, Subtype.ext hA⟩
    · refine Matrix.map_injective Complex.ofReal_injective ?_
      have h3 := mem_unitaryGroup_iff.1 h1
      change ((A.1.map Complex.re) * star (A.1.map Complex.re)).map Complex.ofRealHom =
        (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofRealHom
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hA, ← h3]
      congr 1
      ext i j
      exact (congrFun₂ hA j i).trans (congrFun₂ (congrArg Subtype.val h) j i).symm
    · refine Complex.ofReal_injective ?_
      change Complex.ofRealHom _ = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, h2, Complex.ofReal_one]

/-- The matrix `A Aᵀ`. -/
def symmetricSquare (A : G₃) : SymmetricUnitary :=
  ⟨A * (specialUnitaryConj A)⁻¹, by
    have h : (A * (specialUnitaryConj A)⁻¹).1 = A.1 * A.1ᵀ := by
      refine congrArg (A.1 * ·) ?_
      ext i j
      exact Complex.conj_conj _
    rw [h, transpose_mul, transpose_transpose]⟩

theorem coe_symmetricSquare (A : G₃) : (symmetricSquare A).1.1 = A.1 * A.1ᵀ := by
  refine congrArg (A.1 * ·) ?_
  ext i j
  exact Complex.conj_conj _

theorem continuous_symmetricSquare : Continuous symmetricSquare :=
  (continuous_id.mul continuous_specialUnitaryConj.inv).subtype_mk _

theorem symmetricSquare_eq_iff (A B : G₃) :
    symmetricSquare A = symmetricSquare B ↔ A⁻¹ * B ∈ realSpecialUnitary := by
  rw [mem_realSpecialUnitary, map_mul, map_inv, Subtype.ext_iff]
  change A * (specialUnitaryConj A)⁻¹ = B * (specialUnitaryConj B)⁻¹ ↔ _
  constructor
  · intro h
    calc (specialUnitaryConj A)⁻¹ * specialUnitaryConj B
        = A⁻¹ * (A * (specialUnitaryConj A)⁻¹) * specialUnitaryConj B := by group
      _ = A⁻¹ * B := by rw [h]; group
  · intro h
    calc A * (specialUnitaryConj A)⁻¹
        = A * ((specialUnitaryConj A)⁻¹ * specialUnitaryConj B) * (specialUnitaryConj B)⁻¹ := by
          group
      _ = B * (specialUnitaryConj B)⁻¹ := by rw [show _ = _ from h]; group

theorem star_symmetricUnitary (S : SymmetricUnitary) : star S.1.1 = S.1.1.map (starRingEnd ℂ) := by
  conv_rhs => rw [← S.2]
  rfl

/-- **Symmetric unitary matrices are of the form** `A Aᵀ`, by the parametrization
`TopComb.cylinderPoint` and `S_t = S_u S_uᵀ` for `u = √((1 + t)/2)`. -/
theorem surjective_symmetricSquare : Surjective symmetricSquare := fun S ↦ by
  obtain ⟨t, z, s, rfl⟩ := exists_cylinderPoint S
  obtain ⟨u, hu⟩ : ∃ u : unitInterval, 2 * (u : ℝ) ^ 2 = 1 + t :=
    ⟨⟨√((1 + t) / 2), Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by linarith [t.2.2])⟩, by
      rw [Real.sq_sqrt (by linarith [t.2.1])]
      ring⟩
  have hv : √(1 - (t : ℝ) ^ 2) = 2 * u * √(1 - (u : ℝ) ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith [t.2.1, t.2.2])
      (mul_nonneg (mul_nonneg two_pos.le u.2.1) (Real.sqrt_nonneg _)), mul_mul_mul_comm,
      Real.mul_self_sqrt (by nlinarith [u.2.1, u.2.2])]
    linear_combination (2 * (u : ℝ) ^ 2 - 1 + t) * hu
  have h : (arcMatrix t).1.1 = (arcMatrix u).1.1 * (arcMatrix u).1.1ᵀ := by
    have hu' : 2 * ((u : ℝ) : ℂ) ^ 2 = 1 + (t : ℝ) := by exact_mod_cast hu
    have h1 := sqrt_one_sub_sq u
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [arcMatrix, SymmetricUnitary.mk', hv]
    fin_cases i <;> fin_cases j <;> simp <;>
      first
      | ring1
      | linear_combination -hu' + h1 - ((√(1 - (u : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  refine ⟨hopfMatrix (quarterCircle s) z * (arcMatrix u).1, Subtype.ext (Subtype.ext ?_)⟩
  rw [coe_symmetricSquare, cylinderPoint, coe_congruent, h, Submonoid.coe_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

/-! ### The quotient -/

/-- The map `A SO(3) ↦ A Aᵀ`. -/
def quotientSymmetric : G₃ ⧸ realSpecialUnitary → SymmetricUnitary :=
  Quotient.lift symmetricSquare fun A B h ↦
    (symmetricSquare_eq_iff A B).2 (QuotientGroup.leftRel_apply.1 h)

theorem quotientSymmetric_mk (A : G₃) :
    quotientSymmetric (A : G₃ ⧸ realSpecialUnitary) = symmetricSquare A := rfl

/-- **The symmetric space `SU(3)/SO(3)`** is homeomorphic to the space of the symmetric matrices in
`SU(3)`; the coset of `A` corresponds to `A Aᵀ`. -/
def quotientSymmetricHomeomorph : G₃ ⧸ realSpecialUnitary ≃ₜ SymmetricUnitary :=
  (continuous_symmetricSquare.quotient_lift _ :
    Continuous quotientSymmetric).homeoOfEquivCompactToT2
    (f := .ofBijective quotientSymmetric ⟨by
      rintro ⟨A⟩ ⟨B⟩ h
      exact QuotientGroup.eq.2 ((symmetricSquare_eq_iff A B).1 h), fun S ↦ by
      obtain ⟨A, rfl⟩ := surjective_symmetricSquare S
      exact ⟨A, rfl⟩⟩)

/-- **The canonical involution** `A SO(3) ↦ Ā SO(3)` of `SU(3)/SO(3)`. -/
def canonicalInvolution : G₃ ⧸ realSpecialUnitary → G₃ ⧸ realSpecialUnitary :=
  Quotient.map specialUnitaryConj fun A B h ↦ by
    have h1 : A⁻¹ * B ∈ realSpecialUnitary := QuotientGroup.leftRel_apply.1 h
    refine QuotientGroup.leftRel_apply.2 ?_
    rw [mem_realSpecialUnitary, ← map_inv, ← map_mul, h1]
    exact h1

theorem canonicalInvolution_mk (A : G₃) : canonicalInvolution (A : G₃ ⧸ realSpecialUnitary) =
    (specialUnitaryConj A : G₃ ⧸ realSpecialUnitary) := rfl

theorem canonicalInvolution_involutive : Involutive canonicalInvolution := by
  rintro ⟨A⟩
  exact congrArg _ (specialUnitaryConj_conj A)

theorem continuous_canonicalInvolution : Continuous canonicalInvolution :=
  continuous_specialUnitaryConj.quotient_map' _

/-- **The canonical involution is smooth** for the structure of a homogeneous space on
`SU(3)/SO(3)`. -/
theorem contMDiff_canonicalInvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E G₃] [LieGroup 𝓘(ℝ, E) ∞ G₃] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, E) isClosed_realSpecialUnitary
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, E) realSpecialUnitary)
      𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, E) realSpecialUnitary) ∞ canonicalInvolution := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, E) isClosed_realSpecialUnitary
  have := Subgroup.isManifold_quotientOfIsClosed (I := 𝓘(ℝ, E)) isClosed_realSpecialUnitary
  have hπ := Subgroup.isSubmersion_quotientMk (I := 𝓘(ℝ, E)) isClosed_realSpecialUnitary
  exact (hπ.contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 (hπ.contMDiff.comp
    (TauCeti.Lie.contMDiff_of_continuous_monoidHom _ continuous_specialUnitaryConj))

/-- On the symmetric matrices the canonical involution is `S ↦ S̄`. -/
theorem quotientSymmetric_canonicalInvolution (x : G₃ ⧸ realSpecialUnitary) :
    (quotientSymmetric (canonicalInvolution x)).1 = specialUnitaryConj (quotientSymmetric x).1 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
  change _ * _⁻¹ = specialUnitaryConj (_ * _⁻¹)
  rw [map_mul, map_inv]

/-! ### The fixed point set -/

/-- The inclusion of the unit sphere of `ℝ³` into the unit sphere of `ℂ³`. -/
def realUnitVector (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : UnitVectorThree :=
  ⟨WithLp.toLp 2 fun i ↦ (x.1 i : ℂ), mem_sphere_zero_iff_norm.2 (by
    refine Eq.trans ?_ (mem_sphere_zero_iff_norm.1 x.2)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp)⟩

theorem realUnitVector_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3) :
    (realUnitVector x).1 i = (x.1 i : ℂ) := rfl

theorem continuous_realUnitVector : Continuous realUnitVector := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fun_prop

theorem exists_ne_zero_of_unit {𝕜 : Type*} [RCLike 𝕜]
    (x : sphere (0 : EuclideanSpace 𝕜 (Fin 3)) 1) : ∃ i, x.1 i ≠ 0 := by
  by_contra! h
  have h0 : x.1 = 0 := by
    ext i
    exact h i
  have := mem_sphere_zero_iff_norm.1 x.2
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem lineReflection_real_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lineReflection (realUnitVector x) = lineReflection (realUnitVector y) ↔
      RealProjectiveSpace.mk 2 x = RealProjectiveSpace.mk 2 y := by
  rw [lineReflection_eq_iff, RealProjectiveSpace.mk_eq_mk_iff,
    TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h : ∀ i, (c : ℂ) * (y.1 i : ℂ) = x.1 i := fun i ↦
      congrArg (fun v : UnitVectorThree ↦ v.1 i) hc
    obtain ⟨i, hi⟩ := exists_ne_zero_of_unit y
    have hr : (c : ℂ) = ((x.1 i / y.1 i : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hi), h]
    have hx : ∀ j, x.1 j = x.1 i / y.1 i * y.1 j := fun j ↦ by
      have := h j
      rw [hr] at this
      exact_mod_cast this.symm
    have hn : |x.1 i / y.1 i| = 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hr]
      exact mem_sphere_zero_iff_norm.1 c.2
    rcases (abs_eq zero_le_one).1 hn with h1 | h1 <;> rw [h1] at hx
    · exact .inl (Subtype.ext (by ext j; rw [hx j, one_mul]))
    · exact .inr (Subtype.ext (by ext j; rw [hx j, neg_one_mul]; rfl))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨⟨-1, by simp⟩, Subtype.ext ?_⟩
      ext j
      change (-1 : ℂ) * (y.1 j : ℂ) = ((-y.1 j : ℝ) : ℂ)
      push_cast
      ring

/-- The reflection in a complex line that is a real matrix is the reflection in a real line. -/
theorem exists_real_lineReflection_eq (z : UnitVectorThree)
    (hz : specialUnitaryConj (lineReflection z) = lineReflection z) :
    ∃ x, lineReflection (realUnitVector x) = lineReflection z := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_unit z
  have h1 : ∀ j, star (z.1 j * star (z.1 i)) = z.1 j * star (z.1 i) := fun j ↦ by
    have h := congrFun₂ (congrArg Subtype.val hz) j i
    rw [coe_specialUnitaryConj, map_apply, coe_lineReflection] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      map_sub, map_mul, Complex.conj_ofNat] at h
    have h2 : (starRingEnd ℂ) ((1 : Matrix (Fin 3) (Fin 3) ℂ) j i) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) j i := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    rw [h2, ← map_mul] at h
    change (starRingEnd ℂ) _ = _
    linear_combination h / 2
  have hn : (‖z.1 i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hi)
  let c : sphere (0 : ℂ) 1 := ⟨star (z.1 i) / ‖z.1 i‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hi)])⟩
  have hc : ∀ j, (((c • z).1 j).re : ℂ) = (c • z).1 j := fun j ↦ by
    refine Complex.conj_eq_iff_re.1 ?_
    change (starRingEnd ℂ) (star (z.1 i) / ‖z.1 i‖ * z.1 j) = star (z.1 i) / ‖z.1 i‖ * z.1 j
    rw [div_mul_eq_mul_div, map_div₀, Complex.conj_ofReal, mul_comm (star _)]
    exact congrArg (· / _) (h1 j)
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ ((c • z).1 j).re
  have hx : ‖x‖ = 1 := by
    refine Eq.trans ?_ (mem_sphere_zero_iff_norm.1 (c • z).2)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← hc j, Complex.norm_real]
  refine ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, (lineReflection_eq_iff _ _).2
    ((TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff _ _ _).2 ⟨c, Subtype.ext ?_⟩)⟩
  ext j
  exact (hc j).symm

/-- The reflection in a real line, as a symmetric matrix. -/
def realReflection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : SymmetricUnitary :=
  ⟨lineReflection (realUnitVector x), by
    ext i j
    rw [transpose_apply, coe_lineReflection]
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      realUnitVector_apply, Matrix.one_apply, eq_comm (a := i) (b := j)]
    simp [mul_comm]⟩

/-- The reflections in the real lines, as symmetric matrices, and the matrix `1`. -/
def fixedConjMap : PUnit.{1} ⊕ RealProjectiveSpace 2 → SymmetricUnitary :=
  Sum.elim (fun _ ↦ ⟨1, transpose_one⟩) (RealProjectiveSpace.lift 2 realReflection
    fun x ↦ Subtype.ext ((lineReflection_real_eq_iff _ _).2 (RealProjectiveSpace.mk_neg 2 x)))

theorem fixedConjMap_mk (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fixedConjMap (Sum.inr (RealProjectiveSpace.mk 2 x)) = realReflection x :=
  RealProjectiveSpace.lift_mk 2 _ _ x

theorem continuous_fixedConjMap : Continuous fixedConjMap :=
  continuous_const.sumElim ((RealProjectiveSpace.isQuotientMap_mk 2).continuous_iff.2
    (((continuous_lineReflection.comp continuous_realUnitVector).subtype_mk _).congr fun x ↦
      (fixedConjMap_mk x).symm))

theorem injective_fixedConjMap : Injective fixedConjMap := by
  rintro (⟨⟩ | a) (⟨⟩ | b) h
  · rfl
  · obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective 2 b
    exact absurd (congrArg Subtype.val (h.trans (fixedConjMap_mk x))).symm (lineReflection_ne_one _)
  · obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective 2 a
    exact absurd (congrArg Subtype.val ((fixedConjMap_mk x).symm.trans h)) (lineReflection_ne_one _)
  · obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective 2 a
    obtain ⟨y, rfl⟩ := RealProjectiveSpace.mk_surjective 2 b
    rw [fixedConjMap_mk, fixedConjMap_mk] at h
    exact congrArg Sum.inr ((lineReflection_real_eq_iff x y).1 (congrArg Subtype.val h))

theorem range_fixedConjMap :
    range fixedConjMap = {S : SymmetricUnitary | specialUnitaryConj S.1 = S.1} := by
  refine Subset.antisymm ?_ fun S hS ↦ ?_
  · rintro _ ⟨⟨⟩ | a, rfl⟩
    · exact map_one _
    · obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective 2 a
      refine Subtype.ext ?_
      ext i j
      rw [coe_specialUnitaryConj, map_apply, fixedConjMap_mk]
      change (starRingEnd ℂ) ((lineReflection _).1 i j) = (lineReflection _).1 i j
      rw [coe_lineReflection]
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
        realUnitVector_apply, Matrix.one_apply]
      split_ifs <;> simp [Complex.conj_ofNat]
  · by_cases h : S.1 = 1
    · exact ⟨Sum.inl PUnit.unit, Subtype.ext h.symm⟩
    · have hi : S.1⁻¹ = S.1 := by
        refine Subtype.ext ?_
        change star S.1.1 = S.1.1
        rw [star_symmetricUnitary]
        exact congrArg Subtype.val hS
      obtain ⟨z, hz⟩ := exists_lineReflection_eq S.1 hi h
      obtain ⟨x, hx⟩ := exists_real_lineReflection_eq z (by rw [hz]; exact hS)
      exact ⟨Sum.inr (RealProjectiveSpace.mk 2 x),
        (fixedConjMap_mk x).trans (Subtype.ext (hx.trans hz))⟩

/-- **The fixed point set of the canonical involution of `SU(3)/SO(3)`** is the disjoint union of a
point and a real projective plane (Bredon, *Introduction to Compact Transformation Groups*, Section
VII.8, p. 414). -/
def fixedConjHomeomorph : {x | canonicalInvolution x = x} ≃ₜ PUnit.{1} ⊕ RealProjectiveSpace 2 :=
  (quotientSymmetricHomeomorph.sets (s := {x | canonicalInvolution x = x})
    (t := {S : SymmetricUnitary | specialUnitaryConj S.1 = S.1}) (by
      ext x
      rw [mem_ofPred_eq, ← quotientSymmetricHomeomorph.injective.eq_iff, Subtype.ext_iff]
      exact Iff.of_eq (congrArg (· = _) (quotientSymmetric_canonicalInvolution x)))).trans
    (homeomorphRangeEq _ continuous_fixedConjMap injective_fixedConjMap range_fixedConjMap).symm

end TopComb
