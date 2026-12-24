module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions

/-!
# The inversion of the special unitary group `SU(3)`

The elements `A` of `SU(3)` with `A⁻¹ = A` are `1` and the matrices `2 x x^* - 1`, `x ∈ ℂ³`,
`|x| = 1`. Therefore the fixed point set of the involution `A ↦ A⁻¹` of `SU(3)` is the disjoint
union of a point and a complex projective plane.

* `TopComb.lineReflection`: the matrix `2 x x^* - 1`, as an element of `SU(3)`;
* `TopComb.lineReflection_eq_iff`: two unit vectors give the same matrix if and only if they span
  the same line;
* `TopComb.exists_lineReflection_eq`: the elements `A ≠ 1` of `SU(3)` with `A⁻¹ = A`;
* `TopComb.fixedInverseHomeomorph`: the homeomorphism of `{A | A⁻¹ = A}` and `{pt} ⊔ ℂP²`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.8 (p. 414).
-/

@[expose] public section

noncomputable section

open Matrix Metric Function
open TauCeti (ComplexProjectiveSpace)

namespace TopComb

/-- The unit vectors of `ℂ³`. -/
abbrev UnitVectorThree : Type := sphere (0 : EuclideanSpace ℂ (Fin 3)) 1

/-- For a unit vector `x` the number `x^* x` is `1`. -/
theorem star_dotProduct_self_of_norm (x : UnitVectorThree) :
    star x.1.ofLp ⬝ᵥ x.1.ofLp = 1 := by
  have h := EuclideanSpace.inner_eq_star_dotProduct x.1 x.1
  rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.1 x.2] at h
  rw [dotProduct_comm]
  simpa using h.symm

/-- The matrix `2 x x^* - 1`. -/
def lineReflectionMatrix (x : EuclideanSpace ℂ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  (2 : ℂ) • vecMulVec x.ofLp (star x.ofLp) - 1

theorem star_lineReflectionMatrix (x : EuclideanSpace ℂ (Fin 3)) :
    star (lineReflectionMatrix x) = lineReflectionMatrix x := by
  rw [lineReflectionMatrix, star_sub, star_smul, star_one, star_eq_conjTranspose,
    conjTranspose_vecMulVec, star_star]
  simp

theorem lineReflectionMatrix_mul_self (x : UnitVectorThree) :
    lineReflectionMatrix x.1 * lineReflectionMatrix x.1 = 1 := by
  have h : vecMulVec x.1.ofLp (star x.1.ofLp) * vecMulVec x.1.ofLp (star x.1.ofLp) =
      vecMulVec x.1.ofLp (star x.1.ofLp) := by
    rw [vecMulVec_mul_vecMulVec, star_dotProduct_self_of_norm, one_smul]
  rw [lineReflectionMatrix, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, h, mul_one, one_mul,
    one_mul]
  module

theorem det_lineReflectionMatrix (x : UnitVectorThree) : (lineReflectionMatrix x.1).det = 1 := by
  have h : lineReflectionMatrix x.1 =
      -(1 - vecMulVec ((2 : ℂ) • x.1.ofLp) (star x.1.ofLp)) := by
    rw [lineReflectionMatrix, neg_sub, smul_vecMulVec]
  rw [h, det_neg, Fintype.card_fin, sub_eq_add_neg, ← neg_vecMulVec,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, dotProduct_smul,
    star_dotProduct_self_of_norm]
  norm_num

/-- **The reflections in the complex lines of `ℂ³`**: the element `2 x x^* - 1` of `SU(3)`, which is
the identity on the line of the unit vector `x` and `-1` on its orthogonal complement. -/
def lineReflection (x : UnitVectorThree) : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨lineReflectionMatrix x.1, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 (by
    rw [star_lineReflectionMatrix, lineReflectionMatrix_mul_self]), det_lineReflectionMatrix x⟩⟩

theorem coe_lineReflection (x : UnitVectorThree) :
    (lineReflection x).1 = (2 : ℂ) • vecMulVec x.1.ofLp (star x.1.ofLp) - 1 :=
  rfl

theorem inv_lineReflection (x : UnitVectorThree) : (lineReflection x)⁻¹ = lineReflection x :=
  inv_eq_of_mul_eq_one_left (Subtype.ext (lineReflectionMatrix_mul_self x))

theorem continuous_lineReflection : Continuous lineReflection := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : UnitVectorThree => x.1.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  exact ((h.matrix_vecMulVec h.star).const_smul (2 : ℂ)).sub continuous_const

theorem lineReflectionMatrix_mulVec (x : UnitVectorThree) (v : Fin 3 → ℂ) :
    lineReflectionMatrix x.1 *ᵥ v = (2 * (star x.1.ofLp ⬝ᵥ v)) • x.1.ofLp - v := by
  rw [lineReflectionMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  congr 1
  ext i
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring

/-- **Two unit vectors give the same reflection** if and only if they span the same line. -/
theorem lineReflection_eq_iff (x y : UnitVectorThree) :
    lineReflection x = lineReflection y ↔
      ComplexProjectiveSpace.mk 2 x = ComplexProjectiveSpace.mk 2 y := by
  rw [ComplexProjectiveSpace.mk_eq_mk_iff]
  constructor
  · intro h
    have h1 := congrArg (fun A : specialUnitaryGroup (Fin 3) ℂ => A.1 *ᵥ x.1.ofLp) h
    change lineReflectionMatrix x.1 *ᵥ _ = lineReflectionMatrix y.1 *ᵥ _ at h1
    rw [lineReflectionMatrix_mulVec, lineReflectionMatrix_mulVec,
      star_dotProduct_self_of_norm] at h1
    have h2 : x.1 = (star y.1.ofLp ⬝ᵥ x.1.ofLp) • y.1 := by
      ext i
      have := congrFun h1 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination this / 2
    have h3 : ‖star y.1.ofLp ⬝ᵥ x.1.ofLp‖ = 1 := by
      have := congrArg norm h2
      rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 y.2,
        mul_one] at this
      exact this.symm
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h3⟩, Subtype.ext h2.symm⟩
  · rintro ⟨c, rfl⟩
    refine Subtype.ext ?_
    have hc : (c : ℂ) * star (c : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 c.2]
      norm_num
    rw [coe_lineReflection, coe_lineReflection]
    congr 2
    ext i j
    simp only [vecMulVec_apply, Pi.star_apply]
    change ((c : ℂ) * y.1 i) * star ((c : ℂ) * y.1 j) = _
    rw [star_mul']
    linear_combination (y.1 i * star (y.1 j)) * hc

theorem lineReflection_ne_one (x : UnitVectorThree) : lineReflection x ≠ 1 := by
  intro h
  have h1 : (lineReflection x).1.trace = (1 : Matrix (Fin 3) (Fin 3) ℂ).trace :=
    congrArg (fun A : specialUnitaryGroup (Fin 3) ℂ => A.1.trace) h
  rw [coe_lineReflection, trace_sub, trace_smul, trace_vecMulVec, dotProduct_comm,
    star_dotProduct_self_of_norm, trace_one] at h1
  norm_num at h1

/-- **The elements of `SU(3)` with `A⁻¹ = A`** are `1` and the reflections `2 x x^* - 1`. -/
theorem exists_lineReflection_eq (A : specialUnitaryGroup (Fin 3) ℂ) (hA : A⁻¹ = A) (h1 : A ≠ 1) :
    ∃ x, lineReflection x = A := by
  have hs : star A.1 = A.1 := congrArg Subtype.val hA
  have hH : A.1.IsHermitian := hs
  have hsq : A.1 * A.1 = 1 := by
    nth_rw 1 [← hs]
    exact mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 A.2).1
  have hdet : A.1.det = 1 := (mem_specialUnitaryGroup_iff.1 A.2).2
  have hv : ∀ i, A.1 *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := fun i => by
    rw [hH.mulVec_eigenvectorBasis i]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have hext : ∀ B C : Matrix (Fin 3) (Fin 3) ℂ, (∀ i, B *ᵥ (hH.eigenvectorBasis i).ofLp =
      C *ᵥ (hH.eigenvectorBasis i).ofLp) → B = C := fun B C h => by
    refine Matrix.toEuclideanLin.injective (hH.eigenvectorBasis.toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis, toLpLin_apply, toLpLin_apply, h]
  have hl : ∀ i, hH.eigenvalues i = 1 ∨ hH.eigenvalues i = -1 := fun i => by
    have hb : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 =>
      hH.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    have h2 := congrArg (A.1 *ᵥ ·) (hv i)
    simp only at h2
    rw [mulVec_mulVec, hsq, one_mulVec, mulVec_smul, hv i, smul_smul] at h2
    have h3 : ((hH.eigenvalues i * hH.eigenvalues i : ℝ) : ℂ) = 1 := by
      have h4 : (1 - (hH.eigenvalues i : ℂ) * hH.eigenvalues i) • (hH.eigenvectorBasis i).ofLp =
          0 := by rw [sub_smul, one_smul, ← h2, sub_self]
      rw [Complex.ofReal_mul]
      exact (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hb)).symm
    exact mul_self_eq_one_iff.1 (by exact_mod_cast h3)
  have hp : hH.eigenvalues 0 * hH.eigenvalues 1 * hH.eigenvalues 2 = 1 := by
    have := hH.det_eq_prod_eigenvalues
    rw [hdet, Fin.prod_univ_three] at this
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_one]
    exact this.symm
  have hu : ∃ i, hH.eigenvalues i = 1 ∧ ∀ j, j ≠ i → hH.eigenvalues j = -1 := by
    by_contra hcon
    refine h1 (Subtype.ext (hext _ _ fun i => ?_))
    have hall : ∀ i, hH.eigenvalues i = 1 := by
      rcases hl 0 with h0 | h0 <;> rcases hl 1 with h1' | h1' <;> rcases hl 2 with h2 | h2 <;>
        rw [h0, h1', h2] at hp <;> norm_num at hp
      · intro i
        fin_cases i <;> assumption
      · exact absurd ⟨0, h0, fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | assumption⟩
          hcon
      · exact absurd ⟨1, h1', fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | assumption⟩
          hcon
      · exact absurd ⟨2, h2, fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | assumption⟩
          hcon
    rw [hv i, hall i, Complex.ofReal_one, one_smul]
    exact (one_mulVec _).symm
  obtain ⟨i, hi, hj⟩ := hu
  let x : UnitVectorThree :=
    ⟨hH.eigenvectorBasis i, mem_sphere_zero_iff_norm.2 (hH.eigenvectorBasis.orthonormal.1 i)⟩
  refine ⟨x, Subtype.ext (hext _ _ fun j => ?_)⟩
  change lineReflectionMatrix x.1 *ᵥ _ = _
  rw [lineReflectionMatrix_mulVec, hv j]
  have h2 : star x.1.ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = if i = j then 1 else 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal i j
  rw [h2]
  split_ifs with h
  · subst h
    rw [hi]
    change _ - x.1.ofLp = (1 : ℂ) • x.1.ofLp
    module
  · rw [hj j (Ne.symm h)]
    simp

/-- The map of the disjoint union of a point and `ℂP²` into `SU(3)` which takes the point to `1` and
the line of `x` to `2 x x^* - 1`. -/
def fixedInverseMap : PUnit.{1} ⊕ ComplexProjectiveSpace 2 → specialUnitaryGroup (Fin 3) ℂ :=
  Sum.elim (fun _ => 1) (ComplexProjectiveSpace.lift 2 lineReflection fun c x =>
    ((lineReflection_eq_iff _ _).2 (ComplexProjectiveSpace.mk_smul 2 c x)))

theorem fixedInverseMap_mk (x : UnitVectorThree) :
    fixedInverseMap (Sum.inr (ComplexProjectiveSpace.mk 2 x)) = lineReflection x :=
  ComplexProjectiveSpace.lift_mk 2 _ _ x

theorem continuous_fixedInverseMap : Continuous fixedInverseMap :=
  continuous_const.sumElim ((ComplexProjectiveSpace.isOpenQuotientMap_mk
    2).isQuotientMap.continuous_iff.2 (continuous_lineReflection.congr fun x =>
      (ComplexProjectiveSpace.lift_mk 2 _ _ x).symm))

theorem injective_fixedInverseMap : Injective fixedInverseMap := by
  rintro (⟨⟩ | a) (⟨⟩ | b) h
  · rfl
  · obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective 2 b
    exact absurd (h.trans (fixedInverseMap_mk x)).symm (lineReflection_ne_one x)
  · obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective 2 a
    exact absurd ((fixedInverseMap_mk x).symm.trans h) (lineReflection_ne_one x)
  · obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective 2 a
    obtain ⟨y, rfl⟩ := ComplexProjectiveSpace.mk_surjective 2 b
    rw [fixedInverseMap_mk, fixedInverseMap_mk] at h
    exact congrArg Sum.inr ((lineReflection_eq_iff x y).1 h)

theorem range_fixedInverseMap :
    Set.range fixedInverseMap = {A : specialUnitaryGroup (Fin 3) ℂ | A⁻¹ = A} := by
  refine Set.Subset.antisymm ?_ fun A hA => ?_
  · rintro _ ⟨⟨⟩ | a, rfl⟩
    · exact inv_one
    · obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective 2 a
      rw [fixedInverseMap_mk]
      exact inv_lineReflection x
  · by_cases h : A = 1
    · exact ⟨Sum.inl PUnit.unit, h.symm⟩
    · obtain ⟨x, hx⟩ := exists_lineReflection_eq A hA h
      exact ⟨Sum.inr (ComplexProjectiveSpace.mk 2 x), (fixedInverseMap_mk x).trans hx⟩

/-- **The fixed point set of the inversion of `SU(3)`** is the disjoint union of a point and a
complex projective plane (Bredon, *Introduction to Compact Transformation Groups*, Section VII.8,
p. 414). -/
def fixedInverseHomeomorph :
    PUnit.{1} ⊕ ComplexProjectiveSpace 2 ≃ₜ {A : specialUnitaryGroup (Fin 3) ℂ | A⁻¹ = A} :=
  homeomorphRangeEq _ continuous_fixedInverseMap injective_fixedInverseMap range_fixedInverseMap

end TopComb
