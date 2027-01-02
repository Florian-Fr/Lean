import SphericalRips.RipsModelHomWang
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.Geometry.Sphere.Circle

/-!
# The rotations about the pole, and the circle of regular triangles

The rotations of `S²` fixing the pole `e₀` form the circle group: `rotAbout z` is the rotation by
the angle of `z ∈ S¹` about the axis through `e₀`, and `rotAbout` is an isomorphism of topological
groups from `S¹` onto the stabilizer `K` (`circleEquivK`). The cyclic subgroup `C₃ ⊆ K` of the
rotations by multiples of `2π/3` is the kernel of `k ↦ k³`, and the quotient `K ⧸ C₃` is again a
circle (`quotC3Homeomorph`). In the manuscript (Section `sec:marked`) `K ⧸ C₃ = SO(2)/C₃` is the
space `C_N(u₃)` of regular triangle laws on the circle (`prop:circle`), and
`A = SO(3) ×_{SO(2)} SO(2)/C₃` is the associated bundle over `S²`.

* `hasSphereHomology_quotC3`: `K ⧸ C₃` has the integral homology of `S¹`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology Set Matrix

namespace SphericalRips.ModelHom

/-- The matrix of the rotation by the angle of `z` about the axis through `e₀`. -/
def rotMat (z : Circle) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ :=
  !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re]

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith

theorem rotMat_mem (z : Circle) : rotMat z ∈ specialOrthogonalGroup (Fin (1 + 2)) ℝ := by
  have h := re_sq_add_im_sq z
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith
  · simp [rotMat, Matrix.det_fin_three]; nlinarith

/-- The rotation by the angle of `z` about the axis through `e₀`. -/
def rotAbout : Circle →* SO3 where
  toFun z := ⟨rotMat z, rotMat_mem z⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat]
  map_mul' z w := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Complex.mul_re, Complex.mul_im] <;> ring

theorem coe_rotAbout (z : Circle) : (rotAbout z : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) =
    rotMat z := rfl

theorem continuous_rotAbout : Continuous (rotAbout : Circle → SO3) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> fun_prop

theorem col_zero_of_mem_K (k : K) (i : Fin (1 + 2)) :
    ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) i 0 = if i = 0 then 1 else 0 := by
  have h := congrArg (fun y : S2 ↦ WithLp.ofLp (y : EuclideanSpace ℝ (Fin (1 + 2))) i)
    ((smul_pole (k : SO3)).symm.trans (MulAction.mem_stabilizer_iff.1 k.2))
  simp only [pole, TauCeti.coe_specialOrthogonalSphereMap, WithLp.ofLp_toLp, Matrix.col_apply,
    OneMemClass.coe_one] at h
  rw [h, Matrix.one_apply]

theorem rotAbout_mem_K (z : Circle) : rotAbout z ∈ K := by
  rw [MulAction.mem_stabilizer_iff, smul_pole]
  apply Subtype.ext
  rw [TauCeti.coe_specialOrthogonalSphereMap, pole, TauCeti.coe_specialOrthogonalSphereMap]
  congr 1
  ext i
  fin_cases i <;> simp [coe_rotAbout, rotMat]

/-- The point of the circle with real and imaginary parts `a` and `b`, `a² + b² = 1`. -/
def circleOf (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only
    rw [show a * a + b * b = 1 by nlinarith, Real.sqrt_one])⟩

theorem exists_rotAbout_eq (k : K) : ∃ z : Circle, rotAbout z = k := by
  have hc := col_zero_of_mem_K k
  have horth : ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ)ᵀ *
      ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' (Fin (1 + 2)) ℝ).1 (k : SO3).2.1
  have hdet : ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ).det = 1 := (k : SO3).2.2
  generalize hA : ((k : SO3) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) = A at hc horth hdet
  have e (i j : Fin (1 + 2)) : ∑ l : Fin (1 + 2), A l i * A l j = if i = j then 1 else 0 := by
    have := congrFun (congrFun horth i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have c0 : A 0 0 = 1 := by simpa using hc 0
  have c1 : A 1 0 = 0 := by simpa using hc 1
  have c2 : A 2 0 = 0 := by simpa using hc 2
  have r1 : A 0 1 = 0 := by
    have := e 0 1; simp [Fin.sum_univ_succ, c0, c1, c2] at this; simpa using this
  have r2 : A 0 2 = 0 := by
    have := e 0 2; simp [Fin.sum_univ_succ, c0, c1, c2] at this; simpa using this
  have n1 : A 1 1 ^ 2 + A 2 1 ^ 2 = 1 := by
    have := e 1 1; simp [Fin.sum_univ_succ, r1] at this; nlinarith
  have n2 : A 1 2 ^ 2 + A 2 2 ^ 2 = 1 := by
    have := e 2 2; simp [Fin.sum_univ_succ, r2] at this; nlinarith
  have d : A 1 1 * A 2 2 - A 1 2 * A 2 1 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    rw [c0, c1, c2, r1, r2] at hdet; linarith
  have h22 : A 2 2 = A 1 1 := by nlinarith [sq_nonneg (A 2 2 - A 1 1), sq_nonneg (A 1 2 + A 2 1)]
  have h12 : A 1 2 = -A 2 1 := by nlinarith [sq_nonneg (A 2 2 - A 1 1), sq_nonneg (A 1 2 + A 2 1)]
  refine ⟨circleOf (A 1 1) (A 2 1) n1, ?_⟩
  rw [Subtype.ext_iff, coe_rotAbout, hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, circleOf, c0, c1, c2, r1, r2, h22, h12]

theorem rotAbout_injective : Function.Injective (rotAbout : Circle → SO3) := by
  intro z w h
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 1) 1
  have h2 := congrFun (congrFun (congrArg Subtype.val h) 2) 1
  simp only [coe_rotAbout, rotMat] at h1 h2
  simp at h1 h2
  exact Circle.ext (Complex.ext h1 h2)

/-- The rotation about the pole, as a homomorphism to the stabilizer `K`. -/
def toK : Circle →* K := rotAbout.codRestrict K rotAbout_mem_K

theorem toK_bijective : Function.Bijective toK :=
  ⟨fun _ _ h ↦ rotAbout_injective (congrArg Subtype.val h), fun k ↦
    let ⟨z, hz⟩ := exists_rotAbout_eq k; ⟨z, Subtype.ext hz⟩⟩

theorem continuous_toK : Continuous toK := continuous_rotAbout.subtype_mk _

instance : CompactSpace K :=
  isCompact_iff_compactSpace.1 ((isClosed_eq (by fun_prop) continuous_const :
    IsClosed {g : SO3 | g • pole = pole}).isCompact)

/-- **The rotations about the pole form a circle**: `S¹ ≃ K`, a homeomorphism and group
isomorphism. -/
def circleEquivK : Circle ≃* K := MulEquiv.ofBijective toK toK_bijective

/-- The angle of a rotation about the pole, `K → S¹`. -/
def angle : K →* Circle := circleEquivK.symm.toMonoidHom

theorem continuous_angle : Continuous angle :=
  (continuous_toK.homeoOfEquivCompactToT2 (f := circleEquivK.toEquiv)).symm.continuous

@[simp] theorem angle_toK (z : Circle) : angle (toK z) = z := circleEquivK.symm_apply_apply z

@[simp] theorem toK_angle (k : K) : toK (angle k) = k := circleEquivK.apply_symm_apply k

/-- The cyclic subgroup `C₃ ⊆ K` of the rotations by multiples of `2π/3` about the pole. -/
def C3 : Subgroup K := ((powMonoidHom 3 : Circle →* Circle).comp angle).ker

instance : C3.Normal := by unfold C3; infer_instance

theorem mem_C3 (k : K) : k ∈ C3 ↔ angle k ^ 3 = 1 := Iff.rfl

theorem cube_surjective : Function.Surjective (fun z : Circle ↦ z ^ 3) := fun z ↦ by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / 3), ?_⟩
  show Circle.exp (t / 3) ^ 3 = Circle.exp t
  rw [← Circle.exp_nsmul]; congr 1; simp; ring

/-- The quotient `K ⧸ C₃` is a circle, through `k ↦ (angle k)³`. -/
def quotC3Equiv : K ⧸ C3 ≃* Circle :=
  QuotientGroup.quotientKerEquivOfSurjective _ (cube_surjective.comp
    (Function.LeftInverse.surjective (g := toK) angle_toK))

theorem continuous_quotC3Equiv : Continuous quotC3Equiv :=
  continuous_quot_lift _ ((continuous_pow 3).comp continuous_angle)

/-- **`K ⧸ C₃` is homeomorphic to the circle.** -/
def quotC3Homeomorph : K ⧸ C3 ≃ₜ Circle :=
  continuous_quotC3Equiv.homeoOfEquivCompactToT2 (f := quotC3Equiv.toEquiv)

/-- The circle has the integral homology of `S¹`. -/
theorem hasSphereHomology_circle : HasSphereHomology Circle 1 where
  pathConnected := inferInstance
  isZero k hk0 hk1 := by
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    exact (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne Rz
      (show q + 1 ≠ 1 by omega)).of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (q + 1)).obj Rz).mapIso
        TauCeti.sphereOneIsoCircleUnlifted).symm
  top := ⟨Circle.singularHomologyOneIso Rz⟩

/-- `K ⧸ C₃ = SO(2)/C₃` has the integral homology of `S¹`. -/
theorem hasSphereHomology_quotC3 : HasSphereHomology (K ⧸ C3) 1 where
  pathConnected := quotC3Homeomorph.symm.surjective.pathConnectedSpace
    quotC3Homeomorph.symm.continuous
  isZero k hk0 hk1 := (hasSphereHomology_circle.isZero k hk0 hk1).of_iso (hsIso quotC3Homeomorph k)
  top := ⟨hsIso quotC3Homeomorph 1 ≪≫ Classical.choice hasSphereHomology_circle.top⟩

end SphericalRips.ModelHom
