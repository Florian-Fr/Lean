module

public import TopComb.TransformationGroups.TwoOrbitExamples.CrossSections
public import TopComb.TransformationGroups.SecondClassificationOrthogonal
public import TopComb.TransformationGroups.HalfTurnPieces

/-!
# The invariant of `Σ_k^{2n-1}` in Example V.6.3

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.6.3
(pp. 257–258): for `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)`, `n ≥ 2`, the proper `O(n)`-spaces
over `D²` correspond to `ℤ₊ = ℕ` by the absolute value of the degree of `S¹ → N ⧸ S ≅ S¹`
(`TopComb.secondClassification_orthogonal`). The space `Σ_k^{2n-1}` has the value `|k|`.

* `TopComb.sigmaSection hn k`: the cross section `D² → Σ_k^{2n-1}` given by `(e₀, w)` over the lower
  half disk and by `R(-kθ)(e₀, w)`, `cos θ = Re z`, over the upper half disk.
* `TopComb.sigmaBoundaryMap hn k`: its boundary map `S¹ → N ⧸ S`, `z ↦ (z e^{iθ})^{-k}` in the
  coordinate `N ⧸ S ≅ S¹`, of degree `-k` (`TopComb.circleMapDegree_sigmaBoundaryMap`).
* `TopComb.isCrossSection_sigmaSection`: `sigmaSection hn k` is a cross section with this boundary
  map. The value `|k|` of the invariant follows in `TopComb.secondClassification_orthogonal_sigma`
  (`TopComb/TransformationGroups/TwoOrbitExamples/SigmaClassification.lean`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval TauCeti

open scoped RealInnerProductSpace TopComb.SecondClassification ComplexConjugate

namespace TopComb

open SigmaSpace

variable {n : ℕ} (hn : 2 ≤ n) (k : ℤ)

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The cross section -/

/-- The point `(e₀, w)` of `S^{n-1} × Dⁿ`, `w = Re z + √(1 - |z|²) i`, over a point `z` of `D²`. -/
def diskPiece (z : closedBall (0 : ℂ) 1) : SigmaPiece n :=
  sigmaCrossSection hn (halfDiskOfDisk z)
    (halfDiskOfDisk_mem (mem_closedBall_zero_iff.1 z.2)).1

theorem halfDiskCoord_diskPiece (z : closedBall (0 : ℂ) 1) :
    (diskPiece hn z).halfDiskCoord = halfDiskOfDisk z :=
  halfDiskCoord_sigmaCrossSection hn (halfDiskOfDisk_mem (mem_closedBall_zero_iff.1 z.2))

theorem continuous_diskPiece : Continuous (diskPiece hn) := by
  have h : Continuous fun z : closedBall (0 : ℂ) 1 => halfDiskOfDisk z :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_subtype_val).prodMk
        ((continuous_const.sub ((continuous_subtype_val.norm).pow 2)).sqrt))
  exact (continuous_sigmaCrossSection hn).comp (h.subtype_mk fun z =>
    halfDiskOfDisk_mem (mem_closedBall_zero_iff.1 z.2))

/-- The angle `θ ∈ [0, π]` with `cos θ = Re z`. -/
def reAngle (z : ℂ) : ℝ := Real.arccos z.re

theorem continuous_reAngle : Continuous reAngle :=
  Real.continuous_arccos.comp Complex.continuous_re

theorem diskPiece_of_im_eq_zero {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ).im = 0) :
    diskPiece hn z = (torusSection hn (reAngle z)).val := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h1
  rw [torusSection_val]
  refine sigmaCrossSection_congr hn ?_ _ _
  have hn2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    ring
  apply Complex.ext
  · change (z : ℂ).re = Real.cos (Real.arccos _)
    rw [Real.cos_arccos (abs_le.1 hre).1 (abs_le.1 hre).2]
  · change √(1 - ‖(z : ℂ)‖ ^ 2) = Real.sin (Real.arccos _)
    rw [Real.sin_arccos, hn2]

/-- **The cross section `D² → Σ_k^{2n-1}`**: `(e₀, w)` in the first copy of `S^{n-1} × Dⁿ` over the
lower half disk, and `R(-kθ) (e₀, w)` in the second copy over the upper half disk. On the diameter
the two agree, since `φ^k(e₀, y) = R(-kθ)(e₀, y)`. -/
def sigmaSection : C(closedBall (0 : ℂ) 1, SigmaSpace n k) where
  toFun z := if (z : ℂ).im ≤ 0 then inl (diskPiece hn z) else
    inr (planeRotation hn (-(k * reAngle z)) • diskPiece hn z)
  continuous_toFun := by
    refine Continuous.if_le (continuous_inl.comp (continuous_diskPiece hn))
      (continuous_inr.comp (Continuous.smul ((continuous_planeRotation hn).comp
        (continuous_const.mul (continuous_reAngle.comp continuous_subtype_val)).neg)
        (continuous_diskPiece hn))) (Complex.continuous_im.comp continuous_subtype_val)
      continuous_const fun z hz => ?_
    rw [diskPiece_of_im_eq_zero hn hz, inl_torus, sigmaPhi_zpow_torusSection, SigmaTorus.val_smul]

theorem sigmaSection_of_le {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ).im ≤ 0) :
    sigmaSection hn k z = inl (diskPiece hn z) :=
  ite_eq_left hz

theorem sigmaSection_of_ge {z : closedBall (0 : ℂ) 1} (hz : 0 ≤ (z : ℂ).im) :
    sigmaSection hn k z = inr (planeRotation hn (-(k * reAngle z)) • diskPiece hn z) := by
  rcases hz.eq_or_lt with h | h
  · rw [sigmaSection_of_le hn k h.symm.le, diskPiece_of_im_eq_zero hn h.symm, inl_torus,
      sigmaPhi_zpow_torusSection, SigmaTorus.val_smul]
  · exact ite_eq_right (not_le.2 h)

theorem sigmaSpaceOver_proj_sigmaSection (z : closedBall (0 : ℂ) 1) :
    (sigmaSpaceOver hn k).proj (sigmaSection hn k z) = z := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  refine Subtype.ext ?_
  change diskCoord n k (sigmaSection hn k z) = z
  rcases le_total (z : ℂ).im 0 with h | h
  · rw [sigmaSection_of_le hn k h, diskCoord_inl, halfDiskCoord_diskPiece,
      halfDiskLower_halfDiskOfDisk h1 h]
  · rw [sigmaSection_of_ge hn k h, diskCoord_inr, SigmaPiece.halfDiskCoord_smul,
      halfDiskCoord_diskPiece, halfDiskUpper_halfDiskOfDisk h1 h]

/-! ### Isotropy groups -/

theorem stabilizer_diskPiece (z : closedBall (0 : ℂ) 1) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (diskPiece hn z) =
      if ‖(z : ℂ)‖ = 1 then orthogonalStabilizer n 1 else orthogonalStabilizer n 2 := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  rw [diskPiece, stabilizer_sigmaCrossSection]
  have h : (halfDiskOfDisk (z : ℂ)).im = 0 ↔ ‖(z : ℂ)‖ = 1 := by
    change √(1 - ‖(z : ℂ)‖ ^ 2) = 0 ↔ _
    rw [Real.sqrt_eq_zero (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1)), sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  simp only [h]

theorem stabilizer_sigmaSection_of_lt {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ).im < 0) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaSection hn k z) =
      stabilizer (orthogonalGroup (Fin n) ℝ) (diskPiece hn z) := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  rw [sigmaSection_of_le hn k hz.le]
  refine stabilizer_inl fun h => ?_
  rw [SigmaPiece.mem_sigmaTorus_iff, halfDiskCoord_diskPiece] at h
  have h2 := norm_sq_halfDiskOfDisk h1
  rw [h] at h2
  nlinarith

theorem mem_stabilizer_sigmaSection_of_ge {z : closedBall (0 : ℂ) 1} (hz : 0 ≤ (z : ℂ).im)
    (A : orthogonalGroup (Fin n) ℝ) :
    A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaSection hn k z) ↔
      (planeRotation hn (-(k * reAngle z)))⁻¹ * A * planeRotation hn (-(k * reAngle z)) ∈
        stabilizer (orthogonalGroup (Fin n) ℝ) (diskPiece hn z) := by
  rw [sigmaSection_of_ge hn k hz, stabilizer_inr, mem_stabilizer_iff, mem_stabilizer_iff,
    mul_smul, mul_smul, inv_smul_eq_iff]

/-! ### The boundary map -/

/-- The map `S¹ → S¹`, `z ↦ (z e^{iθ})^{-k}`, `cos θ = Re z`: it is `z ↦ z^{-2k}` on the upper half
circle and constant on the lower half circle. -/
def halfTurnPower : C(Circle, Circle) :=
  ⟨fun z => (z * Circle.exp (reAngle z)) ^ (-k), ((continuous_id.mul (Circle.exp.continuous.comp
    (continuous_reAngle.comp continuous_subtype_val))).zpow _)⟩

theorem circleDegree_halfTurnPower : (halfTurnPower k).circleDegree = -k := by
  have h : (⟨fun z => z ^ (-k), continuous_zpow _⟩ : C(Circle, Circle)).Homotopic
      (halfTurnPower k) := ⟨{
    toFun := fun p => (p.2 * Circle.exp ((p.1 : ℝ) * reAngle p.2)) ^ (-k)
    continuous_toFun := (continuous_snd.mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_reAngle.comp
        (continuous_subtype_val.comp continuous_snd))))).zpow _
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp [halfTurnPower] }⟩
  rw [← h.circleDegree_eq, ContinuousMap.circleDegree_zpow]

theorem circle_eq_exp_reAngle {z : Circle} (hz : 0 ≤ (z : ℂ).im) :
    z = Circle.exp (reAngle z) := by
  have hs : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
  apply Circle.ext
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, reAngle, Real.cos_arccos (abs_le.1 hre).1 (abs_le.1 hre).2]
  · rw [Complex.exp_ofReal_mul_I_im, reAngle, Real.sin_arccos,
      show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq hz]

theorem circle_mul_exp_reAngle_of_le {z : Circle} (hz : (z : ℂ).im ≤ 0) :
    z * Circle.exp (reAngle z) = 1 := by
  have h := circle_eq_exp_reAngle (z := z⁻¹) (by
    rw [Circle.coe_inv_eq_conj, Complex.conj_im]
    linarith)
  have h2 : reAngle ((z⁻¹ : Circle) : ℂ) = reAngle z := by
    rw [reAngle, Circle.coe_inv_eq_conj, Complex.conj_re, reAngle]
  rw [h2] at h
  rw [← h, mul_inv_cancel]

/-- **The boundary map of `Σ_k^{2n-1}`**: the map `S¹ → N ⧸ S ≅ S¹` of its cross section. -/
def sigmaBoundaryMap : C(Circle, OrthogonalNormalizerCosets hn) :=
  ContinuousMap.comp ⟨(orthogonalCircle hn).symm, (orthogonalCircle hn).symm.continuous⟩
    (halfTurnPower k)

/-- **The boundary map of `Σ_k^{2n-1}` has degree `-k`.** -/
theorem circleMapDegree_sigmaBoundaryMap :
    circleMapDegree (orthogonalCircle hn) (sigmaBoundaryMap hn k) = -k := by
  rw [← circleDegree_halfTurnPower k, circleMapDegree]
  congr 1
  exact ContinuousMap.ext fun z => (orthogonalCircle hn).apply_symm_apply _

/-- The class of the rotation `R(α)` in `N ⧸ S`. -/
def angleCoset (α : ℝ) : OrthogonalNormalizerCosets hn :=
  (((⟨planeRotation hn α, planeRotation_mem_normalizer hn α⟩ :
    Subgroup.normalizer (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))) :
      NormalizerQuotient (orthogonalStabilizer n 2)) : OrthogonalNormalizerCosets hn)

theorem orthogonalCircle_angleCoset (α : ℝ) :
    orthogonalCircle hn (angleCoset hn α) = Circle.exp α ^ 2 := by
  apply Circle.ext
  rw [angleCoset, orthogonalCircle_mk, Circle.coe_pow, Circle.coe_exp]
  congr 1
  refine (planeCoord_planeRotation hn α).trans (Complex.ext ?_ ?_)
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]

theorem sigmaBoundaryMap_of_le {z : Circle} (hz : (z : ℂ).im ≤ 0) :
    sigmaBoundaryMap hn k z = angleCoset hn 0 := by
  refine (orthogonalCircle hn).injective ?_
  rw [orthogonalCircle_angleCoset]
  refine ((orthogonalCircle hn).apply_symm_apply _).trans ?_
  change (z * Circle.exp (reAngle z)) ^ (-k) = _
  rw [circle_mul_exp_reAngle_of_le hz, _root_.one_zpow, Circle.exp_zero, one_pow]

theorem sigmaBoundaryMap_of_ge {z : Circle} (hz : 0 ≤ (z : ℂ).im) :
    sigmaBoundaryMap hn k z = angleCoset hn (-(k * reAngle z)) := by
  refine (orthogonalCircle hn).injective ?_
  rw [orthogonalCircle_angleCoset]
  refine ((orthogonalCircle hn).apply_symm_apply _).trans ?_
  change (z * Circle.exp (reAngle z)) ^ (-k) = _
  rw [show z * Circle.exp (reAngle z) = Circle.exp (2 * reAngle z) by
    rw [two_mul, Circle.exp_add, ← circle_eq_exp_reAngle hz], ← Circle.exp_zsmul,
    ← Circle.exp_nsmul]
  congr 1
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **The cross section of `Σ_k^{2n-1}` has the boundary map of degree `-k`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.6.3 (p. 258)). -/
theorem isCrossSection_sigmaSection :
    (sigmaSpaceOver hn k).IsCrossSection (orthogonalStabilizer_two_le_one hn) diskCollar
      (sigmaSection hn k) (sigmaBoundaryMap hn k) := by
  refine ⟨sigmaSpaceOver_proj_sigmaSection hn k, fun z hz => ?_, fun b m hm A => ?_⟩
  · have hne : ‖(z : ℂ)‖ ≠ 1 := fun h => hz ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      (Subtype.ext (coe_diskCollar_onI_zero ⟨z, mem_sphere_zero_iff_norm.2 h⟩).symm)
    have hst : stabilizer (orthogonalGroup (Fin n) ℝ) (diskPiece hn z) =
        orthogonalStabilizer n 2 := by
      rw [stabilizer_diskPiece, ite_eq_right hne]
    rcases lt_or_ge (z : ℂ).im 0 with h | h
    · rw [stabilizer_sigmaSection_of_lt hn k h, hst]
    · ext A
      rw [mem_stabilizer_sigmaSection_of_ge hn k h, hst]
      exact ((Subgroup.mem_normalizer_iff''.1 (planeRotation_mem_normalizer hn _)) A).symm
  · set z := diskCollar.onI (b, 0)
    have hzb : (z : ℂ) = b := coe_diskCollar_onI_zero b
    have hst : stabilizer (orthogonalGroup (Fin n) ℝ) (diskPiece hn z) =
        orthogonalStabilizer n 1 := by
      rw [stabilizer_diskPiece, ite_eq_left (by rw [hzb, Circle.norm_coe])]
    rcases lt_or_ge (z : ℂ).im 0 with h | h
    · rw [sigmaBoundaryMap_of_le hn k (hzb ▸ h.le)] at hm
      rw [stabilizer_sigmaSection_of_lt hn k h, hst,
        ← conj_mem_iff_of_coset_eq (hHK := orthogonalStabilizer_two_le_one hn) hm]
      simp only [planeRotation_zero, inv_one, one_mul, mul_one]
    · rw [sigmaBoundaryMap_of_ge hn k (hzb ▸ h), ← hzb] at hm
      rw [mem_stabilizer_sigmaSection_of_ge hn k h, hst,
        ← conj_mem_iff_of_coset_eq (hHK := orthogonalStabilizer_two_le_one hn) hm]

end TopComb
