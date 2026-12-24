module

public import TopComb.TransformationGroups.SigmaSelfEquivalenceCovering
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold

/-!
# A chart of `Σ_k^{2n-1}` in which the reflection is linear

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.5
(p. 266), `n ≥ 2`. Let `E` be the self-equivalence of `Σ_k^{2n-1}` given by `ψ(x, y) = (x, θ_x(y))`
and the interchange of the two copies of `S^{n-1} × Dⁿ` (`TopComb.sigmaReflection`), and let `R` be
the rotation of the frames by the angle `-k arcsin(Im z)` (`TopComb.collarAngle`), which is
homotopic to the identity. The part of `Σ_k^{2n-1}` over the points of `D²` with positive real
part is homeomorphic to `S^{n-1} × ℝⁿ`, by a homeomorphism that carries `R ∘ E` to
`(x, u) ↦ (x, -u)`:

* `TopComb.linearChart`: the open embedding `S^{n-1} × ℝⁿ → Σ_k^{2n-1}`. With
  `c = (1 + |u|²)^{-1/2}` the point `(x, u)` goes to `p = (x, c (u - ⟨x, u⟩ x + x))` in the first
  copy if `⟨x, u⟩ ≤ 0`, and to `R(p)` in the second copy if `⟨x, u⟩ ≥ 0`. On the arc
  `D²₊ ∩ S¹ ∩ {Re z ≥ 0}` the rotation `R` is `φ^k`, so that the two definitions agree.
* `TopComb.rotMap_sigmaReflection_linearChart`: the formula for `R ∘ E`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Topology

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-! ### The rotation that extends `φ^k` -/

/-- **The angle `-k arcsin(Im z)`** on both copies of `S^{n-1} × Dⁿ`. -/
def collarAngle (k : ℤ) : SigmaAngle where
  lower z := -(k * Real.arcsin z.im)
  upper z := -(k * Real.arcsin z.im)
  continuous_lower :=
    (continuous_const.mul (Real.continuous_arcsin.comp Complex.continuous_im)).neg
  continuous_upper :=
    (continuous_const.mul (Real.continuous_arcsin.comp Complex.continuous_im)).neg
  sin_lower z _ him := by rw [him, Real.arcsin_zero, mul_zero, neg_zero, Real.sin_zero]
  sin_upper z _ him := by rw [him, Real.arcsin_zero, mul_zero, neg_zero, Real.sin_zero]
  arc _ _ _ := rfl

theorem collarAngle_lower (k : ℤ) (z : ℂ) :
    (collarAngle k).lower z = -(k * Real.arcsin z.im) := rfl

/-- The rotation of `S^{n-1} × Dⁿ` by the angle `-k arcsin(Im z)`. -/
def collarRot (k : ℤ) (p : SigmaPiece n) : SigmaPiece n := rotPieceFun (collarAngle k).sin_lower p

theorem collarRot_smul (k : ℤ) (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    collarRot k (A • p) = A • collarRot k p :=
  rotPieceFun_smul (collarAngle k).sin_lower A p

theorem halfDiskCoord_collarRot (k : ℤ) (p : SigmaPiece n) :
    (collarRot k p).halfDiskCoord = p.halfDiskCoord :=
  halfDiskCoord_rotPieceFun (collarAngle k).sin_lower p

theorem continuous_collarRot (k : ℤ) : Continuous (collarRot (n := n) k) :=
  continuous_rotPieceFun (collarAngle k).sin_lower (collarAngle k).continuous_lower.continuousOn

theorem collarRot_crossSection (k : ℤ) {z : ℂ} (hz : z ∈ halfDisk) :
    collarRot k (sigmaCrossSection hn z hz.1) =
      planeRotation hn (-(k * Real.arcsin z.im)) • sigmaCrossSection hn z hz.1 :=
  rotPieceFun_sigmaCrossSection hn (collarAngle k).sin_lower hz

include hn in
theorem collarRot_bijective (k : ℤ) : Function.Bijective (collarRot (n := n) k) :=
  (rotPiece hn (collarAngle k).continuous_lower.continuousOn
    (collarAngle k).sin_lower : SigmaPiece n ≃ₜ SigmaPiece n).bijective

include hn in
/-- **`R = φ^k`** at the points `(x, y)` of the torus with `⟨x, y⟩ ≥ 0`. -/
theorem sigmaPhi_zpow_eq_collarRot (k : ℤ) (a : SigmaTorus n) (ha : 0 ≤ ⟪a.val.fst, a.val.snd⟫) :
    ((sigmaPhi n ^ k) a).val = collarRot k a.val := by
  obtain ⟨A, hA⟩ := exists_smul_eq_sigmaCrossSection hn a.val
  set z := a.val.halfDiskCoord with hz
  have hzm : z ∈ halfDisk := a.val.halfDiskCoord_mem
  have hre : 0 ≤ z.re := by rwa [hz, SigmaPiece.halfDiskCoord_re]
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, SigmaPiece.norm_halfDiskCoord, a.val_mem, ← hz, Complex.normSq_apply] at h
    linarith
  have him : z.im ≤ 1 := by nlinarith [hzm.2]
  have hsin : Real.sin (Real.arcsin z.im) = z.im :=
    Real.sin_arcsin (by linarith [hzm.2]) him
  have hcos : Real.cos (Real.arcsin z.im) = z.re := by
    rw [Real.cos_arcsin, show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre]
  have hAa : A • a = torusSection hn (Real.arcsin z.im) := by
    refine SigmaTorus.val_injective ?_
    rw [SigmaTorus.val_smul, hA, torusSection_val]
    have hzz : z = (⟨Real.cos (Real.arcsin z.im), Real.sin (Real.arcsin z.im)⟩ : ℂ) :=
      Complex.ext_iff.2 ⟨hcos.symm, hsin.symm⟩
    exact sigmaCrossSection_congr hn hzz _ _
  refine (MulAction.injective A) ?_
  change A • ((sigmaPhi n ^ k) a).val = A • collarRot k a.val
  rw [← SigmaTorus.val_smul, ← sigmaPhi_zpow_smul, hAa, sigmaPhi_zpow_torusSection,
    SigmaTorus.val_smul, ← hAa, SigmaTorus.val_smul, ← collarRot_smul, hA,
    collarRot_crossSection hn k hzm]

theorem sigmaPsi_crossSection {z : ℂ} (hz : ‖z‖ ≤ 1) :
    sigmaPsi n (sigmaCrossSection hn z hz) = planeFlip hn • sigmaCrossSection hn z hz := by
  refine SigmaPiece.ext ?_ ?_
  · rw [sigmaPsi_fst, SigmaPiece.smul_fst]
    exact (planeFlip_smul_sigmaE0 hn).symm
  · rw [sigmaPsi_snd, SigmaPiece.smul_snd]
    change sigmaTheta (sigmaE0 hn) (z.re • sigmaE0 hn + z.im • sigmaE1 hn) =
      planeFlip hn • (z.re • sigmaE0 hn + z.im • sigmaE1 hn)
    rw [sigmaTheta_def, inner_sigmaE, smul_add, smul_comm _ z.re, smul_comm _ z.im,
      planeFlip_smul_sigmaE0, planeFlip_smul_sigmaE1]
    module

theorem planeRotation_flip_rotation (α : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    planeRotation hn α • planeFlip hn • planeRotation hn α • sigmaCrossSection hn z hz =
      planeFlip hn • sigmaCrossSection hn z hz := by
  have h0 : planeRotation hn α • planeFlip hn • planeRotation hn α • sigmaE0 hn =
      planeFlip hn • sigmaE0 hn := by
    rw [planeRotation_smul_sigmaE0, smul_add, smul_comm _ (Real.cos α), smul_comm _ (Real.sin α),
      planeFlip_smul_sigmaE0, planeFlip_smul_sigmaE1, smul_add, smul_comm _ (Real.cos α),
      smul_comm _ (Real.sin α), smul_neg, planeRotation_smul_sigmaE0, planeRotation_smul_sigmaE1]
    have h := Real.sin_sq_add_cos_sq α
    calc _ = (Real.sin α ^ 2 + Real.cos α ^ 2) • sigmaE0 hn := by module
      _ = sigmaE0 hn := by rw [h, one_smul]
  have h1 : planeRotation hn α • planeFlip hn • planeRotation hn α • sigmaE1 hn =
      planeFlip hn • sigmaE1 hn := by
    rw [planeRotation_smul_sigmaE1, smul_add, smul_comm _ (-Real.sin α),
      smul_comm _ (Real.cos α), planeFlip_smul_sigmaE0, planeFlip_smul_sigmaE1, smul_add,
      smul_comm _ (-Real.sin α), smul_comm _ (Real.cos α), smul_neg, planeRotation_smul_sigmaE0,
      planeRotation_smul_sigmaE1]
    have h := Real.sin_sq_add_cos_sq α
    calc _ = -((Real.sin α ^ 2 + Real.cos α ^ 2) • sigmaE1 hn) := by module
      _ = -sigmaE1 hn := by rw [h, one_smul]
  refine SigmaPiece.ext ?_ ?_
  · simp only [SigmaPiece.smul_fst]
    exact h0
  · simp only [SigmaPiece.smul_snd]
    change planeRotation hn α • planeFlip hn • planeRotation hn α •
      (z.re • sigmaE0 hn + z.im • sigmaE1 hn) = planeFlip hn •
      (z.re • sigmaE0 hn + z.im • sigmaE1 hn)
    simp only [smul_add, smul_comm _ z.re, smul_comm _ z.im, h0, h1]

include hn in
/-- **`R ψ R = ψ`.** -/
theorem collarRot_sigmaPsi_collarRot (k : ℤ) (p : SigmaPiece n) :
    collarRot k (sigmaPsi n (collarRot k p)) = sigmaPsi n p := by
  refine sigmaPiece_ext_crossSection hn (F := fun p => collarRot k (sigmaPsi n (collarRot k p)))
    (F' := sigmaPsi n) (fun A q => ?_) sigmaPsi_smul (fun z hz => ?_) p
  · rw [collarRot_smul, sigmaPsi_smul, collarRot_smul]
  · rw [collarRot_crossSection hn k hz, sigmaPsi_smul, sigmaPsi_crossSection, collarRot_smul,
      collarRot_smul, collarRot_crossSection hn k hz]
    exact planeRotation_flip_rotation hn _ hz.1

/-! ### The linear chart -/

/-- The number `(1 + |u|²)^{-1/2}`. -/
def linearScale (u : EuclideanSpace ℝ (Fin n)) : ℝ := (√(1 + ‖u‖ ^ 2))⁻¹

theorem linearScale_pos (u : EuclideanSpace ℝ (Fin n)) : 0 < linearScale u :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem linearScale_sq (u : EuclideanSpace ℝ (Fin n)) :
    linearScale u ^ 2 * (1 + ‖u‖ ^ 2) = 1 := by
  have h : 0 < 1 + ‖u‖ ^ 2 := by positivity
  rw [linearScale, inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem continuous_linearScale : Continuous (linearScale (n := n)) :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀ fun u =>
    (inv_pos.1 (linearScale_pos u)).ne'

theorem linearScale_neg (u : EuclideanSpace ℝ (Fin n)) : linearScale (-u) = linearScale u := by
  rw [linearScale, linearScale, norm_neg]

/-- The vector `c (u - ⟨x, u⟩ x + x)`, `c = (1 + |u|²)^{-1/2}`. -/
def linearVec (x u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  linearScale u • (u - ⟪x, u⟫ • x + x)

theorem inner_linearVec {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (u : EuclideanSpace ℝ (Fin n)) : ⟪x, linearVec x u⟫ = linearScale u := by
  have h : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [linearVec, real_inner_smul_right, inner_add_right, inner_sub_right, real_inner_smul_right, h]
  ring

theorem norm_linearVec_sq {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖linearVec x u‖ ^ 2 = 1 - (linearScale u * ⟪x, u⟫) ^ 2 := by
  have h : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have h2 := linearScale_sq u
  rw [linearVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h, real_inner_comm x u]
  rw [← real_inner_self_eq_norm_sq] at h2
  linear_combination h2

/-- The point `(x, c (u - ⟨x, u⟩ x + x))` of `S^{n-1} × Dⁿ`. -/
def linearPiece (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    SigmaPiece n :=
  SigmaPiece.mk q.1 (linearVec q.1 q.2) (norm_eq_of_mem_sphere q.1) (by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_linearVec_sq (norm_eq_of_mem_sphere q.1)]
    nlinarith [sq_nonneg (linearScale q.2 * ⟪(q.1 : EuclideanSpace ℝ (Fin n)), q.2⟫)])

theorem linearPiece_fst (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    (linearPiece q).fst = q.1 := rfl

theorem linearPiece_snd (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    (linearPiece q).snd = linearVec q.1 q.2 := rfl

/-- The number `⟨x, u⟩`. -/
def linearHeight (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪(q.1 : EuclideanSpace ℝ (Fin n)), q.2⟫

theorem continuous_linearHeight : Continuous (linearHeight (n := n)) :=
  (continuous_subtype_val.comp continuous_fst).inner continuous_snd

theorem inner_linearPiece
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    ⟪(linearPiece q).fst, (linearPiece q).snd⟫ = linearScale q.2 := by
  rw [linearPiece_fst, linearPiece_snd, inner_linearVec (norm_eq_of_mem_sphere q.1)]

theorem norm_linearPiece_sq
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    ‖(linearPiece q).snd‖ ^ 2 = 1 - (linearScale q.2 * linearHeight q) ^ 2 := by
  rw [linearPiece_snd, norm_linearVec_sq (norm_eq_of_mem_sphere q.1), linearHeight]

theorem linearPiece_mem_iff
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    linearPiece q ∈ sigmaTorus n ↔ linearHeight q = 0 := by
  have h := norm_linearPiece_sq q
  have h0 := (linearScale_pos q.2).ne'
  constructor
  · intro hq
    rw [show ‖(linearPiece q).snd‖ = 1 from hq] at h
    have : (linearScale q.2 * linearHeight q) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left h0
  · intro hq
    rw [hq, mul_zero, zero_pow two_ne_zero, sub_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem continuous_linearPiece : Continuous (linearPiece (n := n)) := by
  have cx : Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n) =>
    (q.1 : EuclideanSpace ℝ (Fin n)) := continuous_subtype_val.comp continuous_fst
  exact SigmaPiece.continuous_mk cx ((continuous_linearScale.comp continuous_snd).smul
    ((continuous_snd.sub (continuous_linearHeight.smul cx)).add cx)) _ _

theorem linearVec_neg {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (u : EuclideanSpace ℝ (Fin n)) :
    linearVec x (-u) = (2 * ⟪x, linearVec x u⟫) • x - linearVec x u := by
  rw [inner_linearVec hx, linearVec, linearVec, linearScale_neg, inner_neg_right]
  module

/-- `(x, -u)` corresponds to `ψ`. -/
theorem linearPiece_neg
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    linearPiece (q.1, -q.2) = sigmaPsi n (linearPiece q) := by
  refine SigmaPiece.ext ?_ ?_
  · rw [sigmaPsi_fst, linearPiece_fst, linearPiece_fst]
  · rw [sigmaPsi_snd, sigmaTheta_def, linearPiece_fst, linearPiece_snd, linearPiece_snd]
    exact linearVec_neg (norm_eq_of_mem_sphere q.1) q.2

theorem linearHeight_neg
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    linearHeight (q.1, -q.2) = -linearHeight q := inner_neg_right _ _

/-- The point `(x, u)` is determined by `linearPiece` and `⟨x, u⟩`. -/
theorem eq_of_linearPiece_eq
    {q q' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)}
    (h : linearPiece q = linearPiece q') (ht : linearHeight q = linearHeight q') : q = q' := by
  have hx : (q.1 : EuclideanSpace ℝ (Fin n)) = q'.1 := congrArg SigmaPiece.fst h
  have hc : linearScale q.2 = linearScale q'.2 := by
    rw [← inner_linearPiece, ← inner_linearPiece, h]
  have hy := congrArg SigmaPiece.snd h
  rw [linearPiece_snd, linearPiece_snd, linearVec, linearVec, ← hc] at hy
  have hy' := smul_right_injective _ (linearScale_pos q.2).ne' hy
  change q.2 - linearHeight q • (q.1 : EuclideanSpace ℝ (Fin n)) + q.1 =
    q'.2 - linearHeight q' • (q'.1 : EuclideanSpace ℝ (Fin n)) + q'.1 at hy'
  rw [← hx, ← ht] at hy'
  exact Prod.ext (Subtype.ext hx) (sub_left_injective (add_right_cancel hy'))

/-- Every point of `S^{n-1} × Dⁿ` with `⟨x, y⟩ > 0` is given by `linearPiece`, with either sign of
`⟨x, u⟩`. -/
theorem exists_linearPiece_eq (p : SigmaPiece n) (hs : 0 < ⟪p.fst, p.snd⟫) {ε : ℝ}
    (hε : ε ^ 2 = 1) : ∃ q, linearPiece q = p ∧ linearScale q.2 = ⟪p.fst, p.snd⟫ ∧
      0 ≤ ε * linearHeight q := by
  set x := p.fst with hx
  set y := p.snd with hy
  set s := ⟪x, y⟫ with hsd
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, p.norm_fst, one_pow]
  have hy1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [p.norm_snd_le, norm_nonneg y]
  set τ := ε * (√(1 - ‖y‖ ^ 2) / s) with hτ
  have hτ2 : s ^ 2 * τ ^ 2 = 1 - ‖y‖ ^ 2 := by
    rw [hτ, mul_pow, hε, one_mul, div_pow, Real.sq_sqrt hy1]
    field_simp
  let u := s⁻¹ • y - x + τ • x
  have hs' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hxu : ⟪x, u⟫ = τ := by
    simp only [u, inner_add_right, inner_sub_right, real_inner_smul_right, hxx, ← hsd]
    linear_combination hs'
  have hu : s ^ 2 * (1 + ‖u‖ ^ 2) = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have hyy : ⟪y, y⟫ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    simp only [u, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hxx, real_inner_comm x y, ← hsd, hyy]
    linear_combination hτ2 + ((s * s⁻¹ + 1) * ‖y‖ ^ 2 + 2 * s ^ 2 * (τ - 1)) * hs'
  have hc : linearScale u = s := by
    have h2 := linearScale_sq u
    have h3 : linearScale u ^ 2 = s ^ 2 := by
      have h0 : (1 + ‖u‖ ^ 2) ≠ 0 := by positivity
      exact mul_right_cancel₀ h0 (h2.trans hu.symm)
    exact (sq_eq_sq₀ (linearScale_pos u).le hs.le).1 h3
  refine ⟨(⟨x, mem_sphere_zero_iff_norm.2 p.norm_fst⟩, u), SigmaPiece.ext rfl ?_, hc, ?_⟩
  · rw [linearPiece_snd]
    change linearVec x u = y
    rw [linearVec, hc, hxu]
    calc _ = (s * s⁻¹) • y := by
          simp only [u]
          module
      _ = y := by rw [hs', one_smul]
  · change 0 ≤ ε * ⟪x, u⟫
    rw [hxu, hτ, ← mul_assoc, ← sq, hε, one_mul]
    exact div_nonneg (Real.sqrt_nonneg _) hs.le

open SigmaSpace in
variable (n) in
/-- **The chart `S^{n-1} × ℝⁿ → Σ_k^{2n-1}`** onto the part over `{Re z > 0}`. -/
def linearChart (k : ℤ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) : SigmaSpace n k :=
  if linearHeight q ≤ 0 then inl (linearPiece q) else inr (collarRot k (linearPiece q))

section LinearChart

open SigmaSpace

variable (k : ℤ)

theorem linearChart_of_le
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)}
    (h : linearHeight q ≤ 0) : linearChart n k q = inl (linearPiece q) := ite_eq_left h

include hn

theorem linearChart_of_ge
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)}
    (h : 0 ≤ linearHeight q) : linearChart n k q = inr (collarRot k (linearPiece q)) := by
  rcases h.eq_or_lt with h1 | h1
  · rw [linearChart_of_le k h1.ge]
    have hm := (linearPiece_mem_iff q).2 h1.symm
    have h2 := sigmaPhi_zpow_eq_collarRot hn k (SigmaTorus.ofMem _ hm) (by
      rw [SigmaTorus.val_ofMem, inner_linearPiece]
      exact (linearScale_pos _).le)
    rw [SigmaTorus.val_ofMem] at h2
    rw [← h2, ← inl_torus, SigmaTorus.val_ofMem]
  · rw [linearChart, ite_eq_right h1.not_ge]

theorem continuous_linearChart : Continuous (linearChart n k) := by
  have hcover : {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n) |
      linearHeight q ≤ 0} ∪ {q | 0 ≤ linearHeight q} = univ :=
    eq_univ_of_forall fun q => le_total (linearHeight q) 0
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_linearHeight continuous_const)
    (isClosed_le continuous_const continuous_linearHeight)
  · exact (continuous_inl.comp continuous_linearPiece).continuousOn.congr
      fun q hq => linearChart_of_le k hq
  · exact (continuous_inr.comp ((continuous_collarRot k).comp continuous_linearPiece)).continuousOn
      |>.congr fun q hq => linearChart_of_ge hn k hq

theorem diskCoord_linearChart_re
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    (diskCoord n k (linearChart n k q)).re = linearScale q.2 := by
  rcases le_total (linearHeight q) 0 with h | h
  · rw [linearChart_of_le k h, diskCoord_inl, halfDiskLower_re, SigmaPiece.halfDiskCoord_re,
      inner_linearPiece]
  · rw [linearChart_of_ge hn k h, diskCoord_inr, halfDiskUpper_re, halfDiskCoord_collarRot,
      SigmaPiece.halfDiskCoord_re, inner_linearPiece]

theorem linearChart_injective : Function.Injective (linearChart n k) := by
  have hsq : ∀ {q q' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)},
      linearPiece q = linearPiece q' → linearHeight q ^ 2 = linearHeight q' ^ 2 :=
    fun {q q'} h => by
      have h1 := norm_linearPiece_sq q
      have h2 := norm_linearPiece_sq q'
      have hc : linearScale q.2 = linearScale q'.2 := by
        rw [← inner_linearPiece, ← inner_linearPiece, h]
      rw [h, h2, hc] at h1
      have h0 := pow_ne_zero 2 (linearScale_pos q'.2).ne'
      refine mul_left_cancel₀ h0 ?_
      linear_combination h1
  have hmix : ∀ {q q' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)},
      linearHeight q ≤ 0 → 0 < linearHeight q' → linearChart n k q ≠ linearChart n k q' :=
    fun {q q'} h h' he => by
      rw [linearChart_of_le k h, linearChart_of_ge hn k h'.le] at he
      have h1 := (mem_sigmaTorus_of_inl_eq_inr he).2
      rw [SigmaPiece.mem_sigmaTorus_iff, halfDiskCoord_collarRot,
        ← SigmaPiece.mem_sigmaTorus_iff, linearPiece_mem_iff] at h1
      exact h'.ne' h1
  intro q q' he
  rcases le_or_gt (linearHeight q) 0 with h | h <;> rcases le_or_gt (linearHeight q') 0 with h' | h'
  · rw [linearChart_of_le k h, linearChart_of_le k h'] at he
    have hp := SigmaSpace.inl_injective he
    exact eq_of_linearPiece_eq hp (by nlinarith [hsq hp])
  · exact (hmix h h' he).elim
  · exact (hmix h' h he.symm).elim
  · rw [linearChart_of_ge hn k h.le, linearChart_of_ge hn k h'.le] at he
    have hp := (collarRot_bijective hn k).1 (inr_injective he)
    exact eq_of_linearPiece_eq hp ((sq_eq_sq₀ h.le h'.le).1 (hsq hp))

theorem image_linearChart_ball {r : ℝ} (hr : 0 < r) :
    linearChart n k '' {q | ‖q.2‖ < r} =
      {z | (√(1 + r ^ 2))⁻¹ < (diskCoord n k z).re} := by
  have hiff : ∀ u : EuclideanSpace ℝ (Fin n), (√(1 + r ^ 2))⁻¹ < linearScale u ↔ ‖u‖ < r :=
    fun u => by
      rw [linearScale, inv_lt_inv₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_pos.2 (by positivity)), Real.sqrt_lt_sqrt_iff (by positivity),
        add_lt_add_iff_left, sq_lt_sq₀ (norm_nonneg u) hr.le]
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_ofPred_eq, diskCoord_linearChart_re hn]
    exact (hiff _).2 hq
  · intro hz
    rw [mem_ofPred_eq] at hz
    have hs : 0 < (diskCoord n k z).re :=
      (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).trans hz
    have hfin : ∀ q, linearChart n k q = z → z ∈ linearChart n k '' {q | ‖q.2‖ < r} :=
      fun q hq => ⟨q, (hiff _).1 (by rwa [← diskCoord_linearChart_re hn k q, hq]), hq⟩
    rcases inl_or_inr z with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [← hp, diskCoord_inl, halfDiskLower_re, SigmaPiece.halfDiskCoord_re] at hs
      obtain ⟨q, hq, -, hq0⟩ := exists_linearPiece_eq p hs (ε := -1) (by norm_num)
      exact hfin q (by rw [linearChart_of_le k (by linarith), hq, hp])
    · obtain ⟨p', rfl⟩ := (collarRot_bijective hn k).2 p
      rw [← hp, diskCoord_inr, halfDiskUpper_re, halfDiskCoord_collarRot,
        SigmaPiece.halfDiskCoord_re] at hs
      obtain ⟨q, hq, -, hq0⟩ := exists_linearPiece_eq p' hs (ε := 1) (by norm_num)
      exact hfin q (by rw [linearChart_of_ge hn k (by linarith), hq, hp])

/-- **The linear chart is an open embedding.** -/
theorem isOpenEmbedding_linearChart : IsOpenEmbedding (linearChart n k) := by
  refine isOpenEmbedding_of_isOpen_image (continuous_linearChart hn k)
    (linearChart_injective hn k) fun q => ?_
  have hr : 0 < ‖q.2‖ + 1 := by positivity
  refine ⟨{p | ‖p.2‖ < ‖q.2‖ + 1}, univ ×ˢ closedBall 0 (‖q.2‖ + 1),
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const,
    isCompact_univ.prod (isCompact_closedBall _ _), by
      rw [mem_ofPred_eq]
      linarith, fun p hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, ?_⟩
  rw [image_linearChart_ball hn k hr]
  exact isOpen_lt continuous_const (Complex.continuous_re.comp (diskCoord n k).continuous)

/-- **`R ∘ E` is `(x, u) ↦ (x, -u)` in the linear chart.** -/
theorem rotMap_sigmaReflection_linearChart
    (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    (collarAngle k).rotMap hn k (sigmaReflection n k (linearChart n k q)) =
      linearChart n k (q.1, -q.2) := by
  rcases le_total (linearHeight q) 0 with h | h
  · rw [linearChart_of_le k h, linearChart_of_ge hn k (by rw [linearHeight_neg]; linarith),
      sigmaReflection_inl, SigmaAngle.rotMap_inr, linearPiece_neg]
    rfl
  · rw [linearChart_of_ge hn k h, linearChart_of_le k (by rw [linearHeight_neg]; linarith),
      sigmaReflection_inr, SigmaAngle.rotMap_inl, linearPiece_neg]
    exact congrArg inl (collarRot_sigmaPsi_collarRot hn k (linearPiece q))

end LinearChart

end TopComb
