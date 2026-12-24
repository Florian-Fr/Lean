module

public import TopComb.TransformationGroups.HalfTurnClassify
public import TopComb.TransformationGroups.SelfEquivalenceBasic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Rotations of the frames in `Σ_k^{2n-1}`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.5
(p. 266), `n ≥ 2`. A point `(x, y)` of `S^{n-1} × Dⁿ` spans, together with its frame, a plane; the
rotation by the angle `Θ(z)` in this plane, `z ∈ D²₊` the cross-section coordinate of `(x, y)`,
is a self-equivalence over `D²₊` if `Θ ∈ πℤ` over the diameter (`TopComb.rotPiece`).

* `TopComb.exists_eq_rotPiece`: a self-equivalence of `S^{n-1} × Dⁿ` over `D²₊` whose path in
  `O(2)` lies in `SO(2)` is such a rotation.
* `TopComb.continuous_rotPieceFun_family`: the rotation depends continuously on parameters.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval Topology Filter

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-! ### Rotations with parameters -/

/-- **Rotations of the frames depend continuously on parameters.** -/
theorem continuous_rotPieceFun_family {Z : Type*} [TopologicalSpace Z] {Θ : Z → ℂ → ℝ}
    (hΘ : ∀ s, ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ s z) = 0)
    (hc : Continuous fun q : Z × ℂ => Θ q.1 q.2) :
    Continuous fun q : Z × SigmaPiece n => rotPieceFun (hΘ q.1) q.2 := by
  have cα : Continuous fun q : Z × SigmaPiece n => Θ q.1 q.2.halfDiskCoord :=
    hc.comp (continuous_fst.prodMk (SigmaPiece.continuous_halfDiskCoord.comp continuous_snd))
  have cp : Continuous fun q : Z × SigmaPiece n => q.2.perp :=
    SigmaPiece.continuous_perp.comp continuous_snd
  have cf : Continuous fun q : Z × SigmaPiece n => q.2.fst :=
    SigmaPiece.continuous_fst.comp continuous_snd
  have cu : Continuous fun q : Z × SigmaPiece n =>
      Real.sin (Θ q.1 q.2.halfDiskCoord) • q.2.unitPerp := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    by_cases h0 : q₀.2.perp = 0
    · have hs0 : Real.sin (Θ q₀.1 q₀.2.halfDiskCoord) = 0 :=
        sin_rotPiece_of_perp_eq_zero (hΘ q₀.1) h0
      rw [ContinuousAt, hs0, zero_smul]
      refine squeeze_zero_norm
        (a := fun q : Z × SigmaPiece n => |Real.sin (Θ q.1 q.2.halfDiskCoord)|) (fun q => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) q.2.norm_unitPerp_le
      · have := ((Real.continuous_sin.comp cα).abs).tendsto q₀
        simpa [hs0] using this
    · exact ((Real.continuous_sin.comp cα).continuousAt).smul
        (((continuous_norm.comp cp).continuousAt.inv₀ (norm_ne_zero_iff.2 h0)).smul
          cp.continuousAt)
  have cfst : Continuous fun q : Z × SigmaPiece n => rotPieceFst (Θ q.1) q.2 :=
    ((Real.continuous_cos.comp cα).smul cf).add cu
  refine SigmaPiece.continuous_mk cfst ?_ (fun q => norm_rotPieceFst (hΘ q.1) q.2)
    fun q => (norm_rotPieceSnd (hΘ q.1) q.2).trans_le q.2.norm_snd_le
  exact (((SigmaPiece.continuous_inner_fst_snd.comp continuous_snd).smul cfst).add
    ((Real.continuous_cos.comp cα).smul cp)).sub
    (((continuous_norm.comp cp).mul (Real.continuous_sin.comp cα)).smul cf)

/-- The rotation depends only on the value of the angle at the cross-section coordinate, modulo
`2π`. -/
theorem rotPieceFun_congr {Θ Θ' : ℂ → ℝ} (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0)
    (hΘ' : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ' z) = 0) {p : SigmaPiece n}
    (hc : Real.cos (Θ p.halfDiskCoord) = Real.cos (Θ' p.halfDiskCoord))
    (hs : Real.sin (Θ p.halfDiskCoord) = Real.sin (Θ' p.halfDiskCoord)) :
    rotPieceFun hΘ p = rotPieceFun hΘ' p := by
  have h1 : rotPieceFst Θ p = rotPieceFst Θ' p := by rw [rotPieceFst, rotPieceFst, hc, hs]
  refine SigmaPiece.ext h1 ?_
  change rotPieceSnd Θ p = rotPieceSnd Θ' p
  rw [rotPieceSnd, rotPieceSnd, h1, hc, hs]

/-! ### Self-equivalences of `S^{n-1} × Dⁿ` over `D²₊` are rotations -/

/-- A retraction of `ℂ` onto `D²₊`. -/
def halfDiskRetract (z : ℂ) : halfDisk :=
  ⟨((max 1 ‖z‖)⁻¹ : ℝ) • (⟨z.re, |z.im|⟩ : ℂ), by
    have h1 : (0 : ℝ) < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    have h2 : ‖(⟨z.re, |z.im|⟩ : ℂ)‖ = ‖z‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, sq_abs]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, h2, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_one₀ h1]
      exact le_max_right _ _
    · rw [Complex.smul_im]
      exact smul_nonneg (inv_nonneg.2 h1.le) (abs_nonneg _)⟩

theorem continuous_halfDiskRetract : Continuous halfDiskRetract := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.max continuous_norm).inv₀ fun z =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne').smul
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk Complex.continuous_im.abs))

theorem halfDiskRetract_of_mem {z : ℂ} (hz : z ∈ halfDisk) : halfDiskRetract z = ⟨z, hz⟩ := by
  refine Subtype.ext ?_
  change ((max 1 ‖z‖)⁻¹ : ℝ) • (⟨z.re, |z.im|⟩ : ℂ) = z
  rw [max_eq_left hz.1, inv_one, one_smul, abs_of_nonneg hz.2]

/-- **A self-equivalence of `S^{n-1} × Dⁿ` over `D²₊` with path in `SO(2)` is a rotation of the
frames** by a continuous angle. -/
theorem exists_eq_rotPiece (β : pieceGroup n) {θ : C(I, ℝ)}
    (hθ : IsHalfTurnFrame hn (pieceGroup.restrict β) θ false) :
    ∃ (Θ : C(ℂ, ℝ)) (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0),
      β = rotPiece hn Θ.continuous.continuousOn hΘ := by
  set B : SigmaPiece n ≃ₜ SigmaPiece n := (β : SigmaPiece n ≃ₜ SigmaPiece n) with hB
  let q : halfDisk → SigmaPiece n := fun z => B (sigmaCrossSection hn z.1 z.2.1)
  have cq : Continuous q := B.continuous.comp (continuous_sigmaCrossSection hn)
  have hfix : ∀ z, ∀ A ∈ orthogonalStabilizer n 2, A • q z = q z := fun z A hA => by
    change A • B _ = B _
    rw [← pieceGroup.map_smul, smul_sigmaCrossSection_of_mem_two hn hA]
  have hfst : ∀ z, (q z).fst = ⟪sigmaE0 hn, (q z).fst⟫ • sigmaE0 hn +
      ⟪sigmaE1 hn, (q z).fst⟫ • sigmaE1 hn := fun z =>
    eq_of_forall_orthogonalStabilizer_two hn fun A hA => by
      rw [← SigmaPiece.smul_fst, hfix z A hA]
  have hsnd : ∀ z, (q z).snd = ⟪sigmaE0 hn, (q z).snd⟫ • sigmaE0 hn +
      ⟪sigmaE1 hn, (q z).snd⟫ • sigmaE1 hn := fun z =>
    eq_of_forall_orthogonalStabilizer_two hn fun A hA => by
      rw [← SigmaPiece.smul_snd, hfix z A hA]
  set a₀ : halfDisk → ℝ := fun z => ⟪sigmaE0 hn, (q z).fst⟫ with ha₀
  set a₁ : halfDisk → ℝ := fun z => ⟪sigmaE1 hn, (q z).fst⟫ with ha₁
  set b₀ : halfDisk → ℝ := fun z => ⟪sigmaE0 hn, (q z).snd⟫ with hb₀
  set b₁ : halfDisk → ℝ := fun z => ⟪sigmaE1 hn, (q z).snd⟫ with hb₁
  have ca₀ : Continuous a₀ := continuous_const.inner (SigmaPiece.continuous_fst.comp cq)
  have ca₁ : Continuous a₁ := continuous_const.inner (SigmaPiece.continuous_fst.comp cq)
  have cb₀ : Continuous b₀ := continuous_const.inner (SigmaPiece.continuous_snd.comp cq)
  have cb₁ : Continuous b₁ := continuous_const.inner (SigmaPiece.continuous_snd.comp cq)
  have hcoord : ∀ z, (q z).halfDiskCoord = z := fun z => by
    change (B _).halfDiskCoord = _
    rw [pieceGroup.halfDiskCoord_apply, halfDiskCoord_sigmaCrossSection hn z.2]
  have na : ∀ z, a₀ z ^ 2 + a₁ z ^ 2 = 1 := fun z => by
    rw [← norm_sq_sigmaE hn, ← hfst z, SigmaPiece.norm_fst, one_pow]
  have nb : ∀ z : halfDisk, b₀ z ^ 2 + b₁ z ^ 2 = z.1.re ^ 2 + z.1.im ^ 2 := fun z => by
    rw [← norm_sq_sigmaE hn, ← hsnd z, ← SigmaPiece.norm_halfDiskCoord, hcoord, Complex.sq_norm,
      Complex.normSq_apply, sq, sq]
  have iab : ∀ z : halfDisk, a₀ z * b₀ z + a₁ z * b₁ z = z.1.re := fun z => by
    have h := congrArg Complex.re (hcoord z)
    rw [SigmaPiece.halfDiskCoord_re] at h
    rw [← h]
    conv_rhs => rw [hfst z, hsnd z]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0]
    ring
  -- The angle: a lift of the circle map `a₀ + a₁ i`, extended to `ℂ` by the retraction.
  have hmem : ∀ z, (a₀ z : ℂ) + (a₁ z : ℂ) * Complex.I ∈ Submonoid.unitSphere ℂ := fun z => by
    simp [Submonoid.unitSphere, Complex.norm_add_mul_I, na z]
  have hcc : Continuous fun z => (a₀ z : ℂ) + (a₁ z : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp ca₀).add
      ((Complex.continuous_ofReal.comp ca₁).mul continuous_const)
  let c : C(ℂ, Circle) := ⟨fun w => ⟨_, hmem (halfDiskRetract w)⟩,
    (hcc.comp continuous_halfDiskRetract).subtype_mk fun w => hmem (halfDiskRetract w)⟩
  obtain ⟨Θ, ⟨-, hΘc⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c 0
    (Complex.arg (c 0)) (Circle.exp_arg _)
  have hexp : ∀ z (hz : z ∈ halfDisk), (Circle.exp (Θ z) : ℂ) =
      (a₀ ⟨z, hz⟩ : ℂ) + (a₁ ⟨z, hz⟩ : ℂ) * Complex.I := fun z hz => by
    have h := congrArg Subtype.val (congrFun hΘc z)
    have h' : (c z : ℂ) = (a₀ (halfDiskRetract z) : ℂ) + (a₁ (halfDiskRetract z) : ℂ) *
      Complex.I := rfl
    rw [halfDiskRetract_of_mem hz] at h'
    exact h.trans h'
  have hcos : ∀ z (hz : z ∈ halfDisk), Real.cos (Θ z) = a₀ ⟨z, hz⟩ := fun z hz => by
    have := congrArg Complex.re (hexp z hz)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hsin : ∀ z (hz : z ∈ halfDisk), Real.sin (Θ z) = a₁ ⟨z, hz⟩ := fun z hz => by
    have := congrArg Complex.im (hexp z hz)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  have hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0 := fun z hz him => by
    rw [hsin z hz]
    have h := eq_of_forall_orthogonalStabilizer_one hn (v := (q ⟨z, hz⟩).fst) fun A hA => by
      rw [← SigmaPiece.smul_fst]
      change (A • B _).fst = (B _).fst
      rw [← pieceGroup.map_smul, smul_sigmaCrossSection_of_mem_one hn hA _ him]
    have := congrArg (fun w => ⟪sigmaE1 hn, w⟫) h
    simpa only [real_inner_smul_right, inner_sigmaE1_sigmaE0, mul_zero] using this
  -- The second coordinate in the rotated frame is `± Im z`.
  set l : halfDisk → ℝ := fun z => -a₁ z * b₀ z + a₀ z * b₁ z with hl
  have cl : Continuous l := (ca₁.neg.mul cb₀).add (ca₀.mul cb₁)
  have hl2 : ∀ z : halfDisk, l z ^ 2 = z.1.im ^ 2 := fun z => by
    have h1 := iab z
    have h2 := nb z
    rw [← h1] at h2
    simp only [hl]
    linear_combination h2 + (b₀ z ^ 2 + b₁ z ^ 2) * na z
  have hb₀' : ∀ z : halfDisk, b₀ z = a₀ z * z.1.re - a₁ z * l z := fun z => by
    rw [← iab z]
    simp only [hl]
    linear_combination (-b₀ z) * na z
  have hb₁' : ∀ z : halfDisk, b₁ z = a₁ z * z.1.re + a₀ z * l z := fun z => by
    rw [← iab z]
    simp only [hl]
    linear_combination (-b₁ z) * na z
  -- At `z = i` the sign is positive.
  have hihd : (⟨Real.cos (Real.pi * (1 / 2 : ℝ)), Real.sin (Real.pi * (1 / 2 : ℝ))⟩ : ℂ) ∈
      halfDisk := arc_mem_halfDisk ⟨by norm_num, by norm_num⟩
  set z₁ : halfDisk := ⟨_, hihd⟩ with hz₁
  have hz₁re : z₁.1.re = 0 := by
    change Real.cos (Real.pi * (1 / 2 : ℝ)) = 0
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hz₁im : z₁.1.im = 1 := by
    change Real.sin (Real.pi * (1 / 2 : ℝ)) = 1
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hl1 : l z₁ = 1 := by
    let t₁ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hf := congrArg SigmaTorus.val (hθ t₁)
    rw [pieceGroup.restrict_apply_val, torusSection_val, SigmaTorus.val_smul,
      torusSection_val] at hf
    have hq : q z₁ = frameElt hn (θ t₁) false • sigmaCrossSection hn z₁.1 z₁.2.1 := hf
    have h1 : (q z₁).fst = frameElt hn (θ t₁) false • sigmaE0 hn := congrArg SigmaPiece.fst hq
    have h2 : (q z₁).snd = frameElt hn (θ t₁) false • sigmaE1 hn := by
      have h3 : (sigmaCrossSection hn z₁.1 z₁.2.1).snd = sigmaE1 hn := by
        change z₁.1.re • sigmaE0 hn + z₁.1.im • sigmaE1 hn = _
        rw [hz₁re, hz₁im, zero_smul, one_smul, zero_add]
      rw [hq, SigmaPiece.smul_snd, h3]
    simp only [hl, ha₀, ha₁, hb₀, hb₁, h1, h2, frameElt_smul_sigmaE0, frameElt_smul_sigmaE1,
      boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_smul, inner_add_right,
      real_inner_smul_right, inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1,
      inner_sigmaE1_sigmaE0]
    linear_combination Real.sin_sq_add_cos_sq (θ t₁)
  have hlim : ∀ z : halfDisk, l z = z.1.im := by
    let U : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 < z.im}
    have hUc : Convex ℝ U := by
      have : U = closedBall 0 1 ∩ {z | 0 < z.im} := by
        ext z
        simp only [U, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]
      rw [this]
      exact (convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)
    have hUsub : ∀ z ∈ U, z ∈ halfDisk := fun z hz => ⟨hz.1, hz.2.le⟩
    have : PreconnectedSpace U := Subtype.preconnectedSpace hUc.isPreconnected
    let g : U → ℝ := fun z => l ⟨z, hUsub z z.2⟩ / z.1.im
    have cg : Continuous g := (cl.comp (continuous_subtype_val.subtype_mk _)).div
      (Complex.continuous_im.comp continuous_subtype_val) fun z => z.2.2.ne'
    have hg2 : ∀ z, g z ^ 2 = 1 := fun z => by
      simp only [g, div_pow, hl2]
      exact div_self (pow_ne_zero 2 z.2.2.ne')
    have hz₁U : z₁.1 ∈ U := ⟨z₁.2.1, by rw [hz₁im]; exact zero_lt_one⟩
    have hg1 : g ⟨z₁.1, hz₁U⟩ = 1 := by
      change l z₁ / z₁.1.im = 1
      rw [hl1, hz₁im, div_one]
    intro z
    rcases z.2.2.eq_or_lt with h0 | h0
    · have h2 := hl2 z
      rw [← h0] at h2 ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [h2]; ring)
    · have h1 := eq_of_continuous_sq_eq_one cg hg2 ⟨z.1, z.2.1, h0⟩ ⟨z₁.1, hz₁U⟩
      rw [hg1] at h1
      exact (div_eq_one_iff_eq h0.ne').1 h1
  refine ⟨Θ, hΘ, Subtype.ext (Homeomorph.ext fun p => ?_)⟩
  refine sigmaPiece_ext_crossSection hn (F := B) (F' := rotPieceFun hΘ) (pieceGroup.map_smul β)
    (rotPieceFun_smul hΘ) (fun z hz => ?_) p
  rw [rotPieceFun_sigmaCrossSection hn hΘ hz]
  refine SigmaPiece.ext ?_ ?_
  · change (q ⟨z, hz⟩).fst = planeRotation hn (Θ z) • sigmaE0 hn
    rw [planeRotation_smul_sigmaE0, hfst ⟨z, hz⟩, hcos z hz, hsin z hz]
  · change (q ⟨z, hz⟩).snd = planeRotation hn (Θ z) • (z.re • sigmaE0 hn + z.im • sigmaE1 hn)
    rw [smul_add, smul_comm _ z.re, smul_comm _ z.im, planeRotation_smul_sigmaE0,
      planeRotation_smul_sigmaE1, hsnd ⟨z, hz⟩, hcos z hz, hsin z hz]
    change b₀ ⟨z, hz⟩ • sigmaE0 hn + b₁ ⟨z, hz⟩ • sigmaE1 hn = _
    rw [hb₀', hb₁', hlim]
    module

end TopComb
