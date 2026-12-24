module

public import TopComb.TransformationGroups.HalfTurnFrame
public import TopComb.TransformationGroups.HalfTurnSpaceEquiv

/-!
# Self-equivalences of `S^{n-1} × Dⁿ` over `D²₊` and their paths in `O(2)`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(p. 264): the self-equivalences of `S^{n-1} × Dⁿ` over its orbit space `D²₊` correspond, up to
homotopy, to `[D²₊, S¹₊; N, S] = π₀(S)`, `N = O(2)`, `S = O(1) × O(1)`. Here `S¹₊` is the part of
the boundary of `D²₊` over which the orbits are singular; in the coordinates used here it is the
diameter `[-1, 1]` of `D²₊`, while the semicircle is the torus `S^{n-1} × S^{n-1}`.

* `TopComb.halfTurnCount_restrict`: the restriction to the torus of a self-equivalence over `D²₊`
  makes no half turns. Its path on the cross section of the semicircle extends over `D²₊` and is
  in `O(1) × O(1)` on the diameter, so it is homotopic, with fixed ends, to a constant path.
* Conversely, for `Θ : D²₊ → ℝ` with `Θ ∈ πℤ` on the diameter, the rotation by `Θ` in the frame of
  each point is a self-equivalence over `D²₊` (`TopComb.rotPiece`), and so is
  `(x, y) ↦ (x, θ_x y)`, `θ_x` the reflection in `ℝx` (`TopComb.flipPiece`; Bredon, p. 265). Their
  paths are `R(Θ)` (on the semicircle) and `diag(1, -1)`.
* `TopComb.arcExtend`: a path `ζ` with `ζ(0) = ζ(1)` extends from the semicircle over `D²₊`,
  constant on the diameter.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix unitInterval Filter Topology

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-! ### Equivariant maps are determined on the cross section -/

/-- **An equivariant map of `S^{n-1} × Dⁿ` is determined on the cross section `{e₀} × D²₊`.** -/
theorem sigmaPiece_ext_crossSection {F F' : SigmaPiece n → SigmaPiece n}
    (hF : ∀ (A : orthogonalGroup (Fin n) ℝ) p, F (A • p) = A • F p)
    (hF' : ∀ (A : orthogonalGroup (Fin n) ℝ) p, F' (A • p) = A • F' p)
    (h : ∀ z (hz : z ∈ halfDisk),
      F (sigmaCrossSection hn z hz.1) = F' (sigmaCrossSection hn z hz.1))
    (p : SigmaPiece n) : F p = F' p := by
  obtain ⟨A, hA⟩ := exists_smul_eq_sigmaCrossSection hn p
  have hp : p = A⁻¹ • sigmaCrossSection hn p.halfDiskCoord p.halfDiskCoord_mem.1 := by
    rw [← hA, inv_smul_smul]
  rw [hp, hF, hF', h _ p.halfDiskCoord_mem]

theorem continuous_sigmaCrossSection :
    Continuous fun z : halfDisk => sigmaCrossSection hn z.1 z.2.1 :=
  SigmaPiece.continuous_mk continuous_const
    (((Complex.continuous_re.comp continuous_subtype_val).smul continuous_const).add
      ((Complex.continuous_im.comp continuous_subtype_val).smul continuous_const)) _ _

/-- The cross section of the torus at the angle `α` is the cross section of `S^{n-1} × Dⁿ` at
`e^{iα}`. -/
theorem torusSection_val (α : ℝ) :
    (torusSection hn α).val =
      sigmaCrossSection hn ⟨Real.cos α, Real.sin α⟩ (by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]) :=
  SigmaPiece.ext rfl rfl

theorem arc_mem_halfDisk {t : ℝ} (ht : t ∈ I) :
    (⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ : ℂ) ∈ halfDisk :=
  ⟨by rw [Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one],
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [Real.pi_pos, ht.2])⟩

theorem sigmaCrossSection_congr {z w : ℂ} (h : z = w) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    sigmaCrossSection hn z hz = sigmaCrossSection hn w hw := by
  subst h
  rfl

/-- `O(n - 2)` fixes the cross section. -/
theorem smul_sigmaCrossSection_of_mem_two {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ orthogonalStabilizer n 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    A • sigmaCrossSection hn z hz = sigmaCrossSection hn z hz := by
  have := stabilizer_sigmaCrossSection hn hz
  have hA' : A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaCrossSection hn z hz) := by
    rw [this]
    split_ifs
    · exact orthogonalStabilizer_two_le_one hn hA
    · exact hA
  exact hA'

/-- `O(n - 1)` fixes the cross section over the diameter. -/
theorem smul_sigmaCrossSection_of_mem_one {A : orthogonalGroup (Fin n) ℝ}
    (hA : A ∈ orthogonalStabilizer n 1) {z : ℂ} (hz : ‖z‖ ≤ 1) (him : z.im = 0) :
    A • sigmaCrossSection hn z hz = sigmaCrossSection hn z hz := by
  have := stabilizer_sigmaCrossSection hn hz
  have hA' : A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaCrossSection hn z hz) := by
    rw [this]
    simp only [him, ↓reduceIte]
    exact hA
  exact hA'

/-! ### Self-equivalences over `D²₊` make no half turns -/

/-- **The restriction of a self-equivalence over `D²₊` makes no half turns** (Bredon, p. 264:
the self-equivalences of `S^{n-1} × Dⁿ` over `D²₊` correspond to `[D²₊, S¹₊; N, S] = π₀(S)`). -/
theorem halfTurnCount_restrict (β : pieceGroup n) :
    halfTurnCount hn (pieceGroup.restrict β) = 0 := by
  obtain ⟨θ, d, hθ⟩ := exists_isHalfTurnFrame hn (pieceGroup.restrict β)
  set B : SigmaPiece n ≃ₜ SigmaPiece n := (β : SigmaPiece n ≃ₜ SigmaPiece n) with hB
  -- The first coordinate of `β` on the cross section, a vector of the plane of `e₀, e₁`.
  let v : halfDisk → EuclideanSpace ℝ (Fin n) := fun z => (B (sigmaCrossSection hn z.1 z.2.1)).fst
  have cv : Continuous v :=
    SigmaPiece.continuous_fst.comp (B.continuous.comp (continuous_sigmaCrossSection hn))
  set a₀ : halfDisk → ℝ := fun z => ⟪sigmaE0 hn, v z⟫ with ha₀
  set a₁ : halfDisk → ℝ := fun z => ⟪sigmaE1 hn, v z⟫ with ha₁
  have hplane : ∀ z, v z = ⟪sigmaE0 hn, v z⟫ • sigmaE0 hn + ⟪sigmaE1 hn, v z⟫ • sigmaE1 hn :=
    fun z => eq_of_forall_orthogonalStabilizer_two hn fun A hA => by
      change A • (B _).fst = (B _).fst
      rw [← SigmaPiece.smul_fst, ← pieceGroup.map_smul, smul_sigmaCrossSection_of_mem_two hn hA]
  have hnorm : ∀ z, a₀ z ^ 2 + a₁ z ^ 2 = 1 := fun z => by
    simp only [ha₀, ha₁]
    rw [← norm_sq_sigmaE hn, ← hplane z, SigmaPiece.norm_fst, one_pow]
  have hdiam : ∀ z : halfDisk, z.1.im = 0 → a₁ z = 0 := fun z hz => by
    simp only [ha₁]
    have h := eq_of_forall_orthogonalStabilizer_one hn (v := v z) fun A hA => by
      change A • (B _).fst = (B _).fst
      rw [← SigmaPiece.smul_fst, ← pieceGroup.map_smul,
        smul_sigmaCrossSection_of_mem_one hn hA _ hz]
    have := congrArg (fun w => ⟪sigmaE1 hn, w⟫) h
    simpa only [real_inner_smul_right, inner_sigmaE1_sigmaE0, mul_zero] using this
  -- The circle map on `D²₊`.
  have hmem : ∀ z, (a₀ z : ℂ) + (a₁ z : ℂ) * Complex.I ∈ Submonoid.unitSphere ℂ := fun z => by
    simp [Submonoid.unitSphere, Complex.norm_add_mul_I, hnorm z]
  have hcc : Continuous fun z => (a₀ z : ℂ) + (a₁ z : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_const.inner cv)).add
      ((Complex.continuous_ofReal.comp (continuous_const.inner cv)).mul continuous_const)
  let C : C(halfDisk, Circle) := ⟨fun z => ⟨_, hmem z⟩, hcc.subtype_mk hmem⟩
  -- The straight-line homotopy from the semicircle to the diameter.
  let h : I × I → halfDisk := fun q =>
    ⟨(1 - (q.1 : ℝ)) • (⟨Real.cos (Real.pi * q.2), Real.sin (Real.pi * q.2)⟩ : ℂ) +
      (q.1 : ℝ) • ((1 - 2 * (q.2 : ℝ) : ℝ) : ℂ), by
      have ha := arc_mem_halfDisk q.2.2
      have hu := q.1.2
      have ht := q.2.2
      refine ⟨?_, ?_⟩
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2),
          Real.norm_of_nonneg hu.1, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |1 - 2 * (q.2 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
        nlinarith [ha.1, hu.1, hu.2]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, add_zero]
        exact mul_nonneg (sub_nonneg.2 hu.2) ha.2⟩
  have ch : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ?_).add
      ((continuous_subtype_val.comp continuous_fst).smul (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd)))))
    exact (Complex.equivRealProdCLM.symm.continuous).comp
      ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).prodMk
        (Real.continuous_sin.comp (continuous_const.mul
          (continuous_subtype_val.comp continuous_snd))))
  have h0 : ∀ u, h (u, 0) = ⟨1, ⟨by simp, by simp⟩⟩ := fun u => by
    refine Subtype.ext ?_
    simp only [h, Icc.coe_zero, mul_zero, Real.cos_zero, Real.sin_zero]
    apply Complex.ext <;> simp
  have h1 : ∀ u, h (u, 1) = ⟨-1, ⟨by simp, by simp⟩⟩ := fun u => by
    refine Subtype.ext ?_
    simp only [h, Icc.coe_one, mul_one, Real.cos_pi, Real.sin_pi]
    apply Complex.ext <;> simp; ring
  -- The path along the semicircle is `exp ∘ θ`.
  have harc : ∀ t : I, C (h (0, t)) = Circle.exp (θ t) := fun t => by
    have hz : (h (0, t) : ℂ) = ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ := by
      simp only [h, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    have hfst := hθ.fst_eq hn t
    change (((pieceGroup.restrict β : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n)
      _).val.fst = _ at hfst
    rw [pieceGroup.restrict_apply_val, torusSection_val] at hfst
    have hv : v (h (0, t)) = frameElt hn (θ t) d • sigmaE0 hn := by
      change (B (sigmaCrossSection hn (h (0, t)).1 _)).fst = _
      rw [← hfst, sigmaCrossSection_congr hn hz _ (arc_mem_halfDisk t.2).1]
    rw [Circle.ext_iff, Complex.ext_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    change (((a₀ (h (0, t)) : ℝ) : ℂ) + ((a₁ (h (0, t)) : ℝ) : ℂ) * Complex.I).re = _ ∧
      (((a₀ (h (0, t)) : ℝ) : ℂ) + ((a₁ (h (0, t)) : ℝ) : ℂ) * Complex.I).im = _
    have e0 : a₀ (h (0, t)) = Real.cos (θ t) := by
      simp only [ha₀]
      rw [hv, inner_sigmaE0_frameElt_smul_sigmaE0]
    have e1 : a₁ (h (0, t)) = Real.sin (θ t) := by
      simp only [ha₁]
      rw [hv, inner_sigmaE1_frameElt_smul_sigmaE0]
    rw [e0, e1]
    refine ⟨?_, ?_⟩ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        zero_add, add_zero]
  -- The path along the diameter is constant.
  have hconst : ∀ t : I, C (h (1, t)) = C (h (1, 0)) := fun t => by
    have hre : ∀ s : I, (C (h (1, s)) : ℂ).re ^ 2 = 1 := fun s => by
      have him : (h (1, s) : ℂ).im = 0 := by simp [h]
      have := hnorm (h (1, s))
      rw [hdiam _ him] at this
      change (((a₀ (h (1, s)) : ℝ) : ℂ) + ((a₁ (h (1, s)) : ℝ) : ℂ) * Complex.I).re ^ 2 = 1
      have h' : a₀ (h (1, s)) ^ 2 = 1 := by simpa using this
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact h'
    have hc : Continuous fun s : I => (C (h (1, s)) : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp
        (C.continuous.comp (ch.comp (continuous_const.prodMk continuous_id))))
    have heq := eq_of_continuous_sq_eq_one hc hre t 0
    have hi : ∀ s : I, (C (h (1, s)) : ℂ).im = 0 := fun s => by
      change (((a₀ (h (1, s)) : ℝ) : ℂ) + ((a₁ (h (1, s)) : ℝ) : ℂ) * Complex.I).im = 0
      have h' : a₁ (h (1, s)) = 0 := hdiam _ (by simp [h])
      simp [h']
    exact Circle.ext (Complex.ext heq (by rw [hi, hi]))
  -- The homotopy with fixed ends, and the lifts.
  let γ₀ : C(I, Circle) := ⟨fun t => C (h (0, t)),
    C.continuous.comp (ch.comp (continuous_const.prodMk continuous_id))⟩
  let γ₁ : C(I, Circle) := ⟨fun t => C (h (1, t)),
    C.continuous.comp (ch.comp (continuous_const.prodMk continuous_id))⟩
  let F : ContinuousMap.HomotopyRel γ₀ γ₁ {0, 1} :=
    { toFun := fun q => C (h q)
      continuous_toFun := C.continuous.comp ch
      map_zero_left := fun t => rfl
      map_one_left := fun t => rfl
      prop' := fun u t ht => by
        rcases ht with rfl | rfl
        · change C (h (u, 0)) = C (h (0, 0))
          rw [h0, h0]
        · change C (h (u, 1)) = C (h (0, 1))
          rw [h1, h1] }
  have hs₀ : γ₀ 0 = Circle.exp (θ 0) := harc 0
  have hs₁ : γ₁ 0 = Circle.exp (θ 0) := by
    change C (h (1, 0)) = _
    rw [h0, ← h0 0]
    exact harc 0
  have hl₀ : Circle.isCoveringMap_exp.liftPath γ₀ (θ 0) hs₀ = θ :=
    ((Circle.isCoveringMap_exp.eq_liftPath_iff' hs₀).2 ⟨funext fun t => (harc t).symm, rfl⟩).symm
  have hl₁ : Circle.isCoveringMap_exp.liftPath γ₁ (θ 0) hs₁ = ContinuousMap.const I (θ 0) :=
    ((Circle.isCoveringMap_exp.eq_liftPath_iff' (Γ := ContinuousMap.const I (θ 0)) hs₁).2
      ⟨funext fun t => by
        change Circle.exp (θ 0) = C (h (1, t))
        rw [hconst t]
        exact hs₁.symm, rfl⟩).symm
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨F⟩ (θ 0) hs₀ hs₁
  rw [hl₀, hl₁] at key
  refine halfTurnCount_eq_of_frame hn hθ ?_
  rw [key]
  simp

/-! ### The frame of a point of `S^{n-1} × Dⁿ` -/

namespace SigmaPiece

/-- The component `y - (x · y) x` of `y` orthogonal to `x`. -/
def perp (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) := p.snd - ⟪p.fst, p.snd⟫ • p.fst

/-- The unit vector `w/|w|` along `w = y - (x · y) x` (zero if `w = 0`). -/
def unitPerp (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) := ‖p.perp‖⁻¹ • p.perp

theorem inner_fst_fst (p : SigmaPiece n) : ⟪p.fst, p.fst⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, p.norm_fst, one_pow]

theorem inner_fst_perp (p : SigmaPiece n) : ⟪p.fst, p.perp⟫ = 0 := by
  rw [perp, inner_sub_right, real_inner_smul_right, inner_fst_fst, mul_one, sub_self]

theorem inner_fst_unitPerp (p : SigmaPiece n) : ⟪p.fst, p.unitPerp⟫ = 0 := by
  rw [unitPerp, real_inner_smul_right, inner_fst_perp, mul_zero]

theorem inner_unitPerp_fst (p : SigmaPiece n) : ⟪p.unitPerp, p.fst⟫ = 0 := by
  rw [real_inner_comm, inner_fst_unitPerp]

theorem norm_perp_sq (p : SigmaPiece n) : ‖p.perp‖ ^ 2 = ‖p.snd‖ ^ 2 - ⟪p.fst, p.snd⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, perp]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_fst_fst, real_inner_comm p.fst p.snd]
  ring

theorem norm_perp (p : SigmaPiece n) : ‖p.perp‖ = p.halfDiskCoord.im := by
  rw [halfDiskCoord_im, ← norm_perp_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_unitPerp {p : SigmaPiece n} (h : p.perp ≠ 0) : ‖p.unitPerp‖ = 1 := by
  rw [unitPerp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem inner_unitPerp_self {p : SigmaPiece n} (h : p.perp ≠ 0) :
    ⟪p.unitPerp, p.unitPerp⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitPerp h, one_pow]

theorem norm_unitPerp_le (p : SigmaPiece n) : ‖p.unitPerp‖ ≤ 1 := by
  by_cases h : p.perp = 0
  · rw [unitPerp, h, smul_zero, norm_zero]
    exact zero_le_one
  · rw [norm_unitPerp h]

theorem norm_perp_smul_unitPerp (p : SigmaPiece n) : ‖p.perp‖ • p.unitPerp = p.perp := by
  by_cases h : p.perp = 0
  · rw [unitPerp, h, smul_zero, smul_zero]
  · rw [unitPerp, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem perp_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).perp = A • p.perp := by
  rw [perp, perp, smul_fst, smul_snd, inner_orthogonalGroup_smul, smul_sub, smul_comm]

theorem unitPerp_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    (A • p).unitPerp = A • p.unitPerp := by
  rw [unitPerp, unitPerp, perp_smul, norm_orthogonalGroup_smul, smul_comm]

theorem continuous_inner_fst_snd : Continuous fun p : SigmaPiece n => ⟪p.fst, p.snd⟫ :=
  continuous_fst.inner (𝕜 := ℝ) continuous_snd

theorem continuous_perp : Continuous (perp : SigmaPiece n → _) :=
  continuous_snd.sub (continuous_inner_fst_snd.smul continuous_fst)

end SigmaPiece

/-! ### Rotating each point in its own frame -/

section RotPiece

variable {Θ : ℂ → ℝ}

/-- The first coordinate `cos α x + sin α u` of the rotation by `α = Θ(z)` in the frame
`(x, u)` of `(x, y)`, `z` its cross-section coordinate. -/
def rotPieceFst (Θ : ℂ → ℝ) (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) :=
  Real.cos (Θ p.halfDiskCoord) • p.fst + Real.sin (Θ p.halfDiskCoord) • p.unitPerp

/-- The second coordinate `(x · y) x' + |w| (cos α u - sin α x)` of the rotation by `α = Θ(z)`
in the frame `(x, u)` of `(x, y)`. -/
def rotPieceSnd (Θ : ℂ → ℝ) (p : SigmaPiece n) : EuclideanSpace ℝ (Fin n) :=
  ⟪p.fst, p.snd⟫ • rotPieceFst Θ p + Real.cos (Θ p.halfDiskCoord) • p.perp -
    (‖p.perp‖ * Real.sin (Θ p.halfDiskCoord)) • p.fst

theorem rotPieceSnd_eq (p : SigmaPiece n) :
    rotPieceSnd Θ p = ⟪p.fst, p.snd⟫ • rotPieceFst Θ p + ‖p.perp‖ •
      (Real.cos (Θ p.halfDiskCoord) • p.unitPerp - Real.sin (Θ p.halfDiskCoord) • p.fst) := by
  rw [rotPieceSnd, smul_sub, smul_comm ‖p.perp‖ (Real.cos _), p.norm_perp_smul_unitPerp,
    smul_smul, add_sub_assoc]

variable (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0)
include hΘ

theorem sin_rotPiece_of_perp_eq_zero {p : SigmaPiece n} (h : p.perp = 0) :
    Real.sin (Θ p.halfDiskCoord) = 0 :=
  hΘ _ p.halfDiskCoord_mem (by rw [← p.norm_perp, h, norm_zero])

theorem inner_rotPieceFst_self (p : SigmaPiece n) : ⟪rotPieceFst Θ p, rotPieceFst Θ p⟫ = 1 := by
  have hc := Real.sin_sq_add_cos_sq (Θ p.halfDiskCoord)
  by_cases h : p.perp = 0
  · rw [rotPieceFst, sin_rotPiece_of_perp_eq_zero hΘ h, zero_smul, add_zero,
      real_inner_smul_left, real_inner_smul_right, p.inner_fst_fst]
    rw [sin_rotPiece_of_perp_eq_zero hΘ h] at hc
    linear_combination hc
  · simp only [rotPieceFst, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, p.inner_fst_fst, p.inner_fst_unitPerp,
      SigmaPiece.inner_unitPerp_fst, SigmaPiece.inner_unitPerp_self h]
    linear_combination hc

theorem norm_rotPieceFst (p : SigmaPiece n) : ‖rotPieceFst Θ p‖ = 1 := by
  have := inner_rotPieceFst_self hΘ p
  rw [real_inner_self_eq_norm_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

omit hΘ in
theorem inner_rotPieceFst_rot2 (p : SigmaPiece n) :
    ‖p.perp‖ * ⟪rotPieceFst Θ p,
      Real.cos (Θ p.halfDiskCoord) • p.unitPerp - Real.sin (Θ p.halfDiskCoord) • p.fst⟫ = 0 := by
  by_cases h : p.perp = 0
  · rw [h, norm_zero, zero_mul]
  · simp only [rotPieceFst, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, p.inner_fst_fst, p.inner_fst_unitPerp,
      SigmaPiece.inner_unitPerp_fst, SigmaPiece.inner_unitPerp_self h]
    ring

omit hΘ in
theorem norm_sq_rot2 (p : SigmaPiece n) :
    ‖p.perp‖ ^ 2 * ⟪Real.cos (Θ p.halfDiskCoord) • p.unitPerp -
      Real.sin (Θ p.halfDiskCoord) • p.fst, Real.cos (Θ p.halfDiskCoord) • p.unitPerp -
      Real.sin (Θ p.halfDiskCoord) • p.fst⟫ = ‖p.perp‖ ^ 2 := by
  by_cases h : p.perp = 0
  · rw [h, norm_zero]
    ring
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, p.inner_fst_fst, p.inner_fst_unitPerp,
      SigmaPiece.inner_unitPerp_fst, SigmaPiece.inner_unitPerp_self h]
    linear_combination ‖p.perp‖ ^ 2 * Real.sin_sq_add_cos_sq (Θ p.halfDiskCoord)

theorem inner_rotPieceFst_rotPieceSnd (p : SigmaPiece n) :
    ⟪rotPieceFst Θ p, rotPieceSnd Θ p⟫ = ⟪p.fst, p.snd⟫ := by
  rw [rotPieceSnd_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_rotPieceFst_self hΘ, inner_rotPieceFst_rot2 (Θ := Θ), mul_one, add_zero]

theorem norm_rotPieceSnd (p : SigmaPiece n) : ‖rotPieceSnd Θ p‖ = ‖p.snd‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq (rotPieceSnd Θ p), rotPieceSnd_eq]
  have h1 := inner_rotPieceFst_rot2 (Θ := Θ) p
  have h1' := h1
  rw [real_inner_comm] at h1'
  have h2 := norm_sq_rot2 (Θ := Θ) p
  have h3 := p.norm_perp_sq
  have h4 := inner_rotPieceFst_self hΘ p
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination ⟪p.fst, p.snd⟫ * h1 + ⟪p.fst, p.snd⟫ * h1' + h2 + h3 +
    ⟪p.fst, p.snd⟫ ^ 2 * h4

/-- **The rotation by `Θ(z)` in the frame of each point** `(x, y)` with cross-section coordinate
`z`, a self-map of `S^{n-1} × Dⁿ`. -/
def rotPieceFun (p : SigmaPiece n) : SigmaPiece n :=
  SigmaPiece.mk (rotPieceFst Θ p) (rotPieceSnd Θ p) (norm_rotPieceFst hΘ p)
    ((norm_rotPieceSnd hΘ p).trans_le p.norm_snd_le)

theorem halfDiskCoord_rotPieceFun (p : SigmaPiece n) :
    (rotPieceFun hΘ p).halfDiskCoord = p.halfDiskCoord :=
  SigmaPiece.halfDiskCoord_eq_of (inner_rotPieceFst_rotPieceSnd hΘ p) (norm_rotPieceSnd hΘ p)

omit hΘ in
theorem rotPieceFst_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    rotPieceFst Θ (A • p) = A • rotPieceFst Θ p := by
  rw [rotPieceFst, rotPieceFst, SigmaPiece.halfDiskCoord_smul, SigmaPiece.smul_fst,
    SigmaPiece.unitPerp_smul, smul_add, smul_comm A (Real.cos _), smul_comm A (Real.sin _)]

theorem rotPieceFun_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    rotPieceFun hΘ (A • p) = A • rotPieceFun hΘ p := by
  refine SigmaPiece.ext (rotPieceFst_smul A p) ?_
  change rotPieceSnd Θ (A • p) = A • rotPieceSnd Θ p
  rw [rotPieceSnd, rotPieceSnd, rotPieceFst_smul, SigmaPiece.halfDiskCoord_smul,
    SigmaPiece.smul_fst, SigmaPiece.smul_snd, inner_orthogonalGroup_smul, SigmaPiece.perp_smul,
    norm_orthogonalGroup_smul, smul_sub, smul_add, smul_comm A ⟪_, _⟫, smul_comm A (Real.cos _),
    smul_comm A (_ * _)]

theorem continuous_rotPieceFun (hΘc : ContinuousOn Θ halfDisk) :
    Continuous (rotPieceFun (n := n) hΘ) := by
  have cα : Continuous fun p : SigmaPiece n => Θ p.halfDiskCoord :=
    hΘc.comp_continuous SigmaPiece.continuous_halfDiskCoord fun p => p.halfDiskCoord_mem
  have cu : Continuous fun p : SigmaPiece n => Real.sin (Θ p.halfDiskCoord) • p.unitPerp := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    by_cases h0 : p₀.perp = 0
    · have hs0 := sin_rotPiece_of_perp_eq_zero hΘ h0
      change Tendsto (fun p : SigmaPiece n => Real.sin (Θ p.halfDiskCoord) • p.unitPerp) (𝓝 p₀)
        (𝓝 (Real.sin (Θ p₀.halfDiskCoord) • p₀.unitPerp))
      rw [hs0, zero_smul]
      refine squeeze_zero_norm (a := fun p : SigmaPiece n => |Real.sin (Θ p.halfDiskCoord)|)
        (fun p => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) p.norm_unitPerp_le
      · have := ((Real.continuous_sin.comp cα).abs).tendsto p₀
        simpa [hs0] using this
    · refine ((Real.continuous_sin.comp cα).continuousAt).smul ?_
      exact ((continuous_norm.comp SigmaPiece.continuous_perp).continuousAt.inv₀
        (norm_ne_zero_iff.2 h0)).smul SigmaPiece.continuous_perp.continuousAt
  have cfst : Continuous (rotPieceFst Θ : SigmaPiece n → _) :=
    ((Real.continuous_cos.comp cα).smul SigmaPiece.continuous_fst).add cu
  refine SigmaPiece.continuous_mk cfst ?_ _ _
  exact ((SigmaPiece.continuous_inner_fst_snd.smul cfst).add
    ((Real.continuous_cos.comp cα).smul SigmaPiece.continuous_perp)).sub
    (((continuous_norm.comp SigmaPiece.continuous_perp).mul
      (Real.continuous_sin.comp cα)).smul SigmaPiece.continuous_fst)

/-- **The rotation on the cross section**: `(e₀, z) ↦ R(Θ(z)) (e₀, z)`. -/
theorem rotPieceFun_sigmaCrossSection {z : ℂ} (hz : z ∈ halfDisk) :
    rotPieceFun hΘ (sigmaCrossSection hn z hz.1) =
      planeRotation hn (Θ z) • sigmaCrossSection hn z hz.1 := by
  have hc := halfDiskCoord_sigmaCrossSection hn hz
  have hperp : (sigmaCrossSection hn z hz.1).perp = z.im • sigmaE1 hn := by
    change (z.re • sigmaE0 hn + z.im • sigmaE1 hn) -
      ⟪sigmaE0 hn, z.re • sigmaE0 hn + z.im • sigmaE1 hn⟫ • sigmaE0 hn = _
    rw [inner_sigmaE]
    module
  have hnp : ‖(sigmaCrossSection hn z hz.1).perp‖ = z.im := by
    rw [hperp, norm_smul, norm_sigmaE1, mul_one, Real.norm_of_nonneg hz.2]
  have hsu : Real.sin (Θ z) • (sigmaCrossSection hn z hz.1).unitPerp =
      Real.sin (Θ z) • sigmaE1 hn := by
    by_cases him : z.im = 0
    · rw [hΘ z hz him, zero_smul, zero_smul]
    · rw [SigmaPiece.unitPerp, hnp, hperp, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ him,
        mul_one]
  refine SigmaPiece.ext ?_ ?_
  · change rotPieceFst Θ _ = planeRotation hn (Θ z) • sigmaE0 hn
    rw [rotPieceFst, hc, hsu, planeRotation_smul_sigmaE0]
    rfl
  · change rotPieceSnd Θ _ = planeRotation hn (Θ z) • (z.re • sigmaE0 hn + z.im • sigmaE1 hn)
    rw [rotPieceSnd, rotPieceFst, hc, hsu, hnp, hperp]
    change ⟪sigmaE0 hn, z.re • sigmaE0 hn + z.im • sigmaE1 hn⟫ •
        (Real.cos (Θ z) • sigmaE0 hn + Real.sin (Θ z) • sigmaE1 hn) +
        Real.cos (Θ z) • z.im • sigmaE1 hn - (z.im * Real.sin (Θ z)) • sigmaE0 hn = _
    have hR : planeRotation hn (Θ z) • (z.re • sigmaE0 hn + z.im • sigmaE1 hn) =
        z.re • (planeRotation hn (Θ z) • sigmaE0 hn) +
          z.im • (planeRotation hn (Θ z) • sigmaE1 hn) := by
      rw [smul_add, smul_comm _ z.re, smul_comm _ z.im]
    rw [inner_sigmaE, hR, planeRotation_smul_sigmaE0, planeRotation_smul_sigmaE1]
    module

include hn in
theorem rotPieceFun_neg_rotPieceFun (hneg : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (-Θ z) = 0)
    (p : SigmaPiece n) :
    rotPieceFun (Θ := fun z => -Θ z) hneg (rotPieceFun hΘ p) = p := by
  refine sigmaPiece_ext_crossSection hn
    (F := fun p => rotPieceFun (Θ := fun z => -Θ z) hneg (rotPieceFun hΘ p)) (F' := id)
    (fun A q => ?_) (fun _ _ => rfl)
    (fun z hz => ?_) p
  · rw [rotPieceFun_smul, rotPieceFun_smul]
  · rw [rotPieceFun_sigmaCrossSection hn hΘ hz, rotPieceFun_smul,
      rotPieceFun_sigmaCrossSection hn hneg hz, smul_smul, ← planeRotation_add, add_neg_cancel,
      planeRotation_zero, one_smul]
    rfl

end RotPiece

/-- **The rotation by `Θ` in the frame of each point, a self-equivalence over `D²₊`**, for a map
`Θ : D²₊ → ℝ` with `sin Θ = 0` on the diameter. -/
def rotPiece {Θ : ℂ → ℝ} (hΘc : ContinuousOn Θ halfDisk)
    (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0) : pieceGroup n :=
  have hneg : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (-Θ z) = 0 := fun z hz him => by
    rw [Real.sin_neg, hΘ z hz him, neg_zero]
  have hneg' : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (-(fun z => -Θ z) z) = 0 := fun z hz him => by
    simp only [neg_neg]
    exact hΘ z hz him
  ⟨{ toFun := rotPieceFun hΘ
     invFun := rotPieceFun (Θ := fun z => -Θ z) hneg
     left_inv := rotPieceFun_neg_rotPieceFun hn hΘ hneg
     right_inv := fun p => by
       have := rotPieceFun_neg_rotPieceFun hn (Θ := fun z => -Θ z) hneg hneg' p
       simpa only [neg_neg] using this
     continuous_toFun := continuous_rotPieceFun hΘ hΘc
     continuous_invFun := continuous_rotPieceFun hneg hΘc.neg },
    mem_pieceGroup.2 ⟨rotPieceFun_smul hΘ, halfDiskCoord_rotPieceFun hΘ⟩⟩

theorem rotPiece_apply {Θ : ℂ → ℝ} (hΘc : ContinuousOn Θ halfDisk)
    (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0) (p : SigmaPiece n) :
    (rotPiece hn hΘc hΘ : SigmaPiece n ≃ₜ SigmaPiece n) p = rotPieceFun hΘ p :=
  rfl

/-- **The path of `rotPiece` on the semicircle is `t ↦ R(Θ(e^{iπt}))`.** -/
theorem isHalfTurnFrame_restrict_rotPiece {Θ : ℂ → ℝ} (hΘc : ContinuousOn Θ halfDisk)
    (hΘ : ∀ z ∈ halfDisk, z.im = 0 → Real.sin (Θ z) = 0) :
    IsHalfTurnFrame hn (pieceGroup.restrict (rotPiece hn hΘc hΘ))
      ⟨fun t => Θ ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩,
        hΘc.comp_continuous ((Complex.equivRealProdCLM.symm.continuous).comp
          ((Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).prodMk
            (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))))
          fun t => arc_mem_halfDisk t.2⟩ false := fun t => by
  refine SigmaTorus.val_injective ?_
  rw [pieceGroup.restrict_apply_val, rotPiece_apply, torusSection_val,
    rotPieceFun_sigmaCrossSection hn hΘ (arc_mem_halfDisk t.2), SigmaTorus.val_smul,
    torusSection_val]
  simp only [frameElt, flipPow, Bool.false_eq_true, ↓reduceIte, mul_one, ContinuousMap.coe_mk]

/-! ### The reflection `(x, y) ↦ (x, θ_x y)` -/

theorem norm_flipSnd (p : SigmaPiece n) : ‖(2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd‖ = ‖p.snd‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    p.inner_fst_fst, real_inner_comm p.snd p.fst]
  ring

/-- The map `(x, y) ↦ (x, θ_x y)`, `θ_x y = 2 (x · y) x - y` the reflection in the line `ℝx`. -/
def flipPieceFun (p : SigmaPiece n) : SigmaPiece n :=
  SigmaPiece.mk p.fst ((2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd) p.norm_fst
    ((norm_flipSnd p).trans_le p.norm_snd_le)

theorem flipPieceFun_fst (p : SigmaPiece n) : (flipPieceFun p).fst = p.fst := rfl

theorem flipPieceFun_snd (p : SigmaPiece n) :
    (flipPieceFun p).snd = (2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd := rfl

theorem flipPieceFun_flipPieceFun (p : SigmaPiece n) : flipPieceFun (flipPieceFun p) = p := by
  refine SigmaPiece.ext rfl ?_
  change (2 * ⟪p.fst, (2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd⟫) • p.fst -
    ((2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd) = p.snd
  rw [inner_sub_right, real_inner_smul_right, p.inner_fst_fst]
  module

theorem continuous_flipPieceFun : Continuous (flipPieceFun : SigmaPiece n → _) :=
  SigmaPiece.continuous_mk SigmaPiece.continuous_fst
    (((continuous_const.mul SigmaPiece.continuous_inner_fst_snd).smul
      SigmaPiece.continuous_fst).sub SigmaPiece.continuous_snd) _ _

theorem flipPieceFun_smul (A : orthogonalGroup (Fin n) ℝ) (p : SigmaPiece n) :
    flipPieceFun (A • p) = A • flipPieceFun p := by
  refine SigmaPiece.ext ?_ ?_
  · rw [flipPieceFun_fst, SigmaPiece.smul_fst, SigmaPiece.smul_fst, flipPieceFun_fst]
  · rw [flipPieceFun_snd, SigmaPiece.smul_fst, SigmaPiece.smul_snd, SigmaPiece.smul_snd,
      flipPieceFun_snd, inner_orthogonalGroup_smul, smul_sub, smul_comm]

theorem halfDiskCoord_flipPieceFun (p : SigmaPiece n) :
    (flipPieceFun p).halfDiskCoord = p.halfDiskCoord := by
  refine SigmaPiece.halfDiskCoord_eq_of ?_ (norm_flipSnd p)
  change ⟪p.fst, (2 * ⟪p.fst, p.snd⟫) • p.fst - p.snd⟫ = _
  rw [inner_sub_right, real_inner_smul_right, p.inner_fst_fst]
  ring

/-- **The self-equivalence `(x, y) ↦ (x, θ_x y)` over `D²₊`** (Bredon, p. 265). -/
def flipPiece : pieceGroup n :=
  ⟨{ toFun := flipPieceFun
     invFun := flipPieceFun
     left_inv := flipPieceFun_flipPieceFun
     right_inv := flipPieceFun_flipPieceFun
     continuous_toFun := continuous_flipPieceFun
     continuous_invFun := continuous_flipPieceFun },
    mem_pieceGroup.2 ⟨flipPieceFun_smul, halfDiskCoord_flipPieceFun⟩⟩

theorem flipPiece_apply (p : SigmaPiece n) :
    (flipPiece (n := n) : SigmaPiece n ≃ₜ SigmaPiece n) p = flipPieceFun p := rfl

/-- **The path of `flipPiece` on the semicircle is the constant `diag(1, -1)`.** -/
theorem isHalfTurnFrame_restrict_flipPiece :
    IsHalfTurnFrame hn (pieceGroup.restrict (flipPiece (n := n))) (ContinuousMap.const I 0)
      true := fun t => by
  refine SigmaTorus.val_injective ?_
  rw [pieceGroup.restrict_apply_val, SigmaTorus.val_smul]
  have h₁ : (torusSection hn (Real.pi * t)).val.fst = sigmaE0 hn := torusSection_fst hn _
  have h₂ : (torusSection hn (Real.pi * t)).val.snd =
      Real.cos (Real.pi * t) • sigmaE0 hn + Real.sin (Real.pi * t) • sigmaE1 hn :=
    torusSection_snd hn _
  refine SigmaPiece.ext ?_ ?_
  · rw [SigmaPiece.smul_fst, flipPiece_apply, flipPieceFun_fst, ContinuousMap.const_apply, h₁,
      frameElt_smul_sigmaE0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  · rw [SigmaPiece.smul_snd, flipPiece_apply, flipPieceFun_snd, ContinuousMap.const_apply, h₁,
      h₂, smul_add, smul_comm _ (Real.cos _), smul_comm _ (Real.sin _),
      frameElt_smul_sigmaE0, frameElt_smul_sigmaE1, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_sigmaE0_self, inner_sigmaE0_sigmaE1]
    simp only [Real.cos_zero, Real.sin_zero, boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one]
    module

/-! ### Extending a loop from the semicircle over `D²₊` -/

/-- The angle parameter `arccos(Re z / |z|)/π ∈ [0, 1]` of `z`. -/
def arcParam (z : ℂ) : I :=
  projIcc 0 1 zero_le_one (Real.arccos (z.re / ‖z‖) / Real.pi)

/-- **The cone extension** `z ↦ ζ(0) + |z| (ζ(arg z / π) - ζ(0))` of a path `ζ` on the
semicircle. -/
def arcExtend (ζ : C(I, ℝ)) (z : ℂ) : ℝ :=
  ζ 0 + ‖z‖ * (ζ (arcParam z) - ζ 0)

theorem continuous_arcExtend (ζ : C(I, ℝ)) : Continuous (arcExtend ζ) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  by_cases hz : z₀ = 0
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((ζ.continuous.sub continuous_const).continuousOn (s := (univ : Set I)))
    subst hz
    have h0 : arcExtend ζ 0 = ζ 0 := by simp [arcExtend]
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (a := fun z : ℂ => ‖z‖ * M) (fun z => ?_) ?_
    · simp only [arcExtend, add_sub_cancel_left, norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hM _ (mem_univ _)) (norm_nonneg _)
    · have hc : Continuous fun z : ℂ => ‖z‖ * M := continuous_norm.mul continuous_const
      have := hc.tendsto 0
      simpa only [norm_zero, zero_mul] using this
  · have hp : ContinuousAt arcParam z₀ := by
      refine continuous_projIcc.continuousAt.comp ?_
      refine ContinuousAt.div_const ?_ _
      refine Real.continuous_arccos.continuousAt.comp ?_
      exact Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hz)
    exact continuousAt_const.add (continuous_norm.continuousAt.mul
      ((ζ.continuous.continuousAt.comp hp).sub continuousAt_const))

theorem arcExtend_arc (ζ : C(I, ℝ)) (t : I) :
    arcExtend ζ ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ = ζ t := by
  have hn : ‖(⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ : ℂ)‖ = 1 :=
    (arc_mem_halfDisk t.2).1.antisymm (by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one])
  have hp : arcParam ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ = t := by
    rw [arcParam, hn, div_one]
    change projIcc 0 1 zero_le_one (Real.arccos (Real.cos (Real.pi * t)) / Real.pi) = t
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le t.2.1)
      (by nlinarith [Real.pi_pos, t.2.2]), mul_div_cancel_left₀ _ Real.pi_ne_zero,
      projIcc_val]
  rw [arcExtend, hn, hp, one_mul, add_sub_cancel]

theorem arcExtend_diameter {ζ : C(I, ℝ)} (h01 : ζ 1 = ζ 0) {z : ℂ} (him : z.im = 0) :
    arcExtend ζ z = ζ 0 := by
  by_cases hz : z = 0
  · simp [arcExtend, hz]
  have hnorm : ‖z‖ = |z.re| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have hre : z.re ≠ 0 := fun h => hz (Complex.ext h him)
  have hp : ζ (arcParam z) = ζ 0 := by
    rw [arcParam, hnorm]
    rcases lt_or_gt_of_ne hre with h | h
    · rw [abs_of_neg h, div_neg, div_self hre, Real.arccos_neg, Real.arccos_one, sub_zero,
        div_self Real.pi_ne_zero, projIcc_right]
      exact h01
    · rw [abs_of_pos h, div_self hre, Real.arccos_one, zero_div, projIcc_left]
      rfl
  rw [arcExtend, hp, sub_self, mul_zero, add_zero]

end TopComb
