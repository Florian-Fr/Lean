module

public import TopComb.KTheory.StructuredIndex.HopfIndex

/-!
# The quaternionic Hopf bundle

For a vector `(u, y)` of `ℝ × ℂ²` different from zero let `H(u, y)` be the projection of `W = ℂ⁴`
onto the eigenspace for the positive eigenvalue of the self-adjoint operator with the blocks `u`,
`Y*`, `Y`, `-u`, where `Y` is multiplication by a quaternion. At the point `p(s)` for the Hopf map
`p` this is the projection onto the span of `s` and `j(s)`.

* `TopComb.HopfSpace.quatProj`: the projections `H(u, y)`.
* `TopComb.HopfSpace.quatProj_hopfVec`: the value at `p(s)`.
* `TopComb.HopfSpace.hopfClass`: the class of the bundle in `K_G` of the sphere for `ℂ²`.
* `TopComb.HopfSpace.pull_hopfClass`: the pullback along `p` is the sum of the line bundles of the
  vectors `s` and `j(s)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical ComplexConjugate InnerProductSpace

namespace TopComb

namespace BurnsideRing

open ContinuousBundle

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)

/-- The pullback of the bundle of the images of idempotent operators. -/
theorem pull_opBundle {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (e : Y → V →L[ℂ] V)
    (hc : Continuous e) (hi : ∀ x v, e x (e x v) = e x v)
    (hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v)) (f : X →[G] Y) (hf : Continuous f) :
    pullContinuousK f hf (SplitK0.of (opBundle ρ e hc hi hg)) =
      SplitK0.of (opBundle ρ (fun x ↦ e (f x)) (hc.comp hf) (fun x ↦ hi (f x))
        fun g x v ↦ by rw [map_smul]; exact hg g (f x) v) := by
  rw [pullContinuousK_of]
  have hE (g : G) (x : X) : actionHom (FDRep.of ρ) g ≫ ofOp (e (f (g • x))) =
      ofOp (e (f x)) ≫ actionHom (FDRep.of ρ) g :=
    FGModuleCat.hom_ext (LinearMap.ext fun v ↦ by
      change e (f (g • x)) (ρ g v) = ρ g (e (f x) v)
      rw [map_smul]
      exact hg g (f x) v)
  have h1 (x : X) : ofOp (e (f x)) ≫ ofOp (e (f x)) = ofOp (e (f x)) :=
    FGModuleCat.hom_ext (LinearMap.ext fun v ↦ hi (f x) v)
  have h2 : MatrixContinuous fun x ↦ ofOp (e (f x)) := matrixContinuous_ofOp (hc.comp hf)
  obtain ⟨i⟩ := nonempty_iso_of_ambientFun
    (E := (pull f hf).obj (opBundle ρ e hc hi hg))
    (F := opBundle ρ (fun x ↦ e (f x)) (hc.comp hf) (fun x ↦ hi (f x))
      fun g x v ↦ by rw [map_smul]; exact hg g (f x) v)
    (fun x ↦ ofOp (e (f x))) (fun x ↦ ofOp (e (f x))) hE hE h2 h2
    (fun x ↦ (h1 x).trans (idemFun_opBundle ρ e hc hi hg (f x)).symm)
    fun x ↦ (h1 x).trans (idemFun_opBundle ρ (fun x ↦ e (f x)) _ _ _ x).symm
  exact SplitK0.of_congr i

/-- The class of the bundle given by the sums of orthogonal idempotent operators. -/
theorem of_opBundle_add (e e₁ e₂ : X → V →L[ℂ] V) (hc : Continuous e) (hc₁ : Continuous e₁)
    (hc₂ : Continuous e₂) (hi : ∀ x v, e x (e x v) = e x v) (hi₁ : ∀ x v, e₁ x (e₁ x v) = e₁ x v)
    (hi₂ : ∀ x v, e₂ x (e₂ x v) = e₂ x v) (hg : ∀ g x v, e (g • x) (ρ g v) = ρ g (e x v))
    (hg₁ : ∀ g x v, e₁ (g • x) (ρ g v) = ρ g (e₁ x v))
    (hg₂ : ∀ g x v, e₂ (g • x) (ρ g v) = ρ g (e₂ x v)) (h₁₂ : ∀ x v, e₂ x (e₁ x v) = 0)
    (h₂₁ : ∀ x v, e₁ x (e₂ x v) = 0) (h : ∀ x v, e x v = e₁ x v + e₂ x v) :
    (SplitK0.of (opBundle ρ e hc hi hg) : ContinuousK G X) =
      SplitK0.of (opBundle ρ e₁ hc₁ hi₁ hg₁) + SplitK0.of (opBundle ρ e₂ hc₂ hi₂ hg₂) :=
  of_idemBundle_add (V := FDRep.of ρ) (fun x ↦ ofOp (e x)) _ _ _ _ _ _ _ _ _
    (fun x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ h₁₂ x v))
    (fun x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ h₂₁ x v))
    fun x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ h x v)

end BurnsideRing

namespace HopfSpace

open EquivariantThom UnitSphere BurnsideRing ContinuousBundle PoleSphere

/-! ### The operators -/

/-- The coordinates of the operator with the blocks `u`, `Y*`, `Y`, `-u`. -/
def blockFun (v : ℝ × SignSpace) (w : HopfSpace) : Fin 4 → ℂ :=
  ![v.1 * w.coord 0 + v.2.fst * w.coord 2 - conj v.2.snd * w.coord 3,
    v.1 * w.coord 1 + v.2.snd * w.coord 2 + conj v.2.fst * w.coord 3,
    conj v.2.fst * w.coord 0 + conj v.2.snd * w.coord 1 - v.1 * w.coord 2,
    v.2.fst * w.coord 1 - v.2.snd * w.coord 0 - v.1 * w.coord 3]

/-- The operator with the blocks `u`, `Y*`, `Y`, `-u`. -/
def blockOp (v : ℝ × SignSpace) : HopfSpace →ₗ[ℂ] HopfSpace where
  toFun w := ofCoord (blockFun v w)
  map_add' w w' := by
    ext i
    fin_cases i <;> simp [blockFun] <;> ring
  map_smul' c w := by
    ext i
    fin_cases i <;> simp [blockFun] <;> ring

theorem coord_blockOp (v : ℝ × SignSpace) (w : HopfSpace) (i : Fin 4) :
    (blockOp v w).coord i = blockFun v w i := rfl

theorem blockOp_blockOp (v : ℝ × SignSpace) (w : HopfSpace) :
    blockOp v (blockOp v w) = ((radius v ^ 2 : ℝ) : ℂ) • w := by
  have h : ((radius v ^ 2 : ℝ) : ℂ) =
      v.1 ^ 2 + (v.2.fst * conj v.2.fst + v.2.snd * conj v.2.snd) := by
    rw [radius, Real.sq_sqrt (by positivity), SignSpace.norm_sq, Complex.mul_conj,
      Complex.mul_conj]
    push_cast
    ring
  rw [h]
  ext i
  rw [coord_blockOp, coord_smul]
  fin_cases i <;> simp [blockFun, coord_blockOp] <;> ring

theorem blockOp_real_smul (c : ℝ) (v : ℝ × SignSpace) (w : HopfSpace) :
    blockOp (c • v) w = (c : ℂ) • blockOp v w := by
  have h1 : (c • v.2).fst = c * v.2.fst := rfl
  have h2 : (c • v.2).snd = c * v.2.snd := rfl
  ext i
  rw [coord_blockOp, coord_smul, coord_blockOp]
  fin_cases i <;> simp [blockFun, h1, h2] <;> ring

theorem blockOp_twoGroup_smul (g : TwoGroup) (v : ℝ × SignSpace) (w : HopfSpace) :
    blockOp (v.1, g.sign • v.2) (g • w) = g • blockOp v w := by
  rcases g.eq_one_or with rfl | rfl
  · rw [one_smul, one_smul, map_one, one_smul]
  · have h (i : Fin 4) : weight TwoGroup.gen i = if (i : ℕ) < 2 then 1 else -1 := by
      simp [weight, TwoGroup.sign_gen]
    rw [TwoGroup.sign_gen, Units.neg_smul, one_smul]
    ext i
    rw [coord_units_smul, coord_blockOp, coord_blockOp]
    fin_cases i <;> simp [blockFun, h, SignSpace.fst_neg, SignSpace.snd_neg] <;> ring

theorem continuous_blockOp (w : HopfSpace) : Continuous fun v ↦ blockOp v w := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have h1 : Continuous fun v : ℝ × SignSpace ↦ (v.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  have h2 : Continuous fun v : ℝ × SignSpace ↦ v.2.fst :=
    SignSpace.continuous_fst.comp continuous_snd
  have h3 : Continuous fun v : ℝ × SignSpace ↦ v.2.snd :=
    SignSpace.continuous_snd.comp continuous_snd
  have h2' := Complex.continuous_conj.comp h2
  have h3' := Complex.continuous_conj.comp h3
  fin_cases i
  · exact ((h1.mul continuous_const).add (h2.mul continuous_const)).sub (h3'.mul continuous_const)
  · exact ((h1.mul continuous_const).add (h3.mul continuous_const)).add (h2'.mul continuous_const)
  · exact ((h2'.mul continuous_const).add (h3'.mul continuous_const)).sub (h1.mul continuous_const)
  · exact ((h2.mul continuous_const).sub (h3.mul continuous_const)).sub (h1.mul continuous_const)

/-- The projection of `W` onto the eigenspace for the positive eigenvalue of `blockOp v`. -/
def quatProj (v : ℝ × SignSpace) : HopfSpace →L[ℂ] HopfSpace :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ HopfSpace +
    (((radius v)⁻¹ : ℝ) : ℂ) • (blockOp v).toContinuousLinearMap)

theorem quatProj_apply (v : ℝ × SignSpace) (w : HopfSpace) :
    quatProj v w = (2 : ℂ)⁻¹ • (w + (((radius v)⁻¹ : ℝ) : ℂ) • blockOp v w) := rfl

theorem radius_pos {v : ℝ × SignSpace} (hv : v ≠ 0) : 0 < radius v := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h ↦ hv ?_
  have h1 := (Real.sqrt_eq_zero (by positivity)).1 h.symm
  have h2 : v.1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg v.1, sq_nonneg ‖v.2‖])
  have h3 : ‖v.2‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg v.1, sq_nonneg ‖v.2‖])
  exact Prod.ext h2 (norm_eq_zero.1 h3)

theorem quatProj_idem {v : ℝ × SignSpace} (hv : v ≠ 0) (w : HopfSpace) :
    quatProj v (quatProj v w) = quatProj v w := by
  have h : (radius v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos hv).ne'
  simp only [quatProj_apply, map_smul, map_add, blockOp_blockOp, smul_add, smul_smul]
  have h1 : (((radius v)⁻¹ : ℝ) : ℂ) * ((((radius v)⁻¹ : ℝ) : ℂ) * ((radius v ^ 2 : ℝ) : ℂ)) =
      1 := by
    push_cast
    field_simp
  ext i
  simp only [coord_add, coord_smul]
  linear_combination 4⁻¹ * w.coord i * h1

theorem quatProj_real_smul {c : ℝ} (hc : 0 < c) (v : ℝ × SignSpace) :
    quatProj (c • v) = quatProj v := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [quatProj_apply, quatProj_apply, radius_smul hc.le, blockOp_real_smul, smul_smul]
  congr 3
  push_cast
  rw [mul_inv]
  field_simp

theorem quatProj_twoGroup_smul (g : TwoGroup) (v : ℝ × SignSpace) (w : HopfSpace) :
    quatProj (v.1, g.sign • v.2) (g • w) = g • quatProj v w := by
  have h : radius (v.1, g.sign • v.2) = radius v := by
    rw [radius, radius]
    exact congrArg (fun r : ℝ ↦ √(v.1 ^ 2 + r ^ 2)) (norm_units_smul g.sign v.2)
  rw [quatProj_apply, quatProj_apply, h, blockOp_twoGroup_smul, smul_comm g ((2 : ℂ)⁻¹),
    smul_add g, smul_comm g (((radius v)⁻¹ : ℝ) : ℂ)]

/-- The value at `p(s)` is the projection onto the span of `s` and `j(s)`. -/
theorem quatProj_hopfVec (s : UnitSphere HopfSpace) (w : HopfSpace) :
    quatProj (hopfVec s) w =
      lineProjection s w + lineProjection (symmetry.toHomeomorph s) w := by
  have h1 : (Complex.normSq ((s : HopfSpace).coord 0) + Complex.normSq ((s : HopfSpace).coord 1) +
      (Complex.normSq ((s : HopfSpace).coord 2) + Complex.normSq ((s : HopfSpace).coord 3)) : ℂ) =
        1 := by
    have h2 := norm_sq (s : HopfSpace)
    rw [norm_coe, one_pow] at h2
    exact_mod_cast h2.symm
  have h2 : ((symmetry.toHomeomorph s : UnitSphere HopfSpace) : HopfSpace) =
      (s : HopfSpace).quat := rfl
  rw [quatProj_apply, radius_hopfVec_coe, lineProjection_apply, lineProjection_apply, h2]
  simp only [← Complex.mul_conj] at h1
  have hc : conj (2 : ℂ) = 2 := map_ofNat _ 2
  ext i
  rw [coord_smul, coord_add, coord_smul, coord_blockOp, coord_add, coord_smul, coord_smul,
    coord_quat, inner_eq, inner_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [coord_quat]
  fin_cases i
  · simp [blockFun, hopfVec, quatFun, ← Complex.mul_conj, hc]
    linear_combination (-2⁻¹ * w.coord 0) * h1
  · simp [blockFun, hopfVec, quatFun, ← Complex.mul_conj, hc]
    linear_combination (-2⁻¹ * w.coord 1) * h1
  · simp [blockFun, hopfVec, quatFun, ← Complex.mul_conj, hc]
    linear_combination (-2⁻¹ * w.coord 2) * h1
  · simp [blockFun, hopfVec, quatFun, ← Complex.mul_conj, hc]
    linear_combination (-2⁻¹ * w.coord 3) * h1

/-! ### The bundle -/

/-- The projections `H` on the sphere for `ℂ²`. -/
def hopfProj (q : PoleSphere SignSpace) : HopfSpace →L[ℂ] HopfSpace := quatProj q.coords

theorem continuous_hopfProj : Continuous hopfProj := by
  refine continuous_clm_apply.2 fun w ↦ ?_
  have h1 : Continuous fun q : PoleSphere SignSpace ↦ (((radius q.coords)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_radius.comp continuous_coords).inv₀
      fun q ↦ (radius_pos q.coords_ne_zero).ne')
  have h2 : Continuous fun q : PoleSphere SignSpace ↦ blockOp q.coords w :=
    (continuous_blockOp w).comp continuous_coords
  exact (continuous_const (y := (2 : ℂ)⁻¹)).smul ((continuous_const (y := w)).add (h1.smul h2))

theorem hopfProj_idem (q : PoleSphere SignSpace) (w : HopfSpace) :
    hopfProj q (hopfProj q w) = hopfProj q w := quatProj_idem q.coords_ne_zero w

theorem hopfProj_smul (g : TwoGroup) (q : PoleSphere SignSpace) (w : HopfSpace) :
    hopfProj (g • q) (hopfRho g w) = hopfRho g (hopfProj q w) :=
  quatProj_twoGroup_smul g q.coords w

theorem hopfProj_hopfPoint (s : UnitSphere HopfSpace) (w : HopfSpace) :
    hopfProj (hopfPoint s) w =
      lineProjection s w + lineProjection (symmetry.toHomeomorph s) w := by
  rw [← quatProj_hopfVec, hopfProj, hopfPoint, coords_normalize, quatProj_real_smul]
  exact inv_pos.2 (norm_pos_iff.2 (hopfVec_ne_zero s))

/-- **The class of the quaternionic Hopf bundle.** -/
def hopfClass : ContinuousK TwoGroup (PoleSphere SignSpace) :=
  SplitK0.of (opBundle hopfRho hopfProj continuous_hopfProj hopfProj_idem hopfProj_smul)

/-- The pullback of the quaternionic Hopf bundle along the Hopf map is the sum of the line bundles
of the vectors `s` and `j(s)`. -/
theorem pull_hopfClass : pullContinuousK hopfMap continuous_hopfMap hopfClass =
    SphereField.self.lineClass + SphereField.quat.lineClass := by
  have h (s t : UnitSphere HopfSpace) (h : ⟪(t : HopfSpace), (s : HopfSpace)⟫_ℂ = 0)
      (w : HopfSpace) : lineProjection t (lineProjection s w) = 0 := by
    rw [lineProjection_apply, lineProjection_apply, inner_smul_right, h, mul_zero, zero_smul]
  rw [hopfClass, pull_opBundle]
  refine of_opBundle_add hopfRho _ _ _ _ _ _ _ _ _ _ _ _ (fun y w ↦ ?_) (fun y w ↦ ?_)
    fun y w ↦ ?_
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    refine h _ _ ?_ w
    rw [← inner_conj_symm]
    exact (congrArg conj (inner_quat_self (s : HopfSpace))).trans (map_zero _)
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact h _ _ (inner_quat_self (s : HopfSpace)) w
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact hopfProj_hopfPoint s w

end HopfSpace

end TopComb
