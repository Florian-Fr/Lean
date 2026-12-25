module

public import TopComb.TransformationGroups.SphereInvolutions.Charts

/-!
# Charts in which an equivariant function is a pair of coordinates

Let `T` be a smooth involution of a manifold `M` of dimension `k + 2` whose fixed set has dimension
`k`, and let `γ : M → ℂ` be a smooth function with `γ T = -γ` whose differential is onto at the
fixed point `x`. Then there is a diffeomorphism `φ` of `ℝᵏ⁺²` onto a neighbourhood of `x`, as small
as desired, such that `φ(0) = x`, `φ L = T φ` for the linear involution `L` that fixes the first `k`
coordinates, and `γ(φ(v)) = r(v) (v_k + i v_{k+1})` with `r(v) > 0`
(`TopComb.exists_chart_lastPlane`).

The first `k` coordinates come from a linearizing chart, the last two from `γ`; the inverse function
theorem applies. The factor is `r(v) = ρ (1 + |v|²)^{-1/2}`, `TopComb.planeRadius ρ v`, from the
parametrization of a ball by `ℝᵏ⁺²`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

namespace TopComb

variable {k : ℕ}

/-- **The last two coordinates** `v_k + i v_{k+1}` of `v ∈ ℝᵏ⁺²`. -/
def lastPlane (k : ℕ) : Euc (k + 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨v (Fin.natAdd k 0), v (Fin.natAdd k 1)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => by
        refine Complex.ext ?_ ?_
        · exact (Complex.smul_re r (⟨v (Fin.natAdd k 0), v (Fin.natAdd k 1)⟩ : ℂ)).symm
        · exact (Complex.smul_im r (⟨v (Fin.natAdd k 0), v (Fin.natAdd k 1)⟩ : ℂ)).symm }

theorem lastPlane_apply (v : Euc (k + 2)) :
    lastPlane k v = ⟨v (Fin.natAdd k 0), v (Fin.natAdd k 1)⟩ :=
  rfl

/-- The vector with the first `k` coordinates of `v` and the last two coordinates `w`. -/
def replacePlane (k : ℕ) : Euc (k + 2) × ℂ →L[ℝ] Euc (k + 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2
        (Fin.append (fun i : Fin k => p.1 (Fin.castAdd 2 i)) ![p.2.re, p.2.im])
      map_add' := fun p q => by
        ext i
        induction i using Fin.addCases with
        | left i => simp
        | right i => fin_cases i <;> simp
      map_smul' := fun r p => by
        ext i
        induction i using Fin.addCases with
        | left i => simp
        | right i => fin_cases i <;> simp }

theorem replacePlane_castAdd (p : Euc (k + 2) × ℂ) (i : Fin k) :
    replacePlane k p (Fin.castAdd 2 i) = p.1 (Fin.castAdd 2 i) :=
  Fin.append_left (fun i : Fin k => p.1 (Fin.castAdd 2 i)) ![p.2.re, p.2.im] i

theorem lastPlane_replacePlane (p : Euc (k + 2) × ℂ) :
    lastPlane k (replacePlane k p) = p.2 :=
  Complex.ext
    (Fin.append_right (fun i : Fin k => p.1 (Fin.castAdd 2 i)) ![p.2.re, p.2.im] 0)
    (Fin.append_right (fun i : Fin k => p.1 (Fin.castAdd 2 i)) ![p.2.re, p.2.im] 1)

/-- A vector is determined by its first `k` and its last two coordinates. -/
theorem ext_lastPlane {v w : Euc (k + 2)}
    (h : ∀ i : Fin k, v (Fin.castAdd 2 i) = w (Fin.castAdd 2 i))
    (h' : lastPlane k v = lastPlane k w) : v = w := by
  ext i
  induction i using Fin.addCases with
  | left i => exact h i
  | right i =>
    fin_cases i
    · exact congrArg Complex.re h'
    · exact congrArg Complex.im h'

theorem linInvolution_castAdd (v : Euc (k + 2)) (i : Fin k) :
    linInvolution (k + 2) k v (Fin.castAdd 2 i) = v (Fin.castAdd 2 i) := by
  rw [linInvolution_apply, ite_eq_left (by simp)]

theorem lastPlane_linInvolution (v : Euc (k + 2)) :
    lastPlane k (linInvolution (k + 2) k v) = -lastPlane k v := by
  refine Complex.ext ?_ ?_
  · change linInvolution (k + 2) k v (Fin.natAdd k 0) = -v (Fin.natAdd k 0)
    rw [linInvolution_apply, ite_eq_right (by simp)]
  · change linInvolution (k + 2) k v (Fin.natAdd k 1) = -v (Fin.natAdd k 1)
    rw [linInvolution_apply, ite_eq_right (by simp)]

/-- The fixed vectors of the linear involution are the zeros of the last two coordinates. -/
theorem linInvolution_eq_iff_lastPlane (v : Euc (k + 2)) :
    linInvolution (k + 2) k v = v ↔ lastPlane k v = 0 := by
  refine ⟨fun h => ?_, fun h => ext_lastPlane (linInvolution_castAdd v) ?_⟩
  · have := lastPlane_linInvolution v
    rw [h] at this
    exact self_eq_neg.1 this
  · rw [lastPlane_linInvolution, h, neg_zero]

theorem lastPlane_stdFrame (i : Fin k) : lastPlane k (stdFrame (k + 2) k i) = 0 :=
  (linInvolution_eq_iff_lastPlane _).1 (linInvolution_stdFrame (by omega) i)

/-- The factor `ρ (1 + |v|²)^{-1/2}`. -/
def planeRadius (ρ : ℝ) (v : Euc (k + 2)) : ℝ := ρ * (√(1 + ‖v‖ ^ 2))⁻¹

theorem planeRadius_pos {ρ : ℝ} (hρ : 0 < ρ) (v : Euc (k + 2)) : 0 < planeRadius ρ v :=
  mul_pos hρ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))

theorem ballParam_eq_planeRadius {ρ : ℝ} (hρ : 0 < ρ) (v : Euc (k + 2)) :
    ballParam 0 ρ v = planeRadius ρ v • v := by
  rw [ballParam_apply 0 hρ, zero_add, smul_smul, planeRadius]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc (k + 2)) M]
  [IsManifold (𝓡 (k + 2)) ∞ M] {T : M → M} {γ : M → ℂ}

omit [IsManifold (𝓡 (k + 2)) ∞ M] in
/-- The differential of a function with `γ T = -γ` at a fixed point of `T`. -/
theorem mfderiv_apply_involution (hsm : ContMDiff (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ T)
    (hγ : ContMDiff (𝓡 (k + 2)) 𝓘(ℝ, ℂ) ∞ γ) (hγT : ∀ y, γ (T y) = -γ y) {x : M} (hx : T x = x)
    (w : Euc (k + 2)) :
    (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ x
      (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) T x w : Euc (k + 2)) : ℂ) =
      -(mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ x w : ℂ) := by
  have h1 := mfderiv_comp_apply x ((hγ _).mdifferentiableAt (by simp))
    ((hsm x).mdifferentiableAt (by simp)) w
  have h2 : mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) (γ ∘ T) x = mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) (-γ) x :=
    Filter.EventuallyEq.mfderiv_eq (.of_forall hγT)
  have h3 := ((hγ x).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
  rw [h2, h3] at h1
  exact ((mfderiv_apply_congr_point γ hx _).symm.trans h1.symm)

/-- **Charts in which `γ` is the pair of the last two coordinates.** Let `T` be a smooth involution
of a `(k + 2)`-manifold, `γ` a smooth function with `γ T = -γ`, and let `dγ` be onto at the fixed
point `x`, at which the fixed set has dimension `k`, with the frame `b`. In every neighbourhood `U`
of `x` there is an equivariant embedding `φ` of `ℝᵏ⁺²` with `φ(0) = x` and
`γ(φ(v)) = ρ (1 + |v|²)^{-1/2} (v_k + i v_{k+1})`, and its differential at `0` takes the first `k`
basis vectors to `ρ b`. -/
theorem exists_chart_lastPlane (hT : Involutive T)
    (hsm : ContMDiff (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ T) (hγ : ContMDiff (𝓡 (k + 2)) 𝓘(ℝ, ℂ) ∞ γ)
    (hγT : ∀ y, γ (T y) = -γ y) {x : M} (hx : T x = x)
    (hd : Surjective (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ x))
    {b : Fin k → TangentSpace (𝓡 (k + 2)) x} (hb : IsFixedFrame (𝓡 (k + 2)) T x b)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : Euc (k + 2) → M, IsLocalDiffeomorph (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ φ ∧ Injective φ ∧
      (∀ v, φ (linInvolution (k + 2) k v) = T (φ v)) ∧ φ 0 = x ∧ (∀ v, φ v ∈ U) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ (∀ v, γ (φ v) = (planeRadius ρ v : ℂ) * lastPlane k v) ∧
        ∀ i, (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) φ 0 (stdFrame (k + 2) k i : Euc (k + 2)) :
          Euc (k + 2)) = ρ • (b i : Euc (k + 2)) := by
  obtain ⟨ε, h1, h2, h3, h4, h5, h6⟩ := exists_linearizing_chart hT hsm hx
  have hTd := hsm.mdifferentiable (by simp)
  let D : Euc (k + 2) →ₗ[ℝ] Euc (k + 2) := (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) T x).toLinearMap
  have hD : ∀ v, D (D v) = v := fun v => by
    have h := mfderiv_comp_apply x (hTd _) (hTd x) v
    have h' : mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) (T ∘ T) x =
        mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) (id : M → M) x :=
      Filter.EventuallyEq.mfderiv_eq (.of_forall hT)
    have h'' : (mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) (T ∘ T) x v : Euc (k + 2)) = v := by
      rw [h', mfderiv_id]
      rfl
    exact ((mfderiv_apply_congr_point T hx _).symm.trans h.symm).trans h''
  obtain ⟨P, hP, hPL⟩ := SphereInvolution.exists_linearEquiv_of_frame hD hb.1 hb.2
  let Q : Euc (k + 2) ≃L[ℝ] Euc (k + 2) := P.toContinuousLinearEquiv
  let g : Euc (k + 2) →L[ℝ] ℂ := mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) γ x
  have hgD : ∀ v, g (D v) = -g v := mfderiv_apply_involution hsm hγ hγT hx
  -- The map with the first coordinates of the linearizing chart and the last coordinates `γ`.
  let Ψ : M → Euc (k + 2) := fun y => replacePlane k (Q.symm (ε y), γ y)
  have hγ0 : γ x = 0 := by
    have := hγT x
    rw [hx] at this
    exact self_eq_neg.1 this
  have hΨx : Ψ x = 0 := by
    change replacePlane k (Q.symm (ε x), γ x) = 0
    rw [h2, hγ0, map_zero, ← Prod.zero_eq_mk, map_zero]
  have hΨT : ∀ y ∈ ε.source, Ψ (T y) = linInvolution (k + 2) k (Ψ y) := fun y hy => by
    have h7 : Q.symm (ε (T y)) = linInvolution (k + 2) k (Q.symm (ε y)) := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      change ε (T y) = P (linInvolution (k + 2) k (P.symm (ε y)))
      rw [hPL, P.apply_symm_apply]
      exact (h5 y hy).2
    refine ext_lastPlane (fun i => ?_) ?_
    · change replacePlane k (Q.symm (ε (T y)), _) _ = _
      rw [linInvolution_castAdd, replacePlane_castAdd, replacePlane_castAdd]
      change Q.symm (ε (T y)) _ = _
      rw [h7, linInvolution_castAdd]
    · rw [lastPlane_linInvolution, lastPlane_replacePlane, lastPlane_replacePlane]
      exact hγT y
  have hΨd : HasMFDerivAt (𝓡 (k + 2)) (𝓡 (k + 2)) Ψ x
      ((replacePlane k).comp ((Q.symm : Euc (k + 2) →L[ℝ] Euc (k + 2)).prod g)) := by
    have h7 : HasMFDerivAt (𝓡 (k + 2)) (𝓡 (k + 2)) (fun y => Q.symm (ε y)) x
        (Q.symm : Euc (k + 2) →L[ℝ] Euc (k + 2)) :=
      (Q.symm : Euc (k + 2) →L[ℝ] Euc (k + 2)).hasFDerivAt.hasMFDerivAt.comp x h6
    have h8 : HasMFDerivAt (𝓡 (k + 2)) 𝓘(ℝ, Euc (k + 2) × ℂ) (fun y => (Q.symm (ε y), γ y)) x
        ((Q.symm : Euc (k + 2) →L[ℝ] Euc (k + 2)).prod g) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h7.prodMk ((hγ x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (replacePlane k).hasFDerivAt.hasMFDerivAt.comp x h8
  have hinj : Injective
      ((replacePlane k).comp ((Q.symm : Euc (k + 2) →L[ℝ] Euc (k + 2)).prod g)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h7 : ∀ i : Fin k, Q.symm w (Fin.castAdd 2 i) = 0 := fun i =>
      (replacePlane_castAdd (Q.symm w, g w) i).symm.trans
        (congrArg (fun v : Euc (k + 2) => v (Fin.castAdd 2 i)) hw)
    have h8 : g w = 0 := (lastPlane_replacePlane (Q.symm w, g w)).symm.trans
      ((congrArg (lastPlane k) hw).trans (map_zero _))
    -- `g P` factors through the last two coordinates.
    let l : ℂ →ₗ[ℝ] ℂ :=
      (g.comp ((Q : Euc (k + 2) →L[ℝ] Euc (k + 2)).comp ((replacePlane k).comp
        (ContinuousLinearMap.inr ℝ (Euc (k + 2)) ℂ)))).toLinearMap
    have hl : ∀ v, l (lastPlane k v) = g (P v) := fun v => by
      change g (P (replacePlane k (0, lastPlane k v))) = _
      have h9 : lastPlane k (v - replacePlane k (0, lastPlane k v)) = 0 := by
        rw [map_sub, lastPlane_replacePlane, sub_self]
      have h10 := (linInvolution_eq_iff_lastPlane _).2 h9
      have h11 := hgD (P (v - replacePlane k (0, lastPlane k v)))
      rw [← hPL, h10] at h11
      have h12 := self_eq_neg.1 h11
      rw [map_sub, map_sub, sub_eq_zero] at h12
      exact h12.symm
    have hls : Surjective l := fun c => by
      obtain ⟨v, hv⟩ := hd c
      refine ⟨lastPlane k (P.symm v), ?_⟩
      exact (hl _).trans ((congrArg g (P.apply_symm_apply v)).trans hv)
    have h9 : lastPlane k (Q.symm w) = 0 := by
      refine (LinearMap.injective_iff_surjective.2 hls) ?_
      rw [hl, map_zero]
      change g (P (P.symm w)) = 0
      rw [P.apply_symm_apply, h8]
    have h10 : Q.symm w = 0 := ext_lastPlane h7 (h9.trans (map_zero _).symm)
    exact Q.symm.injective (h10.trans (map_zero _).symm)
  have hΨsm : ContMDiffOn (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ Ψ ε.source := by
    have h7 : ContMDiffOn (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ (fun y => Q.symm (ε y)) ε.source :=
      Q.symm.contDiff.contMDiff.comp_contMDiffOn h3
    exact (replacePlane k).contDiff.contMDiff.comp_contMDiffOn (h7.prodMk_space hγ.contMDiffOn)
  have hloc := TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΨsm ε.open_source h1
    BoundarylessManifold.isInteriorPoint (by simp) (by rw [hΨd.mfderiv]; exact hinj) rfl
  let Φ := hloc.localInverse
  have h0 : (0 : Euc (k + 2)) ∈ Φ.source := hΨx ▸ hloc.localInverse_mem_source
  have hsx : Φ 0 = x := by
    have := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rwa [hΨx] at this
  have hsc : ContinuousAt Φ 0 :=
    Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ u ∈ ball (0 : Euc (k + 2)) ρ, u ∈ Φ.source ∧
      Φ u ∈ ε.source ∧ T (Φ u) ∈ Φ.target ∧ Φ u ∈ U := by
    have h7 : Φ 0 ∈ ε.source := hsx.symm ▸ h1
    have h8 : T (Φ 0) ∈ Φ.target := by
      rw [hsx, hx]
      exact hloc.localInverse_mem_target
    exact Metric.eventually_nhds_iff_ball.1 ((Φ.open_source.eventually_mem h0).and
      ((hsc.eventually (ε.open_source.eventually_mem h7)).and
        (((hsm.continuous.continuousAt.comp hsc).eventually (Φ.open_target.eventually_mem h8)).and
          (hsc.preimage_mem_nhds (hsx.symm ▸ hU)))))
  have hbm := fun v => hball _ (ballParam_mem (0 : Euc (k + 2)) hρ v)
  let φ : Euc (k + 2) → M := fun v => Φ (ballParam 0 ρ v)
  have hΨφ : ∀ v, Ψ (φ v) = ballParam 0 ρ v := fun v => hloc.localInverse_right_inv (hbm v).1
  have hφd : IsLocalDiffeomorph (𝓡 (k + 2)) (𝓡 (k + 2)) ∞ φ := fun v =>
    (isLocalDiffeomorph_ballParam 0 hρ v).comp _ _ (Φ.isLocalDiffeomorphAt _ _ _ (hbm v).1)
  have hb0 : ballParam (0 : Euc (k + 2)) ρ 0 = 0 := by
    rw [ballParam_eq_planeRadius hρ, smul_zero]
  have hφ0 : φ 0 = x := (congrArg Φ hb0).trans hsx
  refine ⟨φ, hφd, fun v w hvw => injective_ballParam 0 ρ ?_, fun v => ?_, hφ0,
    fun v => (hbm v).2.2.2, ρ, hρ, fun v => ?_, fun i => ?_⟩
  · rw [← hΨφ, ← hΨφ, hvw]
  · have h7 : Ψ (T (φ v)) = linInvolution (k + 2) k (ballParam 0 ρ v) := by
      rw [hΨT _ (hbm v).2.1, hΨφ]
    change Φ (ballParam 0 ρ (linInvolution (k + 2) k v)) = _
    rw [linInvolution_ballParam (map_zero _) hρ, ← h7]
    exact hloc.localInverse_left_inv (hbm v).2.2.1
  · have h7 := congrArg (lastPlane k) (hΨφ v)
    rw [lastPlane_replacePlane, ballParam_eq_planeRadius hρ, map_smul, Complex.real_smul] at h7
    exact h7
  · refine hinj ?_
    have h7 := mfderiv_comp_apply 0 (hφ0 ▸ hΨd.mdifferentiableAt)
      ((hφd 0).mdifferentiableAt (by simp)) (stdFrame (k + 2) k i : Euc (k + 2))
    have h8 : mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) (Ψ ∘ φ) 0 =
        mfderiv (𝓡 (k + 2)) (𝓡 (k + 2)) (ballParam 0 ρ) 0 :=
      Filter.EventuallyEq.mfderiv_eq (.of_forall hΨφ)
    rw [h8] at h7
    have h9 := (mfderiv_ballParam_zero (0 : Euc (k + 2)) hρ (stdFrame (k + 2) k i)).symm.trans h7
    have h10 := h9.trans (mfderiv_apply_congr_point Ψ hφ0 _)
    rw [hΨd.mfderiv] at h10
    refine h10.symm.trans (Eq.trans ?_ (((replacePlane k).comp
      ((Q.symm : Euc (k + 2) →L[ℝ] Euc (k + 2)).prod g)).map_smul ρ (b i : Euc (k + 2))).symm)
    refine congrArg (ρ • ·) (ext_lastPlane (fun j => ?_) ?_)
    · refine Eq.trans ?_ (replacePlane_castAdd (Q.symm (b i), g (b i)) j).symm
      change _ = P.symm (b i) _
      rw [← hP, P.symm_apply_apply]
    · refine Eq.trans ?_ (lastPlane_replacePlane (Q.symm (b i), g (b i))).symm
      rw [lastPlane_stdFrame]
      have h11 := hgD (b i)
      rw [show D (b i) = b i from (hb.2 _).1 (Submodule.subset_span ⟨i, rfl⟩)] at h11
      exact (self_eq_neg.1 h11).symm

end TopComb
