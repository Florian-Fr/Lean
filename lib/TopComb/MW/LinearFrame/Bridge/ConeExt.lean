module

public import TopComb.MW.LinearFrame.Bridge.KillDisc
public import TopComb.Unknot.BallLocal

@[expose] public section

/-!
# The cone extension of a PL self-embedding of the cube's boundary (the surgery-step bridge)

LML-F's (Θ2) identifies the core sphere of the local model with `u ∘ ρ`, `ρ` a PL homeomorphism of
`∂I^{k+1}`. The killing disc of `exists_killDisc` is then bounded by `u ∘ ρ`. To be bounded by `u`,
it is precomposed with a PL embedding of `I^{k+1}` that extends `ρ⁻¹`: the cone extension.

On the cross-polytope the cone extension `ĝ(z) = ‖z‖₁ g(z/‖z‖₁)` of a PL map `g` of the cross-sphere
is PL. On each orthant `‖·‖₁` is linear, and over a convex piece `{f ≤ 0}` of `g` the cone is cut
out by the homogenized inequalities `f.lin z + f 0 · ‖z‖₁ ≤ 0`, on which `ĝ` is linear. The cube
chart `exists_plCubeChart` moves it to the cube.

## Main results

* `TopComb.MW.LinearFrame.KillDisc.exists_cubeExt`.
-/

noncomputable section

open Set Metric TauCeti TopComb.UKCollar

namespace TopComb.MW.LinearFrame

namespace KillDisc

variable {K : ℕ}

/-- The cone extension on the cross-polytope. -/
def coneExt (g : (Fin K → ℝ) → Fin K → ℝ) (z : Fin K → ℝ) : Fin K → ℝ :=
  l1Norm z • g ((l1Norm z)⁻¹ • z)

theorem l1Norm_inv_smul {z : Fin K → ℝ} (hz : z ≠ 0) : l1Norm ((l1Norm z)⁻¹ • z) = 1 := by
  have h0 : l1Norm z ≠ 0 := fun h => hz (l1Norm_eq_zero_iff.1 h)
  rw [l1Norm_smul, abs_inv, abs_of_nonneg (l1Norm_nonneg z), inv_mul_cancel₀ h0]

theorem coneExt_sphere (g : (Fin K → ℝ) → Fin K → ℝ) {z : Fin K → ℝ} (hz : z ∈ crossSphere K) :
    coneExt g z = g z := by
  simp [coneExt, mem_crossSphere.1 hz]

theorem coneExt_zero (g : (Fin K → ℝ) → Fin K → ℝ) : coneExt g 0 = 0 := by
  simp [coneExt, l1Norm_zero]

theorem l1Norm_coneExt {g : (Fin K → ℝ) → Fin K → ℝ} (hgm : MapsTo g (crossSphere K) (crossSphere K))
    (z : Fin K → ℝ) : l1Norm (coneExt g z) = l1Norm z := by
  by_cases h0 : z = 0
  · rw [h0, coneExt_zero]
  · rw [coneExt, l1Norm_smul, abs_of_nonneg (l1Norm_nonneg z),
      mem_crossSphere.1 (hgm (mem_crossSphere.2 (l1Norm_inv_smul h0))), mul_one]

theorem injective_coneExt {g : (Fin K → ℝ) → Fin K → ℝ} (hgi : InjOn g (crossSphere K))
    (hgm : MapsTo g (crossSphere K) (crossSphere K)) : Function.Injective (coneExt g) := by
  intro z z' he
  have hc := congrArg l1Norm he
  rw [l1Norm_coneExt hgm, l1Norm_coneExt hgm] at hc
  by_cases h0 : z = 0
  · rw [h0, l1Norm_zero] at hc
    rw [h0, l1Norm_eq_zero_iff.1 hc.symm]
  have hz' : z' ≠ 0 := fun h => h0 (by rw [h, l1Norm_zero] at hc; exact l1Norm_eq_zero_iff.1 hc)
  have hc0 : l1Norm z ≠ 0 := fun h => h0 (l1Norm_eq_zero_iff.1 h)
  have he' : g ((l1Norm z)⁻¹ • z) = g ((l1Norm z)⁻¹ • z') := by
    have := he
    simp only [coneExt] at this
    rw [← hc] at this
    exact smul_right_injective _ hc0 this
  have hy := hgi (mem_crossSphere.2 (l1Norm_inv_smul h0))
    (mem_crossSphere.2 (by rw [hc]; exact l1Norm_inv_smul hz')) he'
  exact smul_right_injective _ (inv_ne_zero hc0) hy

/-- On the orthant of the sign vector `σ`, `‖z‖₁` is the linear functional `signLinear σ`. -/
theorem l1Norm_eq_signLinear {σ : Fin K → Bool} {z : Fin K → ℝ} (hz : z ∈ orthantX σ) :
    l1Norm z = signLinear σ z := by
  simp only [l1Norm, signLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hz i
  simp only [sgnB] at this
  split_ifs at this ⊢ with h
  · rw [one_mul] at this ⊢; exact abs_of_nonneg this
  · rw [neg_one_mul] at this ⊢; exact abs_of_nonpos (by linarith)

theorem mem_orthantX_sign (z : Fin K → ℝ) : z ∈ orthantX (fun i => decide (0 ≤ z i)) := by
  intro i
  by_cases h : 0 ≤ z i
  · simp [sgnB, h]
  · simp only [sgnB, h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith [not_le.1 h]

theorem isConvexPolyhedron_orthantX (σ : Fin K → Bool) : IsConvexPolyhedron (orthantX σ) := by
  have : orthantX σ = ⋂ i, {z : Fin K → ℝ | (0 : ℝ) ≤ (sgnB (σ i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).toContinuousAffineMap z} := by
    ext z
    simp [orthantX, mem_iInter]
  rw [this]
  exact isConvexPolyhedron_iInter fun i => isConvexPolyhedron_ge' _ _

/-- The homogenization of an affine functional along `signLinear σ`. -/
def homog (σ : Fin K → Bool) (f : (Fin K → ℝ) →ᴬ[ℝ] ℝ) : (Fin K → ℝ) →ᴬ[ℝ] ℝ :=
  (f.contLinear + f 0 • signLinear σ).toContinuousAffineMap

/-- The homogenization of an affine map along `signLinear σ`. -/
def homogV (σ : Fin K → Bool) (A : (Fin K → ℝ) →ᴬ[ℝ] (Fin K → ℝ)) :
    (Fin K → ℝ) →ᴬ[ℝ] (Fin K → ℝ) :=
  (A.contLinear + (signLinear σ).smulRight (A 0)).toContinuousAffineMap

theorem affine_decomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin K → ℝ) →ᴬ[ℝ] F) (y : Fin K → ℝ) : f y = f.contLinear y + f 0 := by
  have := congrFun f.decomp y
  simpa using this

theorem homog_smul (σ : Fin K → Bool) (f : (Fin K → ℝ) →ᴬ[ℝ] ℝ) (c : ℝ)
    {y : Fin K → ℝ} (hy : signLinear σ y = 1) : homog σ f (c • y) = c * f y := by
  simp only [homog]
  rw [affine_decomp f y]
  simp [hy]

theorem homogV_smul (σ : Fin K → Bool) (A : (Fin K → ℝ) →ᴬ[ℝ] (Fin K → ℝ)) (c : ℝ)
    {y : Fin K → ℝ} (hy : signLinear σ y = 1) : homogV σ A (c • y) = c • A y := by
  simp only [homogV]
  rw [affine_decomp A y]
  simp [hy, smul_add]

/-- **The cone extension is PL.** -/
theorem isPiecewiseAffineOn_coneExt {g : (Fin K → ℝ) → Fin K → ℝ}
    (hg : IsPiecewiseAffineOn g (crossSphere K)) : IsPiecewiseAffineOn (coneExt g) (crossBall K) := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := isPiecewiseAffineOn_iff.1 hg
  choose m f hf using fun j => isConvexPolyhedron_iff.1 (hC j)
  -- the pieces
  set P : Option ((Fin K → Bool) × Fin n) → Set (Fin K → ℝ) := fun o => o.elim
    (⋂ i, {z : Fin K → ℝ | (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i
      ).toContinuousAffineMap z ≤ 0} ∩ {z | (0 : ℝ) ≤ (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin K => ℝ) i).toContinuousAffineMap z})
    fun p => orthantX p.1 ∩ ⋂ l, {z | homog p.1 (f p.2 l) z ≤ 0} with hPdef
  have hzero : ∀ z, z ∈ P none ↔ z = 0 := fun z => by
    simp only [hPdef, Option.elim, mem_iInter, mem_inter_iff, mem_ofPred_eq,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply]
    exact ⟨fun h => funext fun i => le_antisymm (h i).1 (h i).2,
      fun h i => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  refine isPiecewiseAffineOn_of_finite (C := P)
    (A := fun o => o.elim 0 fun p => homogV p.1 (A p.2)) (fun o => ?_) (fun z _ => ?_) fun o => ?_
  · cases o with
    | none =>
      exact isConvexPolyhedron_iInter fun i =>
        (isConvexPolyhedron_le' _ _).inter (isConvexPolyhedron_ge' _ _)
    | some p =>
      exact (isConvexPolyhedron_orthantX p.1).inter
        (isConvexPolyhedron_iInter fun l => isConvexPolyhedron_le' _ _)
  · by_cases h0 : z = 0
    · exact mem_iUnion.2 ⟨none, (hzero z).2 h0⟩
    set c := l1Norm z
    have hc0 : 0 < c := lt_of_le_of_ne (l1Norm_nonneg z) fun h => h0 (l1Norm_eq_zero_iff.1 h.symm)
    have hy : c⁻¹ • z ∈ crossSphere K := mem_crossSphere.2 (l1Norm_inv_smul h0)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
    set σ : Fin K → Bool := fun i => decide (0 ≤ z i)
    have hσ := mem_orthantX_sign z
    have hzc : c • (c⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    have hsl : signLinear σ (c⁻¹ • z) = 1 := by
      rw [map_smul, smul_eq_mul, ← l1Norm_eq_signLinear hσ, inv_mul_cancel₀ hc0.ne']
    refine mem_iUnion.2 ⟨some (σ, j), hσ, mem_iInter.2 fun l => ?_⟩
    have hjl : f j l (c⁻¹ • z) ≤ 0 := by
      have := hj; rw [hf j] at this; exact this l
    show homog σ (f j l) z ≤ 0
    rw [← hzc, homog_smul σ _ _ hsl]
    exact mul_nonpos_of_nonneg_of_nonpos hc0.le hjl
  · intro z hz
    cases o with
    | none =>
      have h0 := (hzero z).1 hz.2
      simp [h0, coneExt_zero]
    | some p =>
      obtain ⟨σ, j⟩ := p
      obtain ⟨-, hσ, hl⟩ := hz
      by_cases h0 : z = 0
      · simp [h0, coneExt_zero, homogV]
      set c := l1Norm z
      have hc0 : 0 < c :=
        lt_of_le_of_ne (l1Norm_nonneg z) fun h => h0 (l1Norm_eq_zero_iff.1 h.symm)
      have hy : c⁻¹ • z ∈ crossSphere K := mem_crossSphere.2 (l1Norm_inv_smul h0)
      have hzc : c • (c⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
      have hsl : signLinear σ (c⁻¹ • z) = 1 := by
        rw [map_smul, smul_eq_mul, ← l1Norm_eq_signLinear hσ, inv_mul_cancel₀ hc0.ne']
      have hyC : c⁻¹ • z ∈ C j := by
        rw [hf j]
        intro l
        have h1 := mem_iInter.1 hl l
        simp only [mem_ofPred_eq] at h1
        rw [← hzc, homog_smul σ _ _ hsl] at h1
        exact nonpos_of_mul_nonpos_right (by linarith) hc0
      show coneExt g z = homogV σ (A j) z
      rw [coneExt, heq j ⟨hy, hyC⟩]
      conv_rhs => rw [← hzc]
      rw [homogV_smul σ _ _ hsl]

/-- **The cone extension on the cube.** A PL self-embedding `r` of `∂I^K` extends to a PL
self-embedding of `I^K`. -/
theorem exists_cubeExt {r : (Fin K → ℝ) → Fin K → ℝ} (hr : TauCeti.IsPLOn r (sphere 0 1))
    (hri : InjOn r (sphere 0 1)) (hrm : MapsTo r (sphere 0 1) (sphere 0 1)) :
    ∃ R : (Fin K → ℝ) → Fin K → ℝ, TauCeti.IsPLOn R (closedBall 0 1) ∧ InjOn R (closedBall 0 1) ∧
      MapsTo R (closedBall 0 1) (closedBall 0 1) ∧ EqOn R r (sphere 0 1) := by
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', hTs, -⟩ := exists_plCubeChart K
  have hT's : MapsTo T' (sphere 0 1) (crossSphere K) := fun x hx => by
    have hxb := sphere_subset_closedBall hx
    exact (hTs _ (hT'm hxb)).1 (by rw [hTT' hxb]; exact hx)
  have hTs' : MapsTo T (crossSphere K) (sphere 0 1) := fun z hz =>
    (hTs _ (crossSphere_subset_crossBall hz)).2 hz
  set g : (Fin K → ℝ) → Fin K → ℝ := T' ∘ r ∘ T with hg
  have hgm : MapsTo g (crossSphere K) (crossSphere K) := fun z hz => hT's (hrm (hTs' hz))
  have hgi : InjOn g (crossSphere K) := by
    refine (hTT'.injOn.mono sphere_subset_closedBall).comp (hri.comp
      (hT'T.injOn.mono crossSphere_subset_crossBall) hTs') fun z hz => hrm (hTs' hz)
  have hgpl : TauCeti.IsPLOn g (crossSphere K) :=
    (hT'.comp (hr.comp (hT.mono crossSphere_subset_crossBall) hTs')
      fun z hz => sphere_subset_closedBall (hrm (hTs' hz)))
  have hSc : IsCompact (crossSphere K) := (isCompact_crossBall K).of_isClosed_subset
    (isClosed_eq (continuousOn_univ.1 (isPLOn_l1Norm univ).continuousOn) continuous_const)
    crossSphere_subset_crossBall
  have hext := isPiecewiseAffineOn_coneExt (hgpl.isPiecewiseAffineOn_of_isCompact hSc)
  have hmaps : MapsTo (coneExt g) (crossBall K) (crossBall K) := fun z hz => by
    rw [mem_crossBall, l1Norm_coneExt hgm]; exact hz
  refine ⟨T ∘ coneExt g ∘ T', ?_, ?_, ?_, ?_⟩
  · exact hT.comp (hext.isPLOn.comp hT' hT'm) fun x hx => hmaps (hT'm hx)
  · exact (hT'T.injOn.comp ((injective_coneExt hgi hgm).injOn) hmaps).comp hTT'.injOn hT'm
  · exact fun x hx => hTm (hmaps (hT'm hx))
  · intro x hx
    have hz := hT's hx
    simp only [Function.comp_apply]
    rw [coneExt_sphere g hz, hg, Function.comp_apply, Function.comp_apply,
      hTT' (sphere_subset_closedBall hx), hTT' (sphere_subset_closedBall (hrm hx))]

end KillDisc

end TopComb.MW.LinearFrame
