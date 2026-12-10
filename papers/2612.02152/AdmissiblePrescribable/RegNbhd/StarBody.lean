module

public import AdmissiblePrescribable.RegNbhd.Ball

@[expose] public section

/-!
# Star bodies with a homogeneous PL gauge are PL balls (C3(b))

If `γ : ℝ^d → ℝ` is PL, positively homogeneous and positive off the origin, then `{γ ≤ 1}` is a
PL `d`-ball with interior `{γ < 1}` (`isPLBall_gauge`). Its small sublevel sets are compared with
those of the sup norm (a box) by `SublevelBalls.of_zero_iff`, on a cube around the origin, and
`{γ ≤ 1}` is a rescaled small sublevel set.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable.RegNbhd

variable {m : ℕ}

/-- The affine equivalence `x ↦ a • x + v`. -/
def scaleShift (a : ℝ) (ha : a ≠ 0) (v : Fin m → ℝ) : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ) :=
  AffineEquiv.toContinuousAffineEquiv
    ((LinearEquiv.smulOfNeZero ℝ (Fin m → ℝ) a ha).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ (Fin m → ℝ) v))

theorem scaleShift_apply (a : ℝ) (ha : a ≠ 0) (v x : Fin m → ℝ) :
    scaleShift a ha v x = a • x + v := by
  simp [scaleShift, add_comm]

theorem scaleShift_symm_apply (a : ℝ) (ha : a ≠ 0) (v x : Fin m → ℝ) :
    (scaleShift a ha v).symm x = a⁻¹ • (x - v) := by
  rw [ContinuousAffineEquiv.symm_apply_eq, scaleShift_apply, smul_smul, mul_inv_cancel₀ ha,
    one_smul, sub_add_cancel]

/-- A homogeneous function positive off `0` dominates a multiple of the norm. -/
theorem exists_mul_norm_le {γ : (Fin m → ℝ) → ℝ} (hc : Continuous γ)
    (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) (hpos : ∀ x, x ≠ 0 → 0 < γ x) :
    ∃ μ > 0, ∀ x, μ * ‖x‖ ≤ γ x := by
  rcases (sphere (0 : Fin m → ℝ) 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [show γ 0 = 0 by simpa using hhom 0 0 le_rfl]
    · have : ‖x‖⁻¹ • x ∈ sphere (0 : Fin m → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      rw [hS] at this
      exact absurd this (notMem_empty _)
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hS
    hc.continuousOn
  have hx0ne : x0 ≠ 0 := by
    rintro rfl
    simp at hx0
  refine ⟨γ x0, hpos x0 hx0ne, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [show γ 0 = 0 by simpa using hhom 0 0 le_rfl]
  · have hu : ‖x‖⁻¹ • x ∈ sphere (0 : Fin m → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    have h1 := hmin hu
    simp only [mem_ofPred_eq] at h1
    have h2 : γ x = ‖x‖ * γ (‖x‖⁻¹ • x) := by
      rw [← hhom _ _ (norm_nonneg x), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
        one_smul]
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg x)

/-- **Star bodies are PL balls.** -/
theorem isPLBall_gauge {γ : (Fin m → ℝ) → ℝ} (hγ : TauCeti.IsPiecewiseAffineOn γ univ)
    (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) (hpos : ∀ x, x ≠ 0 → 0 < γ x) :
    IsPLBall m {x | γ x ≤ 1} ∧ interior {x | γ x ≤ 1} = {x | γ x < 1} := by
  have hc : Continuous γ := continuousOn_univ.1 hγ.continuousOn
  have hγ0 : γ 0 = 0 := by simpa using hhom 0 0 le_rfl
  have hnn : ∀ x, 0 ≤ γ x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hγ0]
    · exact (hpos x hx).le
  obtain ⟨μ, hμ, hμγ⟩ := exists_mul_norm_le hc hhom hpos
  -- the cube `u ∈ [0,1]^m` is mapped onto `[-R, R]^m` by `A u = 2R u - R`
  set R : ℝ := μ⁻¹ + 1
  have hR : 0 < R := by positivity
  set A := scaleShift (2 * R) (by positivity) (fun _ => -R)
  set γ' : (Fin m → ℝ) → ℝ := fun u => γ (A u)
  set z : Fin m → ℝ := fun _ => 1 / 2
  have hAz : ∀ u, A u = 0 ↔ u = z := fun u => by
    rw [scaleShift_apply]
    constructor
    · intro h
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      field_simp at this
      have h2 := (mul_eq_zero.1 this).resolve_left hR.ne'
      simp only [z]
      linarith
    · rintro rfl
      funext i
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp
      ring
  have hz : z ∈ interior (unitCube m) := by
    rw [mem_interior_unitCube]
    exact fun _ => ⟨by norm_num, by norm_num⟩
  have hγ' : TauCeti.IsPiecewiseAffineOn γ' (unitCube m) :=
    hγ.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap A.toContinuousAffineMap _)
      (mapsTo_univ _ _)
  -- the model: the sup distance to `z`
  set T := scaleShift 1 one_ne_zero (-z)
  have hmodel := sublevelBalls_boxFn T 0 (fun _ => le_rfl) fun x hx => by
    have : T x = 0 := le_antisymm hx.2 (by simpa using hx.1)
    rw [scaleShift_apply, one_smul, add_neg_eq_zero] at this
    rw [this]
    exact hz
  have hB := SublevelBalls.of_zero_iff (isCompact_unitCube m)
    (by rw [unitCube, ← pi_univ_Icc]; exact TauCeti.isConvexPolyhedron_pi_Icc 0 1) hγ'
    (isPiecewiseAffineOn_boxFn T 0 _) (fun x _ => hnn _) (fun x _ => boxFn_nonneg T 0 x)
    (fun x _ => by
      rw [boxFn_eq_zero_iff, scaleShift_apply, one_smul]
      constructor
      · intro h
        have hx : A x = 0 := by
          by_contra hne
          exact (hpos _ hne).ne' h
        rw [(hAz x).1 hx]
        simp
      · intro h
        have : x = z := by
          have h1 : x + -z ≤ 0 := by simpa using h.2
          have h2 : 0 ≤ x + -z := by simpa using h.1
          have := le_antisymm h1 h2
          rwa [add_neg_eq_zero] at this
        rw [this]
        show γ (A z) = 0
        rw [(hAz z).2 rfl, hγ0])
    (fun x _ h => by
      have hx : A x = 0 := by
        by_contra hne
        exact (hpos _ hne).ne' h
      rw [(hAz x).1 hx]
      exact hz) hmodel
  obtain ⟨δ, ⟨hball, -, hint⟩, hδ0, hδ1⟩ :=
    (hB.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and ((eventually_lt_nhds one_pos).filter_mono
      nhdsWithin_le_nhds))).exists
  have hδ0' : 0 < δ := hδ0
  -- rescale: `S u = δ⁻¹ • A u` carries `{γ' ≤ δ}` onto `{γ ≤ 1}`
  set S := scaleShift (δ⁻¹ * (2 * R)) (by positivity) (δ⁻¹ • fun _ => -R)
  have hS : ∀ u, S u = δ⁻¹ • A u := fun u => by
    rw [scaleShift_apply, scaleShift_apply, smul_add, smul_smul]
  have himg : ∀ {p : ℝ → ℝ → Prop}, (∀ t, p (δ * t) δ ↔ p t 1) → (∀ t, p t 1 → t ≤ 1) →
      S '' {u | u ∈ unitCube m ∧ p (γ' u) δ} = {x | p (γ x) 1} := by
    intro p hp hp1
    ext x
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      rw [mem_ofPred_eq, hS, ← hp, hhom _ _ (inv_nonneg.2 hδ0'.le), ← mul_assoc,
        mul_inv_cancel₀ hδ0'.ne', one_mul]
      exact hu
    · intro hx
      have hx' : γ x ≤ 1 := hp1 _ hx
      refine ⟨A.symm (δ • x), ⟨?_, ?_⟩, ?_⟩
      · -- `δ • x` lies in `[-R, R]^m`
        have hnorm : ‖δ • x‖ ≤ μ⁻¹ := by
          have h1 := hμγ (δ • x)
          rw [hhom _ _ hδ0'.le] at h1
          have h2 : μ * ‖δ • x‖ ≤ 1 := by nlinarith [hnn x]
          calc ‖δ • x‖ ≤ μ⁻¹ * 1 := (le_inv_mul_iff₀ hμ).2 h2
            _ = μ⁻¹ := mul_one _
        rw [scaleShift_symm_apply, unitCube]
        refine ⟨fun i => ?_, fun i => ?_⟩ <;>
          simp only [Pi.zero_apply, Pi.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        all_goals
          have hi := (norm_le_pi_norm (δ • x) i).trans hnorm
          rw [Real.norm_eq_abs, abs_le] at hi
          simp only [Pi.smul_apply, smul_eq_mul] at hi
        · apply mul_nonneg (by positivity)
          simp only [R] at hi ⊢
          linarith [hi.1]
        · rw [inv_mul_le_iff₀ (by positivity)]
          simp only [R] at hi ⊢
          linarith [hi.2]
      · simp only [γ', A.apply_symm_apply]
        rw [hhom _ _ hδ0'.le, hp]
        exact hx
      · rw [hS, A.apply_symm_apply, smul_smul, inv_mul_cancel₀ hδ0'.ne', one_smul]
  have hle := himg (p := (· ≤ ·)) (fun t => by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith) fun _ h => h
  have hlt := himg (p := (· < ·)) (fun t => by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith) fun _ h => h.le
  refine ⟨hle ▸ IsPLBall.image_affineEquiv hball S, ?_⟩
  rw [← hle]
  have := S.toHomeomorph.image_interior {u | u ∈ unitCube m ∧ γ' u ≤ δ}
  change S '' interior _ = interior (S '' _) at this
  rw [← this, hint, hlt]

end AdmissiblePrescribable.RegNbhd
