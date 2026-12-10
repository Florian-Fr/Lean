module

public import AdmissiblePrescribable.PLTop.Surgery.Par.S6Strip
public import AdmissiblePrescribable.PLTop.Surgery.SSetup

@[expose] public section

/-!
# The new intersection ball `δ` (C1♭)

Against `SBox.Setup`, plus the extra fields `Setup.S6Hyp`:
`δ u = G (W (φ u))` with the U-strip `φ` of `Par/S6Strip.lean`.

* `S6Hyp.isPL_δ`, `S6Hyp.injOn_δ`: PL and injective on `I^k`;
* `S6Hyp.image_δ_subset`: `δ(I^k) ⊆ F'(b_F) ∩ G(b_G)`, `S6Hyp.image_δ_neg`: `δ(I^k) ⊆ {h < 0}`;
* `S6Hyp.δ_wX`, `S6Hyp.eventually_δ_wX` (and `Y`): `δ wX = X`, and `δ = AX` near `wX` with
  `AX.linear = LGX ∘ bX ∘ diagL cX` (`S6Hyp.AX_linear`, `S6Hyp.AX_linear_F` for the `F`-side);
* `S6Hyp.hcover`: the covering property that clause 5 needs (`hcover` of `Data.clause5`);
* `S6Hyp.exists_delta`: everything bundled.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace SBox

namespace Data

variable {k nN d : ℕ} (D : Data k nN d)

theorem dep_eq_dp (t : ℝ) : D.dep t = S6.dp D.μ t := rfl

/-- On `t ∈ [0, 1]` (ramps above the push), the collar coordinate at `z = 0` is `λ τ − dep`. -/
theorem z0_zero_of_mem (hρ₁ : 0 ≤ D.ρ₁) (hκ' : 0 ≤ D.κ') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {m : Fin k → ℝ} (hτ0 : 0 ≤ D.τ m) (hτa : D.τ m ≤ D.κ' * (2 * D.a)) :
    D.z0 t m 0 = D.lam * D.τ m - D.dep t := by
  have h1 : D.κ' * (2 * D.a) ≤ D.κ' * max 0 (t + 2 * D.a) :=
    mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith [ht.1])) hκ'
  have h2 : D.κ' * (2 * D.a) ≤ D.κ' * max 0 (1 + 2 * D.a - t) :=
    mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith [ht.2])) hκ'
  rw [z0, max_eq_left (by linarith : (0 : ℝ) - D.ρ₁ ≤ 0), mul_zero, sub_zero,
    min_eq_left (le_min (hτa.trans h1) (hτa.trans h2)), max_eq_right hτ0]
  ring

/-- Off `t ∈ [0, 1]` there is no crossing. -/
theorem z0_ne_of_not_mem (hμ : 0 ≤ D.μ) (hlam : 0 ≤ D.lam) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (m : Fin k → ℝ) :
    D.z0 t m 0 ≠ 0 := by
  have hdep : D.dep t < 0 := by
    rcases lt_or_ge t 0 with h | h
    · rw [dep_eq_dp, S6.dp_of_neg hμ h]; exact h
    · have : 1 < t := by
        by_contra h'; exact ht ⟨h, not_lt.1 h'⟩
      rw [dep_eq_dp, S6.dp_of_gt hμ this]; linarith
  intro h
  unfold z0 at h
  have := mul_nonneg hlam (le_max_left (0 : ℝ) (min (D.τ m - D.cc * max 0 (0 - D.ρ₁))
    (min (D.κ' * max 0 (t + 2 * D.a)) (D.κ' * max 0 (1 + 2 * D.a - t)))))
  linarith

end Data

namespace Setup

variable {k nN q d p : ℕ}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- **The extra fields for the new ball `δ`.** -/
structure S6Hyp (S : Setup k nN q d p) where
  /-- the scaled push `λ τ = τfun μ' c₂ m₀ r`, with `m₀`, `r`, `c₂`, `μ'` as in `S6.Prm`
  (`S6.Prm.ofSingle` and `S6.τfun_mul` for the instantiation) -/
  P : S6.Prm k S.D.μ
  hlam : 0 < S.D.lam
  hτ : ∀ m, S.D.lam * S.D.τ m = P.tauS m
  hτ0 : ∀ m, 0 ≤ S.D.τ m
  hτD : ∀ m, 0 < S.D.τ m → S.D.D m = 1
  /-- the collar ramps stay above the push on `[0, 1]` -/
  hρ₁ : 0 ≤ S.D.ρ₁
  hκ' : 0 ≤ S.D.κ'
  hramp : ∀ m, S.D.τ m ≤ S.D.κ' * (2 * S.D.a)
  /-- the shifted base `W t m + (dep t / λ) • v` is injective along the strip -/
  hWsinj : InjOn (fun u => S.W (P.φ u).1 (P.φ u).2 + (S.D.dep (P.φ u).1 / S.D.lam) • S.v)
    (unitCube k)
  hWpl : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => S.W y.1 y.2) univ
  hWneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
    S.h (S.G (S.W t m + (S.D.dep t / S.D.lam) • S.v)) < 0
  /-- the affine `G`-sheets along the `M`-directions at the ends -/
  X : Fin d → ℝ
  Y : Fin d → ℝ
  rX : ℝ
  rY : ℝ
  hrX : 0 < rX
  hrY : 0 < rY
  LGX : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ
  LGY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ
  bX : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ
  bY : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ
  hGWX : ∀ m : Fin k → ℝ, ‖m‖ < rX → S.G (S.W 0 m) = X + LGX (bX m)
  hGWY : ∀ m : Fin k → ℝ, ‖m‖ < rY → S.G (S.W 1 m) = Y + LGY (bY m)

namespace S6Hyp

variable {S : Setup k nN q d p} (H : S.S6Hyp)

/-- **The new intersection ball.** -/
def δ (u : Fin k → ℝ) : Fin d → ℝ :=
  S.G (S.W (H.P.φ u).1 (H.P.φ u).2 +
    (S.D.dep (H.P.φ u).1 / S.D.lam) • S.v)

def wX : Fin k → ℝ := H.P.wX

def wY : Fin k → ℝ := H.P.wY

/-- The affine form of `δ` near `wX`. -/
def AX : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ where
  toFun u := H.X + (H.LGX ∘ₗ H.bX ∘ₗ S6.diagL (H.P.cX)) (u - H.P.wX)
  linear := H.LGX ∘ₗ H.bX ∘ₗ S6.diagL (H.P.cX)
  map_vadd' p v := by
    simp only [vadd_eq_add, add_sub_assoc, map_add]
    abel

def AY : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ where
  toFun u := H.Y + (H.LGY ∘ₗ H.bY ∘ₗ S6.diagL (H.P.cY)) (u - H.P.wY)
  linear := H.LGY ∘ₗ H.bY ∘ₗ S6.diagL (H.P.cY)
  map_vadd' p v := by
    simp only [vadd_eq_add, add_sub_assoc, map_add]
    abel

theorem AX_linear : H.AX.linear = H.LGX ∘ₗ (H.bX ∘ₗ S6.diagL (H.P.cX)) := rfl

theorem AY_linear : H.AY.linear = H.LGY ∘ₗ (H.bY ∘ₗ S6.diagL (H.P.cY)) := rfl

/-- The `F`-side factorisation, from the end-frame identity `LFX ∘ aX = LGX ∘ bX`. -/
theorem AX_linear_F {LFX : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ} {aX : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ}
    (h : LFX ∘ₗ aX = H.LGX ∘ₗ H.bX) : H.AX.linear = LFX ∘ₗ (aX ∘ₗ S6.diagL (H.P.cX)) := by
  rw [AX_linear, ← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc]

theorem AY_linear_F {LFY : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ} {aY : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ}
    (h : LFY ∘ₗ aY = H.LGY ∘ₗ H.bY) : H.AY.linear = LFY ∘ₗ (aY ∘ₗ S6.diagL (H.P.cY)) := by
  rw [AY_linear, ← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc]

/-! ### On the cube -/

variable {H}

theorem norm_mc_le {u : Fin k → ℝ} (hu : u ∈ unitCube k) : ‖H.P.mc u‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  have hb := H.P.hbw2
  have hcμ := H.P.hcμ
  have hra := H.P.hra
  have ha2 := H.P.ha2
  have hb0 := H.P.hbw
  by_cases hj : j = H.P.i₀
  · subst hj
    rw [H.P.mc_self]
    have hθ := H.P.th_mem ⟨hu.1 H.P.i₀, hu.2 H.P.i₀⟩
    have h1 : -H.P.r - H.P.a ≤ H.P.yc (H.P.th (u H.P.i₀)) := by
      rcases hθ.1.lt_or_eq with h | h
      · rcases hθ.2.lt_or_eq with h' | h'
        · exact (H.P.yc_gt h h').le
        · rw [h', H.P.yc_of_one_le (by linarith [H.P.ha0])]; linarith
      · rw [← h, H.P.yc_of_nonpos (by linarith [H.P.ha0])]; linarith
    have h2 := H.P.yc_le (H.P.th (u H.P.i₀))
    rw [abs_le]; constructor <;> linarith
  · have := H.P.mc_dom hu j hj
    have h0 := H.P.hm₀' hj
    have := abs_sub_abs_le_abs_sub (H.P.mc u j) (H.P.m₀ j)
    linarith

theorem t_mem (u : Fin k → ℝ) : S6.Tc (H.P.th (u H.P.i₀)) ∈ Icc S.tlo S.thi :=
  ⟨S.htlo.le.trans (S6.Tc_mem _).1, (S6.Tc_mem _).2.trans S.hthi.le⟩

include H in
theorem tau_nonneg (m : Fin k → ℝ) : 0 ≤ S.D.τ m := by
  exact H.hτ0 m

include H in
theorem tau_le_ramp (m : Fin k → ℝ) : S.D.τ m ≤ S.D.κ' * (2 * S.D.a) := by
  exact H.hramp m

/-- The crossing condition, in the clean form. -/
theorem z0_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (m : Fin k → ℝ) :
    S.D.z0 t m 0 = H.P.tauS m - S6.dp S.D.μ t := by
  rw [Data.z0_zero_of_mem S.D H.hρ₁ H.hκ' ht (tau_nonneg (H := H) m) (tau_le_ramp (H := H) m), H.hτ]; rfl

theorem z0_cross {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    S.D.z0 (H.P.φ u).1 (H.P.φ u).2 0 = 0 := by
  simp only [S6.Prm.φ]
  rw [z0_eq (S6.Tc_mem _), ← H.P.cross hu, sub_self]

theorem cross_tau {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    S.D.dep (H.P.φ u).1 = S.D.lam * S.D.τ (H.P.φ u).2 := by
  rw [H.hτ]; exact H.P.cross hu

theorem base_mem {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    S.W (H.P.φ u).1 (H.P.φ u).2 + (S.D.dep (H.P.φ u).1 / S.D.lam) • S.v ∈
      {v | v ∈ unitCube q ∧ S.h (S.G v) ≤ 0} := by
  have := S.hWsbG _ (t_mem (H := H) u) _ ((norm_mc_le (H := H) hu).trans (by norm_num)) 0 le_rfl
  have hz := z0_cross (H := H) hu
  simp only [S6.Prm.φ] at hz this ⊢
  rwa [hz, zero_add] at this

/-- **On the strip, the box map is `G` at the shifted base.** -/
theorem Q_cross {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    S.D.Q (H.P.φ u).1 (H.P.φ u).2 0 = H.δ u := by
  have hz := z0_cross (H := H) hu
  set t := (H.P.φ u).1
  set m := (H.P.φ u).2
  have hm : ‖m‖ ≤ 1 := (norm_mc_le hu).trans (by norm_num)
  have hz' : (Fin.cons (S.D.z0 t m ‖(0 : Fin nN → ℝ)‖ / S.D.εc) ((S.D.ε₁ / S.D.εc) • 0) :
      Fin (nN + 1) → ℝ) = 0 := by
    rw [norm_zero, hz, zero_div, smul_zero]
    ext i; exact Fin.cases rfl (fun j => rfl) i
  by_cases hout : t ≤ S.D.μ ∨ 1 - S.D.μ ≤ t
  · have htI : t ∈ Icc S.tlo S.thi := t_mem (H := H) u
    rw [Data.Q_of_out S.hD htI hout hm (z := (0 : Fin nN → ℝ))
      (by rw [norm_zero]; norm_num), hz', Data.dispS_zero, add_zero, S.hGWs, norm_zero, hz,
      zero_add]
    rfl
  · push Not at hout
    have ht01 : t ∈ Icc (0 : ℝ) 1 := S6.Tc_mem _
    have hτ : S.D.lam * S.D.τ m = S.D.μ := by
      have := z0_eq (H := H) ht01 m
      rw [hz, S6.dp_mid hout.1.le hout.2.le] at this
      rw [H.hτ]; linarith
    have hDm : S.D.D m = 1 := H.hτD m (by
      by_contra h
      have h0 : S.D.τ m = 0 := le_antisymm (not_lt.1 h) (H.hτ0 m)
      rw [h0, mul_zero] at hτ; linarith [S.hD.hμ])
    rw [Data.Q_sat S.hD ⟨hout.1.le, hout.2.le⟩ hDm (z := (0 : Fin nN → ℝ))
      (by rw [norm_zero]; norm_num), hz', Data.dispS_zero, add_zero, S.hGWs, norm_zero, hz,
      zero_add]
    rfl

theorem box_mem {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    ((H.P.φ u).1, (H.P.φ u).2, (0 : Fin nN → ℝ)) ∈ Data.box S.tlo S.thi :=
  ⟨t_mem u, (norm_mc_le hu).trans (by norm_num), by simp⟩

/-- **On the strip, the new sheet is `G ∘ W`.** -/
theorem F'_cross {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    S.F' (S.Ψ ((H.P.φ u).1, (H.P.φ u).2, 0)) = H.δ u := by
  rw [F', glue_of_mem S.hΨΨinv (fun x hx => clX_of_mem hx) (by rw [S.hΨinvΨ]; exact box_mem hu),
    S.hΨinvΨ]
  exact Q_cross hu

/-! ### The conclusions -/

variable (H)

theorem isPL_δ : TauCeti.IsPiecewiseAffineOn H.δ (unitCube k) := by
  have hφ := H.P.isPL_φ
  have hW := H.hWpl.comp hφ (mapsTo_univ _ _)
  have hd : TauCeti.IsPiecewiseAffineOn (fun u => (S.D.dep (H.P.φ u).1 / S.D.lam) • S.v) univ :=
    (((S6.isPL_dp S.D.μ).comp (hφ.clm_comp (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)))
      (mapsTo_univ _ _)).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (S.D.lam⁻¹ • S.v))).congr fun u _ => by
        simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, div_eq_mul_inv, mul_smul]; rfl
  have h1 : TauCeti.IsPiecewiseAffineOn (fun u => S.W (H.P.φ u).1 (H.P.φ u).2 +
      (S.D.dep (H.P.φ u).1 / S.D.lam) • S.v) (unitCube k) :=
    ((hW.vadd hd).congr fun u _ => rfl).mono (subset_univ _)
  exact S.hGpl.comp h1 fun u hu => (base_mem hu).1

theorem injOn_δ : InjOn H.δ (unitCube k) := fun _ hu _ hu' heq =>
  H.hWsinj hu hu' (S.hGinj (base_mem hu) (base_mem hu') heq)

theorem image_δ_subset : H.δ '' unitCube k ⊆ S.F' '' S.bF ∩ S.G '' S.bG := by
  rintro _ ⟨u, hu, rfl⟩
  have hm := (norm_mc_le (H := H) hu).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hΨ := S.hΨbox _ (box_mem (H := H) hu)
  exact ⟨⟨_, ⟨interior_subset hΨ.1, hΨ.2.le⟩, F'_cross hu⟩, ⟨_, base_mem hu, rfl⟩⟩

theorem image_δ_neg : H.δ '' unitCube k ⊆ {z | S.h z < 0} := by
  rintro _ ⟨u, hu, rfl⟩
  exact H.hWneg _ (S6.Tc_mem _) _ ((norm_mc_le hu).trans (by norm_num))

theorem eventually_δ_wX : ∀ᶠ u in 𝓝 H.wX, H.δ u = H.AX u := by
  have hc : Continuous fun u : Fin k → ℝ => ‖S6.diagL (H.P.cX) (u - H.P.wX)‖ :=
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const)).norm
  have h0 : ‖S6.diagL (H.P.cX) (H.P.wX - H.P.wX)‖ < H.rX := by simp [H.hrX]
  filter_upwards [H.P.near_wX, (hc.tendsto _).eventually (Iio_mem_nhds h0)]
    with u ⟨hT, hm⟩ hsmall
  simp only [δ, S6.Prm.φ, hT, hm, Data.dep_eq_dp, S6.dp_zero S.hD.hμ.le, zero_div, zero_smul, add_zero]
  exact H.hGWX _ hsmall

theorem eventually_δ_wY : ∀ᶠ u in 𝓝 H.wY, H.δ u = H.AY u := by
  have hc : Continuous fun u : Fin k → ℝ => ‖S6.diagL (H.P.cY) (u - H.P.wY)‖ :=
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const)).norm
  have h0 : ‖S6.diagL (H.P.cY) (H.P.wY - H.P.wY)‖ < H.rY := by simp [H.hrY]
  filter_upwards [H.P.near_wY, (hc.tendsto _).eventually (Iio_mem_nhds h0)]
    with u ⟨hT, hm⟩ hsmall
  simp only [δ, S6.Prm.φ, hT, hm, Data.dep_eq_dp, S6.dp_one S.hD.hμ.le, zero_div, zero_smul, add_zero]
  exact H.hGWY _ hsmall

theorem δ_wX : H.δ H.wX = H.X := by
  rw [H.eventually_δ_wX.self_of_nhds]
  show H.X + _ = H.X
  simp [wX]

theorem δ_wY : H.δ H.wY = H.Y := by
  rw [H.eventually_δ_wY.self_of_nhds]
  show H.Y + _ = H.Y
  simp [wY]

/-- **The covering property for clause 5** (`hcover` of `Data.clause5`). -/
theorem hcover : ∀ w ∈ interior (unitCube k), ∃ x : X3, x.2.2 = 0 ∧ S.D.z0 x.1 x.2.1 0 = 0 ∧
    H.δ w = S.D.GWs x.1 x.2.1 0 ∧ ∀ᶠ x' in 𝓝 x, x' ∈ Data.box S.tlo S.thi ∧
      (x'.2.2 = 0 → S.D.z0 x'.1 x'.2.1 0 = 0 → S.D.GWs x'.1 x'.2.1 0 ∈ H.δ '' unitCube k) := by
  intro w hw
  have hw' := mem_interior_unitCube.1 hw
  have hwc : w ∈ unitCube k := interior_subset hw
  set t := (H.P.φ w).1 with ht_def
  set m := (H.P.φ w).2 with hm_def
  refine ⟨(t, m, 0), rfl, z0_cross hwc, by rw [S.hGWs, z0_cross hwc, zero_add]; rfl, ?_⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 := S6.Tc_mem _
  have hmn : ‖m‖ ≤ 1 / 2 := norm_mc_le hwc
  -- the open conditions at `(t, m, 0)`
  have E1 : ∀ᶠ x' in 𝓝 ((t, m, 0) : X3), x'.1 ∈ Ioo S.tlo S.thi :=
    (continuous_fst.tendsto _).eventually
      (Ioo_mem_nhds (S.htlo.trans_le ht01.1) (ht01.2.trans_lt S.hthi))
  have E2 : ∀ᶠ x' in 𝓝 ((t, m, 0) : X3), ‖x'.2.1‖ < 1 :=
    ((continuous_fst.comp continuous_snd).norm.tendsto ((t, m, 0) : X3)).eventually
      (Iio_mem_nhds (by show ‖m‖ < 1; linarith))
  have E3 : ∀ᶠ x' in 𝓝 ((t, m, 0) : X3), ‖x'.2.2‖ < 1 :=
    ((continuous_snd.comp continuous_snd).norm.tendsto ((t, m, 0) : X3)).eventually
      (Iio_mem_nhds (by show ‖(0 : Fin nN → ℝ)‖ < 1; simp))
  have hθ := H.P.th_mem_Ioo (hw' H.P.i₀).1 (hw' H.P.i₀).2
  have hyg := H.P.yc_gt hθ.1 hθ.2
  have hyl := H.P.yc_le (H.P.th (w H.P.i₀))
  have hb0 := H.P.hbw
  have E4 : ∀ᶠ x' in 𝓝 ((t, m, 0) : X3), x'.2.1 H.P.i₀ ∈ Ioo (-H.P.r) (H.P.a - H.P.bw) := by
    refine (((continuous_apply H.P.i₀).comp (continuous_fst.comp continuous_snd)).tendsto
      ((t, m, 0) : X3)).eventually (Ioo_mem_nhds ?_ ?_)
    · show -H.P.r < H.P.mc w H.P.i₀
      rw [H.P.mc_self]; linarith
    · show H.P.mc w H.P.i₀ < H.P.a - H.P.bw
      rw [H.P.mc_self]; linarith
  have E5 : ∀ᶠ x' in 𝓝 ((t, m, 0) : X3), ∀ j, j ≠ H.P.i₀ →
      |x'.2.1 j - H.P.m₀ j| < H.P.bw := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = H.P.i₀
    · exact Eventually.of_forall fun _ h => absurd hj h
    · refine (((((continuous_apply j).comp (continuous_fst.comp continuous_snd)).sub
        continuous_const).abs.tendsto ((t, m, 0) : X3)).eventually (Iio_mem_nhds ?_)).mono
        fun _ h _ => h
      show |H.P.mc w j - H.P.m₀ j| < H.P.bw
      rw [H.P.mc_ne hj, add_sub_cancel_left]; exact H.P.abs_bw_lt (hw' j).1 (hw' j).2
  filter_upwards [E1, E2, E3, E4, E5] with x' h1 h2 h3 h4 h5
  refine ⟨⟨Ioo_subset_Icc_self h1, h2.le, h3.le⟩, fun _ hc => ?_⟩
  have ht' : x'.1 ∈ Icc (0 : ℝ) 1 := by
    by_contra hn; exact Data.z0_ne_of_not_mem S.D S.hD.hμ.le H.hlam.le hn _ hc
  have hc0 := hc
  rw [z0_eq ht'] at hc
  obtain ⟨θ, hθ, hT, hy⟩ := H.P.cross_inv (fun j hj => (h5 j hj).le) h4.1.le h4.2.le
    (by linarith : S6.dp S.D.μ x'.1 = H.P.tauS x'.2.1)
  have ha1 := H.P.ha1
  let u' : Fin k → ℝ := fun j => if j = H.P.i₀ then (θ + H.P.a) / (1 + 2 * H.P.a)
    else ((x'.2.1 j - H.P.m₀ j) / H.P.bw + 1) / 2
  have hu'i : u' H.P.i₀ = (θ + H.P.a) / (1 + 2 * H.P.a) := by simp [u']
  have hu'j : ∀ j, j ≠ H.P.i₀ → u' j = ((x'.2.1 j - H.P.m₀ j) / H.P.bw + 1) / 2 :=
    fun j hj => by simp [u', hj]
  have hth : H.P.th (u' H.P.i₀) = θ := by
    rw [hu'i, S6.Prm.th, mul_div_cancel₀ _ ha1.ne']; ring
  have hq : ∀ j, j ≠ H.P.i₀ → -1 < (x'.2.1 j - H.P.m₀ j) / H.P.bw ∧
      (x'.2.1 j - H.P.m₀ j) / H.P.bw < 1 := fun j hj => by
    have := abs_lt.1 (h5 j hj)
    exact ⟨by rw [lt_div_iff₀ hb0]; linarith, (div_lt_one hb0).2 this.2⟩
  have hu' : u' ∈ unitCube k := by
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = H.P.i₀
    · subst hj; show 0 ≤ u' _; rw [hu'i]; exact div_nonneg (by linarith [hθ.1]) ha1.le
    · show 0 ≤ u' j; rw [hu'j j hj]; linarith [(hq j hj).1]
    · subst hj; show u' _ ≤ 1; rw [hu'i, div_le_one ha1]; linarith [hθ.2]
    · show u' j ≤ 1; rw [hu'j j hj]; linarith [(hq j hj).2]
  refine ⟨u', hu', ?_⟩
  rw [S.hGWs, hc0, zero_add]
  have hmc : H.P.mc u' = x'.2.1 := by
    funext j
    by_cases hj : j = H.P.i₀
    · subst hj; rw [H.P.mc_self, hth, hy]
    · rw [H.P.mc_ne hj, hu'j j hj]
      field_simp [hb0.ne']
      ring
  simp only [δ, S6.Prm.φ, hth, hT, hmc]

/-- `hcover` in the form of `Setup.clause5`: `G` at the shifted base. -/
theorem hcover' : ∀ w ∈ interior (unitCube k), ∃ x : X3, x.2.2 = 0 ∧ S.D.z0 x.1 x.2.1 0 = 0 ∧
    H.δ w = S.G (S.W x.1 x.2.1 + (S.D.dep x.1 / S.D.lam) • S.v) ∧ ∀ᶠ x' in 𝓝 x, x' ∈ Data.box S.tlo S.thi ∧
      (x'.2.2 = 0 → S.D.z0 x'.1 x'.2.1 0 = 0 →
        S.G (S.W x'.1 x'.2.1 + (S.D.dep x'.1 / S.D.lam) • S.v) ∈ H.δ '' unitCube k) := by
  intro w hw
  obtain ⟨x, h0, hz, hδ, hev⟩ := H.hcover w hw
  refine ⟨x, h0, hz, by rw [hδ, S.hGWs, hz, zero_add], hev.mono fun x' ⟨hb, h⟩ => ⟨hb, ?_⟩⟩
  intro h0' hz'
  have := h h0' hz'
  rwa [S.hGWs, hz', zero_add] at this

/-- **The new ball `δ`, bundled.** -/
theorem exists_delta :
    TauCeti.IsPiecewiseAffineOn H.δ (unitCube k) ∧ InjOn H.δ (unitCube k) ∧
    H.δ '' unitCube k ⊆ S.F' '' S.bF ∩ S.G '' S.bG ∧ H.δ '' unitCube k ⊆ {z | S.h z < 0} ∧
    H.wX ∈ interior (unitCube k) ∧ H.wY ∈ interior (unitCube k) ∧
    H.δ H.wX = H.X ∧ H.δ H.wY = H.Y ∧
    (∀ᶠ w in 𝓝 H.wX, H.δ w = H.AX w) ∧ (∀ᶠ w in 𝓝 H.wY, H.δ w = H.AY w) ∧
    H.AX.linear = H.LGX ∘ₗ (H.bX ∘ₗ S6.diagL (H.P.cX)) ∧
    H.AY.linear = H.LGY ∘ₗ (H.bY ∘ₗ S6.diagL (H.P.cY)) ∧
    (∀ w ∈ interior (unitCube k), ∃ x : X3, x.2.2 = 0 ∧ S.D.z0 x.1 x.2.1 0 = 0 ∧
      H.δ w = S.D.GWs x.1 x.2.1 0 ∧ ∀ᶠ x' in 𝓝 x, x' ∈ Data.box S.tlo S.thi ∧
        (x'.2.2 = 0 → S.D.z0 x'.1 x'.2.1 0 = 0 → S.D.GWs x'.1 x'.2.1 0 ∈ H.δ '' unitCube k)) :=
  ⟨H.isPL_δ, H.injOn_δ, H.image_δ_subset, H.image_δ_neg, H.P.wX_mem_interior,
    H.P.wY_mem_interior, H.δ_wX, H.δ_wY, H.eventually_δ_wX, H.eventually_δ_wY, rfl, rfl,
    H.hcover⟩

end S6Hyp

end Setup

end SBox

end AdmissiblePrescribable
