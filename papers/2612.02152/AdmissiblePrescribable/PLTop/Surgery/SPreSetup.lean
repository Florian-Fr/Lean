module

public import AdmissiblePrescribable.PLTop.Surgery.SPreGood
public import AdmissiblePrescribable.PLTop.Surgery.SSetup

@[expose] public section

/-!
# The instantiation, phase 2: the `Setup` (C1♭)

`Pre.setup P A hA : Setup`, for admissible late choices `A` (`hA : Params.Ok P A`): the box map
`P.data A` (`Good` by `Pre.good`), the `F`-box chart `P.ΨR A` (`P.Ψ ε₁` with the frame turn `R`)
with its PL inverse, the base `P.W ε₁`, and the chart facts.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} {P : Pre k nN q d p}

theorem invFun_eq_surjInv {α : Type*} [Nonempty α] {Φ : α → α} (hΦ : Function.Bijective Φ) :
    Function.invFun Φ = Function.surjInv hΦ.2 :=
  funext fun y => hΦ.1 (by rw [Function.invFun_eq (hΦ.2 y), Function.surjInv_eq hΦ.2 y])

theorem W_mem_tube {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) (t : ℝ) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, dist (P.W ε₁ t m) (apexPath P.vX P.cg P.vY s) ≤ P.rT := by
  refine ⟨P.sP t, sP_mem t, (P.hΨGdist ε₁ hε _ _ (smul_catV0_norm hε.1 hm)).trans ?_⟩
  have := P.hKG; have := P.hε₀
  nlinarith [mul_le_mul_of_nonneg_left hε.2 P.hKG0]

theorem Ws_mem_tube {A : Params k q d} (hA : Params.Ok P A) (t : ℝ) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) (ρ : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, dist (P.Ws A t m ρ) (apexPath P.vX P.cg P.vY s) ≤ P.rT := by
  have hε := hA.hε
  have hv := hA.hv
  have hRm : ‖A.R *ᵥ m‖ ≤ 1 := (hA.hR m).trans hm
  refine ⟨P.sP t, sP_mem t, ?_⟩
  have h1 := P.hΨGdist A.ε₁ hε (P.sP t) _ (smul_catV0_norm hε.1 hRm)
  change dist (P.W A.ε₁ t (A.R *ᵥ m)) _ ≤ _ at h1
  have hp0 := push_nonneg P A t m ρ
  have hp1 : P.push A t m ρ ≤ 1 := (push_le P A t m ρ).trans (by linarith [P.hT1])
  have hpv : ‖P.push A t m ρ • A.v‖ ≤ P.ε₀ := by
    rw [norm_smul, Real.norm_of_nonneg hp0]; nlinarith [norm_nonneg A.v]
  have h2 : dist (P.Ws A t m ρ) (P.W A.ε₁ t (A.R *ᵥ m)) ≤ P.ε₀ := by
    rw [Ws, dist_eq_norm, add_sub_cancel_left]; exact hpv
  have h3 := dist_triangle (P.Ws A t m ρ) (P.W A.ε₁ t (A.R *ᵥ m))
    (apexPath P.vX P.cg P.vY (P.sP t))
  have := P.hKG; have := P.hε₀
  nlinarith [mul_le_mul_of_nonneg_left hε.2 P.hKG0]

theorem sP_inj {t t' : ℝ} (ht : t ∈ Icc P.μ (1 - P.μ)) (ht' : t' ∈ Icc P.μ (1 - P.μ))
    (h : P.sP t = P.sP t') : t = t' := by
  have h1 := uP_eq_sP (P := P) (A := ⟨0, 0, 0, 1, 1, 1⟩) ht
  have h2 := uP_eq_sP (P := P) (A := ⟨0, 0, 0, 1, 1, 1⟩) ht'
  rw [← h1, ← h2] at h
  have h12 := P.one_sub_two_μ_pos
  change (t - P.μ) / (1 - 2 * P.μ) = (t' - P.μ) / (1 - 2 * P.μ) at h
  rw [div_left_inj₀ h12.ne'] at h
  linarith

variable (P)

/-- The box chart with the frame turn `R`. -/
def ΨR (A : Params k q d) (x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ)) : Fin p → ℝ :=
  P.Ψ A.ε₁ (x.1, A.R *ᵥ x.2.1, x.2.2)

/-- Its inverse. -/
def ΨRinv (A : Params k q d) (u : Fin p → ℝ) : ℝ × (Fin k → ℝ) × (Fin nN → ℝ) :=
  ((P.Ψinv A.ε₁ u).1, A.R⁻¹ *ᵥ (P.Ψinv A.ε₁ u).2.1, (P.Ψinv A.ε₁ u).2.2)

theorem isPL_turn (R : Matrix (Fin k) (Fin k) ℝ) (S' : Set (ℝ × (Fin k → ℝ) × (Fin nN → ℝ))) :
    TauCeti.IsPiecewiseAffineOn
      (fun x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ) => (x.1, R *ᵥ x.2.1, x.2.2)) S' :=
  SChart.isPL_of_linear _ (fun x y => by ext <;> simp [mulVec_add]) (fun a x => by
    ext <;> simp [mulVec_smul]) S'

theorem R_inv_mul {A : Params k q d} (hA : Params.Ok P A) (m : Fin k → ℝ) :
    A.R⁻¹ *ᵥ (A.R *ᵥ m) = m := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA.hRdet.ne'), one_mulVec]

theorem R_mul_inv {A : Params k q d} (hA : Params.Ok P A) (m : Fin k → ℝ) :
    A.R *ᵥ (A.R⁻¹ *ᵥ m) = m := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA.hRdet.ne'), one_mulVec]

theorem Ψ_Ψinv {A : Params k q d} (hA : Params.Ok P A) (u : Fin p → ℝ) :
    P.Ψ A.ε₁ (P.Ψinv A.ε₁ u) = u :=
  SChart.fbox_fboxInv P.hdetB (Function.rightInverse_invFun (P.hΦbij A.ε₁ hA.hε).2) hA.hε.1.ne' u

theorem Ψinv_Ψ {A : Params k q d} (hA : Params.Ok P A) (x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ)) :
    P.Ψinv A.ε₁ (P.Ψ A.ε₁ x) = x :=
  SChart.fboxInv_fbox P.hdetB (Function.leftInverse_invFun (P.hΦbij A.ε₁ hA.hε).1) hA.hε.1.ne' x

theorem push_div {A : Params k q d} (hA : Params.Ok P A) (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) :
    ((P.data A).z0 t m ρ + (P.data A).dep t) / (P.data A).lam = P.push A t m ρ := by
  rw [push_eq]
  have : A.lam ≠ 0 := by have := hA.hlam.1; positivity
  exact mul_div_cancel_left₀ _ this

/-- **The `Setup`.** -/
def setup (A : Params k q d) (hA : Params.Ok P A) : Setup k nN q d p where
  hp := P.hp
  hd := P.hd
  tlo := -P.T
  thi := 1 + P.T
  htlo := by linarith [P.hT]
  hthi := by linarith [P.hT]
  D := P.data A
  hD := P.good A hA
  h := P.h
  F := P.F
  G := P.G
  hhpl := P.hhpl
  hFpl := P.hFpl
  hFinj := P.hFinj
  hGpl := P.hGpl
  hGinj := P.hGinj
  Ψ := P.ΨR A
  Ψinv := P.ΨRinv A
  hΨΨinv := fun u => by
    simp only [ΨR, ΨRinv, P.R_mul_inv hA]
    exact P.Ψ_Ψinv hA u
  hΨinvΨ := fun x => by
    simp only [ΨR, ΨRinv, P.Ψinv_Ψ hA, P.R_inv_mul hA]
  hΨpl := (SChart.isPL_fbox _ _ (P.hΦpl A.ε₁ hA.hε) _).comp (isPL_turn A.R univ)
    (mapsTo_univ _ _)
  hΨinvpl := (isPL_turn A.R⁻¹ univ).comp
    (SChart.isPL_fboxInv _ _ (isCompact_unitCube p).isBounded (fun T hT => by
      rw [invFun_eq_surjInv (P.hΦbij A.ε₁ hA.hε)]
      exact Shear.isPL_surjInv (P.hΦpl A.ε₁ hA.hε) (P.hΦbij A.ε₁ hA.hε) (P.hΦdisp A.ε₁ hA.hε) hT) _)
    (mapsTo_univ _ _)
  hΨbox := fun x hx => P.hbox A.ε₁ hA.hε _ ⟨hx.1, (hA.hR _).trans hx.2.1, hx.2.2⟩
  hFψ := fun _ _ _ => rfl
  hα := fun _ _ => rfl
  W := fun t m => P.W A.ε₁ t (A.R *ᵥ m)
  π := P.π
  hGW := fun _ _ => rfl
  hsW := fun _ _ => rfl
  hWinj := by
    rintro ⟨t, m⟩ ⟨ht, hm⟩ ⟨t', m'⟩ ⟨ht', hm'⟩ h
    simp only [W] at h
    have h1 := P.hΨGinj A.ε₁ hA.hε h
    have hs : P.sP t = P.sP t' := by
      have := congrFun h1 (Shear.i₀ P.hnG)
      rwa [Shear.ι_i₀, Shear.ι_i₀] at this
    have hz : A.ε₁ • catV P.hkrG (A.R *ᵥ m) 0 = A.ε₁ • catV P.hkrG (A.R *ᵥ m') 0 := by
      ext j
      have := congrFun h1 ((blkEquiv P.hnG).symm (Sum.inl j))
      rwa [Shear.ι_inl, Shear.ι_inl] at this
    have hm'' := (catV_injective P.hkrG (smul_right_injective _ hA.hε.1.ne' hz)).1
    have hmm : m = m' := by rw [← P.R_inv_mul hA m, hm'', P.R_inv_mul hA]
    exact Prod.ext (sP_inj ht ht' hs) hmm
  hWbG := fun t _ m hm => by
    obtain ⟨hc, hneg⟩ := P.htube _ (W_mem_tube hA.hε t ((hA.hR m).trans hm))
    exact ⟨hc, hneg.le⟩
  v := A.v
  hGWs := fun t m ρ => by
    show P.G (P.Ws A t m ρ) = _
    rw [P.push_div hA, Ws]
  hsWs := fun t m ρ => by
    show P.π (P.Ws A t m ρ) = _
    rw [P.push_div hA, Ws]
  hWsbG := fun t _ m hm ρ _ => by
    rw [P.push_div hA]
    obtain ⟨hc, hneg⟩ := P.htube _ (Ws_mem_tube hA t hm ρ)
    exact ⟨hc, hneg.le⟩
  hchart_inj := fun t t' m m' ρ ρ' z z' _ _ hm hm' _ _ hz hz' h => by
    rw [P.push_div hA, P.push_div hA]
    exact P.hchart _ _ (Ws_mem_tube hA t hm ρ) (Ws_mem_tube hA t' hm' ρ') z z' hz hz' h
  hcollar := fun t _ m hm ρ _ z hz0 hz w hw hhw =>
    P.hcollar _ (Ws_mem_tube hA t hm ρ) z hz0 hz w hw hhw

end Pre

end SBox

end AdmissiblePrescribable
