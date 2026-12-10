module

public import AdmissiblePrescribable.PLTop.Surgery.Par.S6Delta
public import AdmissiblePrescribable.PLTop.Surgery.Par.S6Perturb
public import AdmissiblePrescribable.PLTop.Surgery.Par.IntOrPre
public import AdmissiblePrescribable.PLTop.Surgery.SPrePL
public import AdmissiblePrescribable.PLTop.Surgery.SAsmHyp

@[expose] public section

/-!
# The new ball `δ` for the instantiation: `S6Hyp` from `Pre`, and `late_delta`

For the late choices `A` (`Params`) the strip parameters are `S6.Prm.ofSingle i₀ … rτ … λ`.
The one non-formal field is `S6Hyp.hWsinj`: the shifted base `W + (dep/λ) • v` is injective
along the strip. On the strip `dep/λ = τ(m)`, so the base is `f₀ + τ(m) • v` with `f₀ = W ∘ φ`
injective; `S6.injOn_add_smul_of_cover` gives injectivity for small `v`, uniformly in `λ`
(compactness in `(λ, u)`). The local margin: on the legs `sP ≤ 1/4` (resp. `≥ 3/4`) `W` is
affine, `vX + 2 sP • (c_g − vX) + ε₁ βX m`, with an injective linear part (from `ΨG`
injective), and `τ` is Lipschitz; in the middle `τ(m) = μ/λ` is constant.
-/

noncomputable section

open Set Filter Topology Matrix

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

/-! ### Elementary facts -/

theorem apex_lo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a c b : E) {s : ℝ}
    (hs : s ≤ 1 / 2) : apexPath a c b s = a + (2 * s) • (c - a) := by
  rw [apexPath, S6.ite_t hs, AffineMap.lineMap_apply_module']; abel

theorem apex_hi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a c b : E) {s : ℝ}
    (hs : 1 / 2 < s) : apexPath a c b s = c + (2 * s - 1) • (b - c) := by
  rw [apexPath, S6.ite_f (not_le.2 hs), AffineMap.lineMap_apply_module']; abel

/-- `τfun` is Lipschitz with constant `c₂`. -/
theorem τfun_lip {k : ℕ} {μ' c₂ : ℝ} (hc : 0 ≤ c₂) (m₀ : Fin k → ℝ) (r : ℝ) (m m' : Fin k → ℝ) :
    |τfun μ' c₂ m₀ r m - τfun μ' c₂ m₀ r m'| ≤ c₂ * ‖m - m'‖ := by
  unfold τfun
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_norm_sub_norm_le (m' - m₀) (m - m₀)
  rw [show r - ‖m - m₀‖ - (r - ‖m' - m₀‖) = ‖m' - m₀‖ - ‖m - m₀‖ by ring,
    show m' - m₀ - (m - m₀) = -(m - m') by abel, norm_neg] at *
  exact this

theorem sP_cl (t : ℝ) : P.sP t = (S6.cl P.μ t - P.μ) / (1 - 2 * P.μ) := by
  have h12 := P.one_sub_two_μ_pos
  rcases le_total t P.μ with h | h
  · rw [P.sP_of_le h, S6.cl_of_le h, sub_self, zero_div]
  rcases le_total t (1 - P.μ) with h' | h'
  · rw [S6.cl_of_mem h h', sP, min_eq_right ((div_le_one h12).2 (by linarith)),
      max_eq_right (div_nonneg (by linarith) h12.le)]
  · rw [P.sP_of_ge h', S6.cl_of_ge P.μ_lt h', eq_div_iff h12.ne']; ring

theorem continuous_sP : Continuous P.sP := by
  unfold sP; fun_prop

/-- `W` determines `sP t` and `m`. -/
theorem W_inj {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t t' : ℝ} {m m' : Fin k → ℝ}
    (h : P.W ε₁ t m = P.W ε₁ t' m') : P.sP t = P.sP t' ∧ m = m' := by
  have h1 := P.hΨGinj ε₁ hε h
  have hs : P.sP t = P.sP t' := by
    have := congrFun h1 (Shear.i₀ P.hnG)
    rwa [Shear.ι_i₀, Shear.ι_i₀] at this
  have hz : ε₁ • catV P.hkrG m 0 = ε₁ • catV P.hkrG m' 0 := by
    ext j
    have := congrFun h1 ((blkEquiv P.hnG).symm (Sum.inl j))
    rwa [Shear.ι_inl, Shear.ι_inl] at this
  exact ⟨hs, (catV_injective P.hkrG (smul_right_injective _ hε.1.ne' hz)).1⟩

/-- The base on the `X`-side of the path. -/
theorem W_lo4 {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : P.sP t ≤ 1 / 4) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) :
    P.W ε₁ t m = P.vX + (2 * P.sP t) • (P.cg - P.vX) + ε₁ • (P.βX *ᵥ m) := by
  rw [W, P.hΨGlo ε₁ hε _ _ ht (smul_catV0_norm hε.1 hm), apex_lo _ _ _ (by linarith),
    catC_smul_catV0]

/-- The base on the `Y`-side of the path. -/
theorem W_hi4 {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : 3 / 4 ≤ P.sP t) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) :
    P.W ε₁ t m = P.cg + (2 * P.sP t - 1) • (P.vY - P.cg) + ε₁ • (P.βY *ᵥ m) := by
  rw [W, P.hΨGhi ε₁ hε _ _ ht (smul_catV0_norm hε.1 hm), apex_hi _ _ _ (by linarith),
    catC_smul_catV0]

/-- The linear part of the base on the `X`-side. -/
def LX : ℝ × (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ :=
  (LinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight (P.cg - P.vX) +
    (Matrix.toLin' P.βX).comp (LinearMap.snd ℝ ℝ (Fin k → ℝ))

def LY : ℝ × (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ :=
  (LinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight (P.vY - P.cg) +
    (Matrix.toLin' P.βY).comp (LinearMap.snd ℝ ℝ (Fin k → ℝ))

theorem LX_apply (x : ℝ × (Fin k → ℝ)) : P.LX x = x.1 • (P.cg - P.vX) + P.βX *ᵥ x.2 := by
  simp [LX, Matrix.toLin'_apply]

theorem LY_apply (x : ℝ × (Fin k → ℝ)) : P.LY x = x.1 • (P.vY - P.cg) + P.βY *ᵥ x.2 := by
  simp [LY, Matrix.toLin'_apply]

/-- A small test scale. -/
def εt : ℝ := min P.ε₀ 1

theorem εt_mem : P.εt ∈ Ioc 0 P.ε₀ := ⟨lt_min P.hε₀ one_pos, min_le_left _ _⟩

theorem εt_le_one : P.εt ≤ 1 := min_le_right _ _

theorem ι_eq_zero {s : ℝ} {z : Fin k → ℝ} {s' : ℝ}
    (h : Shear.ι P.hnG s (catV P.hkrG z 0) = Shear.ι P.hnG s' (catV P.hkrG 0 0)) :
    s = s' ∧ z = 0 := by
  constructor
  · have := congrFun h (Shear.i₀ P.hnG)
    rwa [Shear.ι_i₀, Shear.ι_i₀] at this
  · have hz : catV P.hkrG z 0 = catV P.hkrG 0 0 := by
      ext j
      have := congrFun h ((blkEquiv P.hnG).symm (Sum.inl j))
      rwa [Shear.ι_inl, Shear.ι_inl] at this
    exact (catV_injective P.hkrG hz).1

/-- The test point: `ΨG` at `(s, η y)`. -/
theorem test_scale (σ : ℝ) (y : Fin k → ℝ) :
    ∃ η > 0, |η * σ / 2| ≤ 1 / 4 ∧ ‖catV P.hkrG (η • y) 0‖ ≤ P.εt := by
  set η := P.εt / (2 * (|σ| + ‖y‖ + 1)) with hη
  have hε := P.εt_mem.1
  have hd : 0 < 2 * (|σ| + ‖y‖ + 1) := by positivity
  have hη0 : 0 < η := div_pos hε hd
  refine ⟨η, hη0, ?_, norm_catV_le P.hkrG ?_ (by simp; exact hε.le)⟩
  · rw [abs_div, abs_mul, abs_of_pos hη0, abs_two]
    have : η * |σ| ≤ P.εt / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ hd two_pos]
      nlinarith [abs_nonneg σ, norm_nonneg y]
    have := P.εt_le_one
    rw [div_le_iff₀ two_pos]; linarith
  · rw [norm_smul, Real.norm_of_nonneg hη0.le]
    have : η * ‖y‖ ≤ P.εt / 2 := by
      rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ hd two_pos]
      nlinarith [abs_nonneg σ, norm_nonneg y]
    linarith

theorem LX_injective : Function.Injective P.LX := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨σ, y⟩ h0
  rw [LX_apply] at h0
  obtain ⟨η, hη, hs, hz⟩ := P.test_scale σ y
  have hs' : η * σ / 2 ≤ 1 / 4 := (le_abs_self _).trans hs
  have e1 := P.hΨGlo P.εt P.εt_mem (η * σ / 2) _ hs' hz
  have e0 := P.hΨGlo P.εt P.εt_mem 0 (catV P.hkrG 0 0) (by norm_num) (norm_catV_le P.hkrG (by simp [P.εt_mem.1.le]) (by simp [P.εt_mem.1.le]))
  rw [apex_lo _ _ _ (by linarith), catC_mulVec_catV, mulVec_zero, add_zero, mulVec_smul] at e1
  rw [apexPath_zero, catC_mulVec_catV, mulVec_zero, mulVec_zero, add_zero, add_zero] at e0
  have heq : P.ΨG P.εt (Shear.ι P.hnG (η * σ / 2) (catV P.hkrG (η • y) 0)) =
      P.ΨG P.εt (Shear.ι P.hnG 0 (catV P.hkrG 0 0)) := by
    have hk : (2 * (η * σ / 2)) • (P.cg - P.vX) + η • (P.βX *ᵥ y) =
        η • (σ • (P.cg - P.vX) + P.βX *ᵥ y) := by
      rw [smul_add, smul_smul]; congr 2; ring
    rw [e1, e0, add_assoc, hk, h0, smul_zero, add_zero]
  obtain ⟨h1, h2⟩ := P.ι_eq_zero (P.hΨGinj _ P.εt_mem heq)
  have hσ : σ = 0 := by
    rcases mul_eq_zero.1 (show η * σ = 0 by linarith) with h | h
    · exact absurd h hη.ne'
    · exact h
  have hy : y = 0 := (smul_eq_zero.1 h2).resolve_left hη.ne'
  rw [hσ, hy]; rfl

theorem LY_injective : Function.Injective P.LY := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨σ, y⟩ h0
  rw [LY_apply] at h0
  obtain ⟨η, hη, hs, hz⟩ := P.test_scale σ y
  have hs' : 3 / 4 ≤ 1 + η * σ / 2 := by linarith [neg_abs_le (η * σ / 2)]
  have e1 := P.hΨGhi P.εt P.εt_mem (1 + η * σ / 2) _ hs' hz
  have e0 := P.hΨGhi P.εt P.εt_mem 1 (catV P.hkrG 0 0) (by norm_num) (norm_catV_le P.hkrG (by simp [P.εt_mem.1.le]) (by simp [P.εt_mem.1.le]))
  rw [apex_hi _ _ _ (by linarith), catC_mulVec_catV, mulVec_zero, add_zero, mulVec_smul] at e1
  rw [apexPath_one, catC_mulVec_catV, mulVec_zero, mulVec_zero, add_zero, add_zero] at e0
  have heq : P.ΨG P.εt (Shear.ι P.hnG (1 + η * σ / 2) (catV P.hkrG (η • y) 0)) =
      P.ΨG P.εt (Shear.ι P.hnG 1 (catV P.hkrG 0 0)) := by
    have hk : (2 * (1 + η * σ / 2) - 1) • (P.vY - P.cg) + η • (P.βY *ᵥ y) =
        (P.vY - P.cg) + η • (σ • (P.vY - P.cg) + P.βY *ᵥ y) := by
      rw [smul_add, smul_smul, show 2 * (1 + η * σ / 2) - 1 = 1 + η * σ by ring, add_smul,
        one_smul, add_assoc]
    rw [e1, e0, add_assoc, hk, h0, smul_zero, add_zero]
    abel
  obtain ⟨h1, h2⟩ := P.ι_eq_zero (P.hΨGinj _ P.εt_mem heq)
  have hσ : σ = 0 := by
    rcases mul_eq_zero.1 (show η * σ = 0 by linarith) with h | h
    · exact absurd h hη.ne'
    · exact h
  have hy : y = 0 := (smul_eq_zero.1 h2).resolve_left hη.ne'
  rw [hσ, hy]; rfl

/-! ### The strip for the collar factor `λ` -/

theorem S6.Prm.norm_mc_le' {μ : ℝ} (Q : S6.Prm k μ) {u : Fin k → ℝ} (hu : u ∈ unitCube k) :
    ‖Q.mc u‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  have hb := Q.hbw2
  have hcμ := Q.hcμ
  have hra := Q.hra
  have ha2 := Q.ha2
  have hb0 := Q.hbw
  by_cases hj : j = Q.i₀
  · subst hj
    rw [Q.mc_self]
    have hθ := Q.th_mem ⟨hu.1 Q.i₀, hu.2 Q.i₀⟩
    have h1 : -Q.r - Q.a ≤ Q.yc (Q.th (u Q.i₀)) := by
      rcases hθ.1.lt_or_eq with h | h
      · rcases hθ.2.lt_or_eq with h' | h'
        · exact (Q.yc_gt h h').le
        · rw [h', Q.yc_of_one_le (by linarith [Q.ha0])]; linarith
      · rw [← h, Q.yc_of_nonpos (by linarith [Q.ha0])]; linarith
    have h2 := Q.yc_le (Q.th (u Q.i₀))
    rw [abs_le]; constructor <;> linarith
  · have := Q.mc_dom hu j hj
    have h0 := Q.hm₀' hj
    have := abs_sub_abs_le_abs_sub (Q.mc u j) (Q.m₀ j)
    linarith

/-- The push profile, for `rτ`. -/
def τR (rτ : ℝ) : (Fin k → ℝ) → ℝ := τfun (P.T / 2) (P.T / rτ) (Pi.single P.i₀ (1 / 4)) rτ

/-- The strip parameters for `(rτ, λ)`. -/
def prm {rτ : ℝ} (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam) :
    S6.Prm k P.μ :=
  S6.Prm.ofSingle P.i₀ P.μ_pos P.μ_lt rτ hr0 hr lam hlam

/-- The explicit strip coordinates. -/
def thL (s : ℝ) : ℝ := -(1 / 4 : ℝ) + (1 + 2 * (1 / 4 : ℝ)) * s

def ycL (rτ lam θ : ℝ) : ℝ :=
  -rτ + (lam * (4 * P.μ / rτ))⁻¹ * S6.dp P.μ (S6.Tc θ) - max 0 (-θ) - max 0 (θ - 1)

def bwL (rτ lam : ℝ) : ℝ := (rτ - (lam * (4 * P.μ / rτ))⁻¹ * P.μ) / 2

def mcL (rτ lam : ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun j => if j = P.i₀ then 1 / 4 + P.ycL rτ lam (thL (u P.i₀)) else P.bwL rτ lam * (2 * u j - 1)

theorem prm_th {rτ : ℝ} (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam)
    (s : ℝ) : (P.prm hr0 hr hlam).th s = thL s := by
  simp [S6.Prm.th, S6.Prm.a, prm, S6.Prm.ofSingle, thL]

theorem prm_mc {rτ : ℝ} (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam)
    (u : Fin k → ℝ) : (P.prm hr0 hr hlam).mc u = P.mcL rτ lam u := by
  funext j
  by_cases hj : j = P.i₀
  · subst hj
    simp [S6.Prm.mc, S6.Prm.yc, S6.Prm.th, S6.Prm.a, prm, S6.Prm.ofSingle, mcL, ycL, thL]
  · rw [S6.Prm.mc_ne _ hj]
    simp [mcL, bwL, S6.Prm.bw, prm, S6.Prm.ofSingle, hj]

theorem prm_tauS {rτ : ℝ} (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam)
    (m : Fin k → ℝ) : lam * P.τR rτ m = (P.prm hr0 hr hlam).tauS m := by
  rw [τR, S6.τfun_mul (by linarith)]
  simp only [S6.Prm.tauS, prm, S6.Prm.ofSingle, Pre.μ]
  congr 1 <;> ring

theorem continuous_Tc : Continuous S6.Tc := by unfold S6.Tc; fun_prop

theorem continuousOn_mcL {rτ : ℝ} (hr0 : 0 < rτ) :
    ContinuousOn (fun x : ℝ × (Fin k → ℝ) => P.mcL rτ x.1 x.2) {x | 0 < x.1} := by
  refine continuousOn_pi.2 fun j => ?_
  have hTc := continuous_Tc
  have hdp : Continuous (S6.dp P.μ) := by unfold S6.dp; fun_prop
  have hc : 0 < 4 * P.μ / rτ := div_pos (by linarith [P.μ_pos]) hr0
  have hinv : ContinuousOn (fun x : ℝ × (Fin k → ℝ) => (x.1 * (4 * P.μ / rτ))⁻¹) {x | 0 < x.1} :=
    (continuous_fst.mul continuous_const).continuousOn.inv₀ fun x hx =>
      (mul_pos (show 0 < x.1 from hx) hc).ne'
  have hu : Continuous (fun x : ℝ × (Fin k → ℝ) => S6.Tc (thL (x.2 P.i₀))) := by
    unfold thL; fun_prop
  have hθ : Continuous (fun x : ℝ × (Fin k → ℝ) => thL (x.2 P.i₀)) := by
    unfold thL; fun_prop
  by_cases hj : j = P.i₀
  · subst hj
    simp only [mcL, ycL, ite_true]
    exact continuousOn_const.add (((continuousOn_const.add (hinv.mul
      (hdp.comp hu).continuousOn)).sub (continuous_const.max hθ.neg).continuousOn).sub
      (continuous_const.max (hθ.sub continuous_const)).continuousOn)
  · simp only [mcL, bwL, hj, ite_false]
    exact ((continuousOn_const.sub (hinv.mul continuousOn_const)).div_const 2).mul
      (((continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
        continuous_const).continuousOn)

/-! ### Uniform injectivity along the strip -/

theorem τR_lip {rτ : ℝ} (hr0 : 0 < rτ) (m m' : Fin k → ℝ) :
    |P.τR rτ m - P.τR rτ m'| ≤ P.T / rτ * ‖m - m'‖ :=
  τfun_lip (div_pos P.hT hr0).le _ _ m m'

/-- **The margin on a leg**: if the base is `b + c • w + ε₁ • (B (R m))` with `σ • w + B y`
injective, then `τ` changes at most like the base. -/
theorem side_bound {ε₁ rτ : ℝ} (hε : 0 < ε₁) (hr0 : 0 < rτ) {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.det ≠ 0) {L : ℝ × (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ} (hL : Function.Injective L)
    {w : Fin q → ℝ} {B : Matrix (Fin q) (Fin k) ℝ} (hLap : ∀ x, L x = x.1 • w + B *ᵥ x.2) :
    ∃ κ > 0, ∀ (b : Fin q → ℝ) (c c' : ℝ) (m m' : Fin k → ℝ),
      κ * |P.τR rτ m - P.τR rτ m'| ≤
        ‖(b + c • w + ε₁ • (B *ᵥ (R *ᵥ m))) - (b + c' • w + ε₁ • (B *ᵥ (R *ᵥ m')))‖ := by
  obtain ⟨KL, hKL⟩ := (LinearMap.injective_iff_antilipschitz L).1 hL
  have hRi : Function.Injective (Matrix.toLin' R) := by
    intro x y h
    have h' : R *ᵥ x = R *ᵥ y := by simpa [Matrix.toLin'_apply] using h
    have := congrArg (fun z => R⁻¹ *ᵥ z) h'
    simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hR)] using this
  obtain ⟨KR, hKR⟩ := (LinearMap.injective_iff_antilipschitz (Matrix.toLin' R)).1 hRi
  set C : ℝ := P.T / rτ * KR * KL with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (div_pos P.hT hr0).le KR.2) KL.2
  refine ⟨ε₁ / (C + 1), div_pos hε (by linarith), fun b c c' m m' => ?_⟩
  set Δf := (b + c • w + ε₁ • (B *ᵥ (R *ᵥ m))) - (b + c' • w + ε₁ • (B *ᵥ (R *ᵥ m')))
  have hΔ : Δf = L (c - c', ε₁ • (R *ᵥ (m - m'))) := by
    rw [hLap]
    simp only [Δf, mulVec_smul, mulVec_sub, smul_sub, sub_smul]
    abel
  have h1 : ‖(c - c', ε₁ • (R *ᵥ (m - m')))‖ ≤ KL * ‖Δf‖ := by
    rw [hΔ]; exact ZeroHomClass.bound_of_antilipschitz L hKL.2 _
  have h2 : ‖ε₁ • (R *ᵥ (m - m'))‖ ≤ ‖(c - c', ε₁ • (R *ᵥ (m - m')))‖ :=
    norm_snd_le (c - c', ε₁ • (R *ᵥ (m - m')))
  have h3 : ‖m - m'‖ ≤ KR * ‖R *ᵥ (m - m')‖ := by
    have := ZeroHomClass.bound_of_antilipschitz (Matrix.toLin' R) hKR.2 (m - m')
    simpa [Matrix.toLin'_apply] using this
  have h4 := P.τR_lip hr0 m m'
  rw [norm_smul, Real.norm_of_nonneg hε.le] at h2
  have hT : 0 ≤ P.T / rτ := (div_pos P.hT hr0).le
  have key : ε₁ * |P.τR rτ m - P.τR rτ m'| ≤ C * ‖Δf‖ := by
    calc ε₁ * |P.τR rτ m - P.τR rτ m'| ≤ ε₁ * (P.T / rτ * ‖m - m'‖) :=
          mul_le_mul_of_nonneg_left h4 hε.le
      _ ≤ ε₁ * (P.T / rτ * (KR * ‖R *ᵥ (m - m')‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hT) hε.le
      _ = P.T / rτ * KR * (ε₁ * ‖R *ᵥ (m - m')‖) := by ring
      _ ≤ P.T / rτ * KR * (KL * ‖Δf‖) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
      _ = C * ‖Δf‖ := by rw [hC]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg Δf]

theorem mcL_norm {rτ : ℝ} (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam)
    {u : Fin k → ℝ} (hu : u ∈ unitCube k) : ‖P.mcL rτ lam u‖ ≤ 1 / 2 := by
  rw [← P.prm_mc hr0 hr hlam]; exact S6.Prm.norm_mc_le' _ hu

theorem Rm_norm {R : Matrix (Fin k) (Fin k) ℝ} (hRn : ∀ m, ‖R *ᵥ m‖ ≤ ‖m‖) {rτ : ℝ}
    (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam) {u : Fin k → ℝ}
    (hu : u ∈ unitCube k) : ‖R *ᵥ P.mcL rτ lam u‖ ≤ 1 :=
  (hRn _).trans ((P.mcL_norm hr0 hr hlam hu).trans (by norm_num))

/-- On the middle of the strip, the push is `μ / λ`. -/
theorem τR_mid {rτ : ℝ} (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8) {lam : ℝ} (hlam : 1 / 2 < lam)
    {u : Fin k → ℝ} (hu : u ∈ unitCube k) (ht : S6.Tc (thL (u P.i₀)) ∈ Ioo P.μ (1 - P.μ)) :
    lam * P.τR rτ (P.mcL rτ lam u) = P.μ := by
  rw [P.prm_tauS hr0 hr hlam, ← P.prm_mc hr0 hr hlam, ← (P.prm hr0 hr hlam).cross hu,
    P.prm_th]
  exact S6.dp_mid ht.1.le ht.2.le

/-- **Uniform injectivity along the strip**, for small `v` and every `λ ∈ [3/4, 3/2]`. -/
theorem strip_inj {ε₁ rτ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) (hr0 : 0 < rτ) (hr : rτ ≤ 1 / 8)
    {R : Matrix (Fin k) (Fin k) ℝ} (hR : 0 < R.det) (hRn : ∀ m, ‖R *ᵥ m‖ ≤ ‖m‖) :
    ∃ s > 0, ∀ v : Fin q → ℝ, ‖v‖ < s → ∀ lam ∈ Icc (3 / 4 : ℝ) (3 / 2),
      ∀ u ∈ unitCube k, ∀ u' ∈ unitCube k,
      P.W ε₁ (S6.Tc (thL (u P.i₀))) (R *ᵥ P.mcL rτ lam u) + P.τR rτ (P.mcL rτ lam u) • v =
        P.W ε₁ (S6.Tc (thL (u' P.i₀))) (R *ᵥ P.mcL rτ lam u') +
          P.τR rτ (P.mcL rτ lam u') • v → u = u' := by
  set K : Set (ℝ × (Fin k → ℝ)) := Icc (3 / 4 : ℝ) (3 / 2) ×ˢ unitCube k with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_unitCube k)
  have hl : ∀ x ∈ K, 1 / 2 < x.1 := fun x hx => by linarith [hx.1.1]
  set f₀ : ℝ × (Fin k → ℝ) → Fin q → ℝ :=
    fun x => P.W ε₁ (S6.Tc (thL (x.2 P.i₀))) (R *ᵥ P.mcL rτ x.1 x.2) with hf₀
  set g : ℝ × (Fin k → ℝ) → ℝ := fun x => P.τR rτ (P.mcL rτ x.1 x.2) with hg
  have hmc : ContinuousOn (fun x : ℝ × (Fin k → ℝ) => P.mcL rτ x.1 x.2) K :=
    (P.continuousOn_mcL hr0).mono fun x hx => by
      show 0 < x.1; linarith [hl x hx]
  have hTu : Continuous (fun x : ℝ × (Fin k → ℝ) => S6.Tc (thL (x.2 P.i₀))) := by
    have := continuous_Tc; unfold thL; fun_prop
  have hW : Continuous (fun y : ℝ × (Fin k → ℝ) => P.W ε₁ y.1 y.2) :=
    continuousOn_univ.1 (P.isPL_W hε).continuousOn
  have hτc : Continuous (P.τR rτ) := continuousOn_univ.1 (isPL_τfun _ _ _ _).continuousOn
  have hf : ContinuousOn f₀ K :=
    hW.comp_continuousOn (hTu.continuousOn.prodMk
      ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hmc))
  have hgc : ContinuousOn g K := hτc.comp_continuousOn hmc
  -- fibrewise injectivity of `f₀`
  have hinj0 : ∀ x ∈ K, ∀ x' ∈ K, x.1 = x'.1 → f₀ x = f₀ x' → x = x' := by
    rintro ⟨lam, u⟩ hx ⟨lam', u'⟩ hx' (rfl : lam = lam') hff
    have hlam : 1 / 2 < lam := hl _ hx
    obtain ⟨hs, hRm⟩ := P.W_inj hε hff
    have hm : P.mcL rτ lam u = P.mcL rτ lam u' := by
      have := congrArg (fun z => R⁻¹ *ᵥ z) hRm
      simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hR.ne')] using this
    set Q := P.prm hr0 hr hlam
    rw [← P.prm_mc hr0 hr hlam, ← P.prm_mc hr0 hr hlam] at hm
    rw [← P.prm_th hr0 hr hlam, ← P.prm_th hr0 hr hlam, P.sP_cl, P.sP_cl] at hs
    have hcl : S6.cl P.μ (S6.Tc (Q.th (u Q.i₀))) = S6.cl P.μ (S6.Tc (Q.th (u' Q.i₀))) := by
      have h12 := P.one_sub_two_μ_pos
      exact sub_left_injective ((div_left_inj₀ h12.ne').1 hs)
    have hy : Q.yc (Q.th (u Q.i₀)) = Q.yc (Q.th (u' Q.i₀)) := by
      have := congr_fun hm Q.i₀
      rw [Q.mc_self, Q.mc_self] at this; linarith
    have hθ : Q.th (u Q.i₀) = Q.th (u' Q.i₀) := by
      rw [← Q.rc_cl (Q.th (u Q.i₀)), ← Q.rc_cl (Q.th (u' Q.i₀)), hcl, hy]
    have huu : u = u' := by
      funext j
      by_cases hj : j = Q.i₀
      · subst hj; exact Q.th_injective hθ
      · have := congr_fun hm j
        rw [Q.mc_ne hj, Q.mc_ne hj] at this
        have h2 : Q.bw * (u j - u' j) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h | h
        · linarith [Q.hbw]
        · linarith
    rw [huu]
  -- the cover
  set sf : ℝ × (Fin k → ℝ) → ℝ := fun x => P.sP (S6.Tc (thL (x.2 P.i₀))) with hsf
  have hsfc : Continuous sf := P.continuous_sP.comp hTu
  set O : Fin 3 → Set (ℝ × (Fin k → ℝ)) :=
    ![{x | sf x < 1 / 4}, {x | S6.Tc (thL (x.2 P.i₀)) ∈ Ioo P.μ (1 - P.μ)}, {x | 3 / 4 < sf x}]
    with hO
  have hOo : ∀ i, IsOpen (O i) := by
    intro i; fin_cases i
    · exact isOpen_lt hsfc continuous_const
    · exact isOpen_Ioo.preimage hTu
    · exact isOpen_lt continuous_const hsfc
  have hcov : K ⊆ ⋃ i, O i := by
    intro x _
    rw [mem_iUnion]
    by_cases h0 : sf x < 1 / 4
    · exact ⟨0, h0⟩
    by_cases h2 : 3 / 4 < sf x
    · exact ⟨2, h2⟩
    refine ⟨1, ?_⟩
    show S6.Tc (thL (x.2 P.i₀)) ∈ Ioo P.μ (1 - P.μ)
    push Not at h0 h2
    constructor
    · by_contra h; rw [hsf] at h0; simp only at h0
      rw [P.sP_of_le (not_lt.1 h)] at h0; linarith
    · by_contra h; rw [hsf] at h2; simp only at h2
      rw [P.sP_of_ge (not_lt.1 h)] at h2; linarith
  -- the margins
  obtain ⟨κ₀, hκ₀, hb₀⟩ := P.side_bound hε.1 hr0 hR.ne' P.LX_injective P.LX_apply
  obtain ⟨κ₂, hκ₂, hb₂⟩ := P.side_bound hε.1 hr0 hR.ne' P.LY_injective P.LY_apply
  have hloc : ∀ i, ∀ x ∈ K, x ∈ O i → ∀ x' ∈ K, x' ∈ O i → x.1 = x'.1 →
      min κ₀ κ₂ * |g x - g x'| ≤ ‖f₀ x - f₀ x'‖ := by
    intro i x hx hxi x' hx' hx'i hπ
    have hRm := P.Rm_norm hRn hr0 hr (hl x hx) hx.2
    have hRm' := P.Rm_norm hRn hr0 hr (hl x' hx') hx'.2
    fin_cases i
    · have h1 : sf x ≤ 1 / 4 := le_of_lt hxi
      have h2 : sf x' ≤ 1 / 4 := le_of_lt hx'i
      have := hb₀ P.vX (2 * sf x) (2 * sf x') (P.mcL rτ x.1 x.2) (P.mcL rτ x'.1 x'.2)
      simp only [hf₀, hg]
      rw [P.W_lo4 hε h1 hRm, P.W_lo4 hε h2 hRm']
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans this
    · have hgx : g x = g x' := by
        have e1 := P.τR_mid hr0 hr (hl x hx) hx.2 hxi
        have e2 := P.τR_mid hr0 hr (hl x' hx') hx'.2 hx'i
        have e2' : x.1 * P.τR rτ (P.mcL rτ x'.1 x'.2) = P.μ := by rw [hπ]; exact e2
        have hl0 : x.1 ≠ 0 := by linarith [hl x hx]
        simp only [hg]
        exact mul_left_cancel₀ hl0 (e1.trans e2'.symm)
      rw [hgx, sub_self, abs_zero, mul_zero]; exact norm_nonneg _
    · have h1 : 3 / 4 ≤ sf x := le_of_lt hxi
      have h2 : 3 / 4 ≤ sf x' := le_of_lt hx'i
      have := hb₂ P.cg (2 * sf x - 1) (2 * sf x' - 1) (P.mcL rτ x.1 x.2) (P.mcL rτ x'.1 x'.2)
      simp only [hf₀, hg]
      rw [P.W_hi4 hε h1 hRm, P.W_hi4 hε h2 hRm']
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans this
  obtain ⟨s, hs, hfin⟩ := S6.injOn_add_smul_of_cover hKc hf hgc continuous_fst hinj0 hOo hcov
    (lt_min hκ₀ hκ₂) hloc
  refine ⟨s, hs, fun v hv lam hlam u hu u' hu' heq => ?_⟩
  have := hfin v hv (lam, u) ⟨hlam, hu⟩ (lam, u') ⟨hlam, hu'⟩ rfl heq
  exact (Prod.ext_iff.1 this).2

/-! ### `S6Hyp` for the instantiation -/

theorem lam_gt {A : Params k q d} (hA : Params.Ok P A) : 1 / 2 < A.lam := by
  linarith [hA.hlam.1]

theorem norm_single_le (i : Fin k) : ‖(Pi.single i (1 / 4 : ℝ) : Fin k → ℝ)‖ ≤ 1 / 4 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]; norm_num

/-- **`S6Hyp` from `Pre`**, given the strip injectivity at `A` (`strip_inj`). -/
def s6hyp (A : Params k q d) (hA : Params.Ok P A)
    (hinj : ∀ u ∈ unitCube k, ∀ u' ∈ unitCube k,
      P.W A.ε₁ (S6.Tc (thL (u P.i₀))) (A.R *ᵥ P.mcL A.rτ A.lam u) +
          P.τR A.rτ (P.mcL A.rτ A.lam u) • A.v =
        P.W A.ε₁ (S6.Tc (thL (u' P.i₀))) (A.R *ᵥ P.mcL A.rτ A.lam u') +
          P.τR A.rτ (P.mcL A.rτ A.lam u') • A.v → u = u') :
    (P.setup (nN := nN) A hA).S6Hyp where
  P := P.prm hA.hr.1 hA.hr.2 (P.lam_gt hA)
  hlam := by show 0 < A.lam; linarith [hA.hlam.1]
  hτ m := P.prm_tauS hA.hr.1 hA.hr.2 (P.lam_gt hA) m
  hτ0 m := τfun_nonneg (by linarith [P.hT]) (div_pos P.hT hA.hr.1).le m
  hτD m h := D_of_tau_pos (by linarith [P.hT])
    (by linarith [norm_single_le (k := k) P.i₀, hA.hr.2]) h
  hρ₁ := by show (0 : ℝ) ≤ 1 / 8; norm_num
  hκ' := by show (0 : ℝ) ≤ 1 / 2; norm_num
  hramp m := by
    show τfun (P.T / 2) (P.T / A.rτ) (Pi.single P.i₀ (1 / 4)) A.rτ m ≤ 1 / 2 * (2 * (P.T / 2))
    have := τfun_le (μ' := P.T / 2) (c₂ := P.T / A.rτ) (m₀ := Pi.single P.i₀ (1 / 4))
      (r := A.rτ) m
    linarith
  hWsinj := by
    intro u hu u' hu' heq
    set Q := P.prm hA.hr.1 hA.hr.2 (P.lam_gt hA)
    have hl0 : A.lam ≠ 0 := by linarith [hA.hlam.1]
    have key : ∀ w ∈ unitCube k,
        P.W A.ε₁ (Q.φ w).1 (A.R *ᵥ (Q.φ w).2) + (S6.dp P.μ (Q.φ w).1 / A.lam) • A.v =
          P.W A.ε₁ (S6.Tc (thL (w P.i₀))) (A.R *ᵥ P.mcL A.rτ A.lam w) +
            P.τR A.rτ (P.mcL A.rτ A.lam w) • A.v := by
      intro w hw
      have hc := Q.cross hw
      rw [← P.prm_tauS hA.hr.1 hA.hr.2 (P.lam_gt hA), P.prm_mc] at hc
      have hφ : Q.φ w = (S6.Tc (thL (w P.i₀)), P.mcL A.rτ A.lam w) := by
        rw [S6.Prm.φ, P.prm_th, P.prm_mc]; rfl
      have hc' : S6.dp P.μ (Q.φ w).1 / A.lam = P.τR A.rτ (P.mcL A.rτ A.lam w) := by
        rw [hφ]
        change S6.dp P.μ (S6.Tc (thL (w P.i₀))) / A.lam = _
        rw [← P.prm_th hA.hr.1 hA.hr.2 (P.lam_gt hA)]
        change S6.dp P.μ (S6.Tc (Q.th (w Q.i₀))) / A.lam = _
        rw [hc, mul_div_cancel_left₀ _ hl0]
      rw [hc', hφ]
    have e : P.W A.ε₁ (Q.φ u).1 (A.R *ᵥ (Q.φ u).2) + (S6.dp P.μ (Q.φ u).1 / A.lam) • A.v =
        P.W A.ε₁ (Q.φ u').1 (A.R *ᵥ (Q.φ u').2) + (S6.dp P.μ (Q.φ u').1 / A.lam) • A.v := heq
    rw [key u hu, key u' hu'] at e
    exact hinj u hu u' hu' e
  hWpl := by
    have hL : TauCeti.IsPiecewiseAffineOn
        (fun y : ℝ × (Fin k → ℝ) => (y.1, A.R *ᵥ y.2)) univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        ((ContinuousLinearMap.id ℝ ℝ).prodMap
          (LinearMap.toContinuousLinearMap (Matrix.toLin' A.R))).toContinuousAffineMap univ
    exact (P.isPL_W hA.hε).comp hL (mapsTo_univ _ _)
  hWneg t ht m hm := by
    show P.h (P.G (P.W A.ε₁ t (A.R *ᵥ m) + (S6.dp P.μ t / A.lam) • A.v)) < 0
    have hε := hA.hε
    have hRm : ‖A.R *ᵥ m‖ ≤ 1 := (hA.hR m).trans hm
    refine (P.htube _ ⟨P.sP t, P.sP_mem t, ?_⟩).2
    have h1 := P.hΨGdist A.ε₁ hε (P.sP t) _ (smul_catV0_norm hε.1 hRm)
    change dist (P.W A.ε₁ t (A.R *ᵥ m)) _ ≤ _ at h1
    have hl : (3 / 4 : ℝ) ≤ A.lam := hA.hlam.1
    have hd0 : 0 ≤ S6.dp P.μ t := S6.dp_nonneg P.μ_pos.le ht
    have hd1 : S6.dp P.μ t ≤ P.μ := S6.dp_le t
    have hc0 : 0 ≤ S6.dp P.μ t / A.lam := div_nonneg hd0 (by linarith)
    have hc1 : S6.dp P.μ t / A.lam ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [P.μ_lt]
    have hpv : ‖(S6.dp P.μ t / A.lam) • A.v‖ ≤ P.ε₀ := by
      rw [norm_smul, Real.norm_of_nonneg hc0]
      nlinarith [norm_nonneg A.v, hA.hv]
    have h2 : dist (P.W A.ε₁ t (A.R *ᵥ m) + (S6.dp P.μ t / A.lam) • A.v)
        (P.W A.ε₁ t (A.R *ᵥ m)) ≤ P.ε₀ := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hpv
    have h3 := dist_triangle (P.W A.ε₁ t (A.R *ᵥ m) + (S6.dp P.μ t / A.lam) • A.v)
      (P.W A.ε₁ t (A.R *ᵥ m)) (apexPath P.vX P.cg P.vY (P.sP t))
    have := P.hKG; have := P.hε₀
    nlinarith [mul_le_mul_of_nonneg_left hε.2 P.hKG0]
  X := P.X
  Y := P.Y
  rX := 1
  rY := 1
  hrX := one_pos
  hrY := one_pos
  LGX := P.LGX
  LGY := P.LGY
  bX := Matrix.toLin' P.βX ∘ₗ (A.ε₁ • Matrix.toLin' A.R)
  bY := Matrix.toLin' P.βY ∘ₗ (A.ε₁ • Matrix.toLin' A.R)
  hGWX m hm := by
    show P.G (P.W A.ε₁ 0 (A.R *ᵥ m)) = _
    have hRm : ‖A.R *ᵥ m‖ ≤ 1 := (hA.hR m).trans hm.le
    rw [P.W_lo hA.hε (P.μ_pos.le) hRm, P.hGX _ (P.norm_εβ_lt hA.hε hRm).1]
    simp [Matrix.toLin'_apply]
  hGWY m hm := by
    show P.G (P.W A.ε₁ 1 (A.R *ᵥ m)) = _
    have hRm : ‖A.R *ᵥ m‖ ≤ 1 := (hA.hR m).trans hm.le
    rw [P.W_hi hA.hε (by linarith [P.μ_pos]) hRm, P.hGY _ (P.norm_εβ_lt hA.hε hRm).2]
    simp [Matrix.toLin'_apply]

/-! ### Clauses 2 and 4: `late_delta` -/

variable {P}

/-- **Clauses 2 and 4, and the covering property for clause 5** (`S6Hyp` from `Pre` and
`S6Hyp.exists_delta`; the orientations by `Pre.intOr_ends'` and `EndFrames.ofSmul`). -/
theorem late_delta {H : ConeHyp d p q k} (_hP : P.Fits H) {c' : Fin d → ℝ}
    {δ : ℝ} (_hc : P.ApexOK H c' δ) :
    P.Late c' (fun A hA => ∃ δ' : (Fin k → ℝ) → Fin d → ℝ,
      (TauCeti.IsPiecewiseAffineOn δ' (unitCube k) ∧ InjOn δ' (unitCube k) ∧
        δ' '' unitCube k ⊆ (P.setup A hA).F' '' (P.setup A hA).bF ∩
          (P.setup A hA).G '' (P.setup A hA).bG ∧
        δ' '' unitCube k ⊆ {z | P.h z < 0}) ∧
      (∃ (wX wY : Fin k → ℝ) (AX AY : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ)
          (αX αY : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ) (βX βY : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ),
        wX ∈ interior (unitCube k) ∧ wY ∈ interior (unitCube k) ∧ δ' wX = P.X ∧ δ' wY = P.Y ∧
        (∀ᶠ w in 𝓝 wX, δ' w = AX w) ∧ (∀ᶠ w in 𝓝 wY, δ' w = AY w) ∧
        AX.linear = P.LFX ∘ₗ αX ∧ AX.linear = P.LGX ∘ₗ βX ∧
        AY.linear = P.LFY ∘ₗ αY ∧ AY.linear = P.LGY ∘ₗ βY ∧
        intOr P.LFX P.LGX αX βX = intOr P.LFY P.LGY αY βY) ∧
      (∀ w ∈ interior (unitCube k), ∃ x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ), x.2.2 = 0 ∧
        (P.setup A hA).D.z0 x.1 x.2.1 0 = 0 ∧ δ' w = (P.setup A hA).D.GWs x.1 x.2.1 0 ∧
        ∀ᶠ x' in 𝓝 x, x' ∈ Data.box (P.setup A hA).tlo (P.setup A hA).thi ∧
          (x'.2.2 = 0 → (P.setup A hA).D.z0 x'.1 x'.2.1 0 = 0 →
            (P.setup A hA).D.GWs x'.1 x'.2.1 0 ∈ δ' '' unitCube k))) := by
  refine ⟨P.ε₀, P.hε₀, fun ε₁ hε₁ R rτ hRT => ?_⟩
  obtain ⟨s, hs, hst⟩ := P.strip_inj hε₁ hRT.1.1 hRT.1.2 hRT.2.1 hRT.2.2
  refine ⟨s, hs, fun A hA _ hAε hAR hAr hv _ => ?_⟩
  have hinj : ∀ u ∈ unitCube k, ∀ u' ∈ unitCube k,
      P.W A.ε₁ (S6.Tc (thL (u P.i₀))) (A.R *ᵥ P.mcL A.rτ A.lam u) +
          P.τR A.rτ (P.mcL A.rτ A.lam u) • A.v =
        P.W A.ε₁ (S6.Tc (thL (u' P.i₀))) (A.R *ᵥ P.mcL A.rτ A.lam u') +
          P.τR A.rτ (P.mcL A.rτ A.lam u') • A.v → u = u' := by
    rw [hAε, hAR, hAr]; exact hst A.v hv A.lam hA.hlam
  set H6 := P.s6hyp (nN := nN) A hA hinj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := H6.exists_delta
  have hε : 0 < A.ε₁ := hA.hε.1
  set Q := H6.P
  have hflip : S7.sg (LinearMap.det (Matrix.toLin' A.R ∘ₗ S6.diagL Q.cY)) =
      -S7.sg (LinearMap.det (Matrix.toLin' A.R ∘ₗ S6.diagL Q.cX)) := by
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_toLin', S6.det_diagL,
      S6.det_diagL, Q.prod_cY, mul_neg]
    simp [S7.sg, Left.sign_neg]
  set E := EndFrames.ofSmul (k := k) hε (Matrix.toLin' A.R ∘ₗ S6.diagL Q.cX)
    (Matrix.toLin' A.R ∘ₗ S6.diagL Q.cY) hflip
  refine ⟨H6.δ, ⟨h1, h2, h3, h4⟩, ⟨H6.wX, H6.wY, H6.AX, H6.AY,
    Matrix.toLin' P.αX ∘ₗ E.MX, Matrix.toLin' P.αY ∘ₗ E.MY,
    Matrix.toLin' P.βX ∘ₗ E.MX, Matrix.toLin' P.βY ∘ₗ E.MY,
    h5, h6, h7, h8, h9, h10, ?_, ?_, ?_, ?_, P.intOr_ends' E⟩, h13⟩
  · rw [h11]
    refine LinearMap.ext fun m => ?_
    simp [E, EndFrames.ofSmul, H6, s6hyp, Matrix.toLin'_apply]
    rw [← mulVec_mulVec, ← mulVec_mulVec, P.hαβX]
  · rw [h11]
    refine LinearMap.ext fun m => ?_
    simp [E, EndFrames.ofSmul, H6, s6hyp, Matrix.toLin'_apply]
  · rw [h12]
    refine LinearMap.ext fun m => ?_
    simp [E, EndFrames.ofSmul, H6, s6hyp, Matrix.toLin'_apply]
    rw [← mulVec_mulVec, ← mulVec_mulVec, P.hαβY]
  · rw [h12]
    refine LinearMap.ext fun m => ?_
    simp [E, EndFrames.ofSmul, H6, s6hyp, Matrix.toLin'_apply]

end Pre

end SBox

end AdmissiblePrescribable
