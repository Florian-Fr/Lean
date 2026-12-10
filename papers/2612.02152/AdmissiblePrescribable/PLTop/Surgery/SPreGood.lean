module

public import AdmissiblePrescribable.PLTop.Surgery.SPre

@[expose] public section

/-!
# The instantiation, phase 2: the leg formulas and `Good` (C1♭)

On the legs `t ≤ μ` and `t ≥ 1 − μ` everything is affine:
* `Ψ (t, m, z) = u_X + t e + ε₁ (α m + H z)` (`Ψ_lo`, `Ψ_hi`), `F ∘ Ψ` is `AF` of it;
* `W t m = v_X + ε₁ β_X m` (resp. `v_Y + ε₁ β_Y m`), `G ∘ W` is `AG` of it;
* the fibre displacement is `N₀`, resp. `N_end`, applied linearly.

`Pre.good`: the box map `Pre.data A` satisfies `SBox.Good` on the box `[−T, 1 + T]`.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

theorem μ_pos : 0 < P.μ := by unfold μ; linarith [P.hT]

theorem μ_lt : P.μ < 1 / 4 := by unfold μ; linarith [P.hT1]

theorem one_sub_two_μ_pos : 0 < 1 - 2 * P.μ := by have := P.μ_lt; linarith

theorem μ_le_T : P.μ ≤ P.T := by unfold μ; linarith [P.hT]

variable {P}

theorem smul_catV_norm {ε₁ : ℝ} (hε : 0 < ε₁) {m : Fin k → ℝ} {z : Fin nN → ℝ} (hm : ‖m‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) : ‖ε₁ • catV rfl m z‖ ≤ ε₁ := by
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_le_of_le_one_right hε.le (norm_catV_le rfl hm hz)

theorem catC_smul_catV {m' k r : ℕ} (B : Matrix (Fin m') (Fin k) ℝ) (R : Matrix (Fin m') (Fin r) ℝ)
    (ε₁ : ℝ) (m : Fin k → ℝ) (z : Fin r → ℝ) :
    catC rfl B R *ᵥ (ε₁ • catV rfl m z) = ε₁ • (B *ᵥ m + R *ᵥ z) := by
  rw [mulVec_smul, catC_mulVec_catV]

/-- The chart on the `X`-leg. -/
theorem Ψ_lo {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : t ≤ 1 / 4) (m : Fin k → ℝ)
    (z : Fin nN → ℝ) : P.Ψ ε₁ (t, m, z) = P.uX + ε₁ • (P.αX *ᵥ m + P.HX *ᵥ z) + t • P.e := by
  have hfix : P.Φ ε₁ (SChart.pack P.hp rfl ε₁ (t, m, z)) = SChart.pack P.hp rfl ε₁ (t, m, z) :=
    P.hΦlo ε₁ hε t _ ht
  rw [Ψ, B, SChart.fbox_of_fix hfix]
  show P.uX + catC rfl P.αX P.HX *ᵥ (ε₁ • catV rfl m z) + t • P.e = _
  rw [catC_smul_catV]

/-- The chart on the `Y`-leg. -/
theorem Ψ_hi {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : 3 / 4 ≤ t) {m : Fin k → ℝ}
    {z : Fin nN → ℝ} (hm : ‖m‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    P.Ψ ε₁ (t, m, z) = P.uX + ε₁ • (P.αY *ᵥ m + P.HY *ᵥ z) + t • P.e := by
  have htw : blk P.hp (catC rfl P.αX P.HX) (colOf P.e) *ᵥ P.Φ ε₁ (SChart.pack P.hp rfl ε₁ (t, m, z)) =
      catC rfl P.αY P.HY *ᵥ (ε₁ • catV rfl m z) + t • P.e :=
    P.hΦhi ε₁ hε t _ ht (smul_catV_norm hε.1 hm hz)
  rw [Ψ, B, SChart.fbox_of_twist htw]
  show P.uX + catC rfl P.αY P.HY *ᵥ (ε₁ • catV rfl m z) + t • P.e = _
  rw [catC_smul_catV]

/-- `F ∘ Ψ` on the `X`-leg. -/
theorem FΨ_lo {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : t ∈ Icc (-P.T) P.μ)
    {m : Fin k → ℝ} {z : Fin nN → ℝ} (hm : ‖m‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    P.F (P.Ψ ε₁ (t, m, z)) = P.X + t • P.LFX P.e + ε₁ • P.LFX (P.αX *ᵥ m + P.HX *ᵥ z) := by
  have ht4 : t ≤ 1 / 4 := ht.2.trans P.μ_lt.le
  have hv : ‖ε₁ • (P.αX *ᵥ m + P.HX *ᵥ z) + t • P.e‖ < P.ρF := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.1.le, Real.norm_eq_abs]
    have h1 : ε₁ * ‖P.αX *ᵥ m + P.HX *ᵥ z‖ ≤ P.ε₀ * P.Cα :=
      mul_le_mul hε.2 (P.hCα m z hm hz).1 (norm_nonneg _) P.hε₀.le
    have h2 : |t| * ‖P.e‖ ≤ P.T * ‖P.e‖ := by
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨ht.1, ?_⟩) (norm_nonneg _)
      linarith [ht.2, P.μ_le_T]
    linarith [P.hρF]
  rw [Ψ_lo hε ht4, add_assoc, P.hFX _ hv, map_add, map_smul, map_smul, add_comm (ε₁ • _),
    add_assoc]

/-- `F ∘ Ψ` on the `Y`-leg. -/
theorem FΨ_hi {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : t ∈ Icc (1 - P.μ) (1 + P.T))
    {m : Fin k → ℝ} {z : Fin nN → ℝ} (hm : ‖m‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    P.F (P.Ψ ε₁ (t, m, z)) = P.Y + (t - 1) • P.LFY P.e + ε₁ • P.LFY (P.αY *ᵥ m + P.HY *ᵥ z) := by
  have ht4 : 3 / 4 ≤ t := by linarith [ht.1, P.μ_lt]
  have e1 : P.uX + ε₁ • (P.αY *ᵥ m + P.HY *ᵥ z) + t • P.e =
      P.uX + P.e + ((t - 1) • P.e + ε₁ • (P.αY *ᵥ m + P.HY *ᵥ z)) := by module
  have hv : ‖(t - 1) • P.e + ε₁ • (P.αY *ᵥ m + P.HY *ᵥ z)‖ < P.ρF := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.1.le, Real.norm_eq_abs]
    have h1 : ε₁ * ‖P.αY *ᵥ m + P.HY *ᵥ z‖ ≤ P.ε₀ * P.Cα :=
      mul_le_mul hε.2 (P.hCα m z hm hz).2 (norm_nonneg _) P.hε₀.le
    have h2 : |t - 1| * ‖P.e‖ ≤ P.T * ‖P.e‖ := by
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
      · linarith [ht.1, P.μ_le_T]
      · linarith [ht.2]
    linarith [P.hρF]
  rw [Ψ_hi hε ht4 hm hz, e1, P.hFY _ hv, map_add, map_smul, map_smul, add_assoc]

theorem sP_of_le {t : ℝ} (ht : t ≤ P.μ) : P.sP t = 0 := by
  have : (t - P.μ) / (1 - 2 * P.μ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) P.one_sub_two_μ_pos.le
  rw [sP, max_eq_left ((min_le_right _ _).trans this)]

theorem sP_of_ge {t : ℝ} (ht : 1 - P.μ ≤ t) : P.sP t = 1 := by
  have h12 := P.one_sub_two_μ_pos
  have : 1 ≤ (t - P.μ) / (1 - 2 * P.μ) := by rw [le_div_iff₀ h12]; linarith
  rw [sP, min_eq_left this, max_eq_right zero_le_one]

theorem sP_mem (t : ℝ) : P.sP t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem smul_catV0_norm {ε₁ : ℝ} (hε : 0 < ε₁) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) :
    ‖ε₁ • catV P.hkrG m 0‖ ≤ ε₁ := by
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_le_of_le_one_right hε.le (norm_catV_le P.hkrG hm (by simp))

theorem catC_smul_catV0 {m' k r n : ℕ} (hkr : k + r = n) (B : Matrix (Fin m') (Fin k) ℝ)
    (R : Matrix (Fin m') (Fin r) ℝ) (ε₁ : ℝ) (m : Fin k → ℝ) :
    catC hkr B R *ᵥ (ε₁ • catV hkr m 0) = ε₁ • (B *ᵥ m) := by
  rw [mulVec_smul, catC_mulVec_catV, mulVec_zero, add_zero]

/-- The base on the `X`-leg. -/
theorem W_lo {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : t ≤ P.μ) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) : P.W ε₁ t m = P.vX + ε₁ • (P.βX *ᵥ m) := by
  rw [W, sP_of_le ht, P.hΨGlo ε₁ hε 0 _ (by norm_num) (smul_catV0_norm hε.1 hm), apexPath_zero,
    catC_smul_catV0]

/-- The base on the `Y`-leg. -/
theorem W_hi {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : 1 - P.μ ≤ t) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) : P.W ε₁ t m = P.vY + ε₁ • (P.βY *ᵥ m) := by
  rw [W, sP_of_ge ht, P.hΨGhi ε₁ hε 1 _ (by norm_num) (smul_catV0_norm hε.1 hm), apexPath_one,
    catC_smul_catV0]

theorem norm_εβ_lt {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) :
    ‖ε₁ • (P.βX *ᵥ m)‖ < P.σG ∧ ‖ε₁ • (P.βY *ᵥ m)‖ < P.σG := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.1.le]
  have h0 : 0 ≤ P.Cβ := (norm_nonneg _).trans (P.hCβ 0 (by simp)).1
  have hσ : P.ε₀ * P.Cβ < P.σG := by have := P.hσG; have := P.hε₀; nlinarith
  constructor
  · exact lt_of_le_of_lt (mul_le_mul hε.2 (P.hCβ m hm).1 (norm_nonneg _) P.hε₀.le) hσ
  · exact lt_of_le_of_lt (mul_le_mul hε.2 (P.hCβ m hm).2 (norm_nonneg _) P.hε₀.le) hσ

/-- `G ∘ W` on the `X`-leg. -/
theorem GW_lo {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : t ≤ P.μ) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) : P.G (P.W ε₁ t m) = P.X + ε₁ • P.LGX (P.βX *ᵥ m) := by
  rw [W_lo hε ht hm, P.hGX _ (norm_εβ_lt hε hm).1, map_smul]

/-- `G ∘ W` on the `Y`-leg. -/
theorem GW_hi {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : 1 - P.μ ≤ t) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) : P.G (P.W ε₁ t m) = P.Y + ε₁ • P.LGY (P.βY *ᵥ m) := by
  rw [W_hi hε ht hm, P.hGY _ (norm_εβ_lt hε hm).2, map_smul]

theorem ncol_cons {p r : ℕ} (s : ℝ) (e : Fin p → ℝ) (H : Matrix (Fin p) (Fin r) ℝ) (a : ℝ)
    (w : Fin r → ℝ) : ncol s e H *ᵥ (Fin.cons a w : Fin (r + 1) → ℝ) = (s * a) • e + H *ᵥ w := by
  rw [ncol_mulVec]; rfl

/-- The fibre displacement on the `X`-leg. -/
theorem disp_lo {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : t ≤ P.μ) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) (a : ℝ) (w : Fin nN → ℝ) :
    P.S.disp (P.π (P.W ε₁ t m)) (Fin.cons a w) = P.LFX ((-a) • P.e + P.HX *ᵥ w) := by
  rw [P.S.disp_of_le P.hab (fun i => by
    rw [π, W_lo hε ht hm]; exact P.hπX _ (norm_εβ_lt hε hm).1 i), P.hS0, ← mulVec_mulVec,
    ncol_cons, LinearMap.toMatrix'_mulVec, neg_one_mul]

/-- The fibre displacement on the `Y`-leg. -/
theorem disp_hi {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (ht : 1 - P.μ ≤ t) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) {a : ℝ} {w : Fin nN → ℝ} (ha : |a| ≤ 1) (hw : ‖w‖ ≤ 1) :
    P.S.disp (P.π (P.W ε₁ t m)) (Fin.cons a w) = P.LFY (a • P.e + P.HY *ᵥ w) := by
  have hz : ∀ i, |(Fin.cons a w : Fin (nN + 1) → ℝ) i| ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simp only [Fin.cons_succ]; rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm w j).trans hw
  rw [P.S.disp_of_ge P.hab (fun i => by
    rw [π, W_hi hε ht hm]; exact P.hπY _ (norm_εβ_lt hε hm).2 i) hz, P.hS1, ← mulVec_mulVec,
    ncol_cons, LinearMap.toMatrix'_mulVec, one_mul]

/-- The fibre displacement at any base point near `v_X`. -/
theorem disp_nearX {w' : Fin q → ℝ} (hw' : ‖w'‖ < P.σG) (a : ℝ) (w : Fin nN → ℝ) :
    P.S.disp (P.π (P.vX + w')) (Fin.cons a w) = P.LFX ((-a) • P.e + P.HX *ᵥ w) := by
  rw [π, P.S.disp_of_le P.hab (fun i => P.hπX _ hw' i), P.hS0, ← mulVec_mulVec,
    ncol_cons, LinearMap.toMatrix'_mulVec, neg_one_mul]

/-- The fibre displacement at any base point near `v_Y`. -/
theorem disp_nearY {w' : Fin q → ℝ} (hw' : ‖w'‖ < P.σG) {a : ℝ} {w : Fin nN → ℝ} (ha : |a| ≤ 1)
    (hw : ‖w‖ ≤ 1) : P.S.disp (P.π (P.vY + w')) (Fin.cons a w) = P.LFY (a • P.e + P.HY *ᵥ w) := by
  have hz : ∀ i, |(Fin.cons a w : Fin (nN + 1) → ℝ) i| ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simp only [Fin.cons_succ]; rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm w j).trans hw
  rw [π, P.S.disp_of_ge P.hab (fun i => P.hπY _ hw' i) hz, P.hS1, ← mulVec_mulVec,
    ncol_cons, LinearMap.toMatrix'_mulVec, one_mul]

variable (P) in
theorem push_nonneg (A : Params k q d) (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : 0 ≤ P.push A t m ρ :=
  le_max_left _ _

variable (P) in
theorem push_le (A : Params k q d) (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : P.push A t m ρ ≤ P.T / 2 := by
  have hτ : P.τP A m ≤ P.T / 2 := τfun_le m
  have h8 : 0 ≤ 8 * P.T * max 0 (ρ - 1 / 8) := mul_nonneg (by linarith [P.hT]) (le_max_left _ _)
  exact max_le (by linarith [P.hT]) ((min_le_left _ _).trans (by linarith))

theorem push_eq {A : Params k q d} (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) :
    (P.data A).z0 t m ρ + (P.data A).dep t = A.lam * P.push A t m ρ := by
  show -(P.data A).dep t + A.lam * P.push A t m ρ + (P.data A).dep t = A.lam * P.push A t m ρ
  ring

theorem norm_shift_lt {A : Params k q d} (hA : Params.Ok P A) {m' : Fin k → ℝ} (hm : ‖m'‖ ≤ 1)
    (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) :
    ‖A.ε₁ • (P.βX *ᵥ m') + P.push A t m ρ • A.v‖ < P.σG ∧
      ‖A.ε₁ • (P.βY *ᵥ m') + P.push A t m ρ • A.v‖ < P.σG := by
  set ε₁ := A.ε₁
  set v := A.v
  have hε := hA.hε
  have hv := hA.hv
  have hp0 := push_nonneg P A t m ρ
  have hp1 : P.push A t m ρ ≤ 1 := (push_le P A t m ρ).trans (by linarith [P.hT1])
  have hpv : ‖P.push A t m ρ • v‖ ≤ P.ε₀ := by
    rw [norm_smul, Real.norm_of_nonneg hp0]
    nlinarith [norm_nonneg v]
  have hb : ∀ B : Matrix (Fin q) (Fin k) ℝ, ‖B *ᵥ m'‖ ≤ P.Cβ → ‖ε₁ • (B *ᵥ m')‖ ≤ P.ε₀ * P.Cβ :=
    fun B hB => by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      exact mul_le_mul hε.2 hB (norm_nonneg _) P.hε₀.le
  have hσ := P.hσG
  constructor
  · refine (norm_add_le _ _).trans_lt ?_
    have := hb _ (P.hCβ m' hm).1; nlinarith
  · refine (norm_add_le _ _).trans_lt ?_
    have := hb _ (P.hCβ m' hm).2; nlinarith

/-- The chart on the core. -/
theorem Ψ_core {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) (t : ℝ) : P.Ψ ε₁ (t, 0, 0) = P.uX + t • P.e := by
  have hfix : P.Φ ε₁ (SChart.pack P.hp rfl ε₁ (t, 0, 0)) = SChart.pack P.hp rfl ε₁ (t, 0, 0) := by
    rw [SChart.pack_core]; exact P.hΦcore ε₁ hε t
  rw [Ψ, B, SChart.fbox_of_fix hfix]
  show P.uX + catC rfl P.αX P.HX *ᵥ (ε₁ • catV rfl 0 0) + t • P.e = _
  rw [catV_zero, smul_zero, mulVec_zero, add_zero]

/-- The base on the core. -/
theorem W_core {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) (t : ℝ) :
    P.W ε₁ t 0 = apexPath P.vX P.cg P.vY (P.sP t) := by
  rw [W, catV_zero, smul_zero, P.hΨGcore ε₁ hε]

theorem dep_lo {A : Params k q d} {t : ℝ} (ht : t ≤ P.μ) : (P.data A).dep t = t := by
  show min t (min P.μ (1 - t)) = t
  have := P.μ_lt
  rw [min_eq_left (le_min ht (by linarith))]

theorem dep_hi {A : Params k q d} {t : ℝ} (ht : 1 - P.μ ≤ t) : (P.data A).dep t = 1 - t := by
  show min t (min P.μ (1 - t)) = 1 - t
  have := P.μ_lt
  rw [min_eq_right (by linarith : 1 - t ≤ P.μ), min_eq_right (by linarith : 1 - t ≤ t)]

theorem dep_mid {A : Params k q d} {t : ℝ} (ht : t ∈ Icc P.μ (1 - P.μ)) :
    (P.data A).dep t = P.μ := by
  show min t (min P.μ (1 - t)) = P.μ
  rw [min_eq_left (by linarith [ht.2] : P.μ ≤ 1 - t), min_eq_right ht.1]

theorem uP_eq_sP {A : Params k q d} {t : ℝ} (ht : t ∈ Icc P.μ (1 - P.μ)) :
    (P.data A).uP t = P.sP t := by
  have h12 := P.one_sub_two_μ_pos
  have h0 : 0 ≤ (t - P.μ) / (1 - 2 * P.μ) := div_nonneg (by linarith [ht.1]) h12.le
  have h1 : (t - P.μ) / (1 - 2 * P.μ) ≤ 1 := by rw [div_le_one h12]; linarith [ht.2]
  show (t - P.μ) / (1 - 2 * P.μ) = _
  rw [sP, min_eq_right h1, max_eq_right h0]

theorem leg_cases {t : ℝ} (htI : t ∈ Icc (-P.T) (1 + P.T)) (ht : t ≤ P.μ ∨ 1 - P.μ ≤ t) :
    t ∈ Icc (-P.T) P.μ ∨ t ∈ Icc (1 - P.μ) (1 + P.T) :=
  ht.imp (fun h => ⟨htI.1, h⟩) (fun h => ⟨h, htI.2⟩)

theorem abs_dep_div_le {t : ℝ} (ht : t ∈ Icc (1 - P.μ) (1 + P.T)) :
    |-(1 - t) / P.εc| ≤ 1 := by
  rw [abs_div, abs_of_pos P.hεc, div_le_one P.hεc, abs_le]
  have := P.hTεc; have := P.μ_le_T; have := P.hT
  constructor <;> linarith [ht.1, ht.2]

theorem norm_scale_le {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {w : Fin nN → ℝ} (hw : ‖w‖ ≤ 1) :
    ‖(ε₁ / P.εc) • w‖ ≤ 1 := by
  have h0 : 0 ≤ ε₁ / P.εc := div_nonneg hε.1.le P.hεc.le
  have h1 : ε₁ / P.εc ≤ 1 := (div_le_one P.hεc).2 (hε.2.trans P.hε₀c)
  rw [norm_smul, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg w]

/-- **The box map satisfies `Good`.** -/
theorem good (A : Params k q d) (hA : Params.Ok P A) : Good (P.data A) (-P.T) (1 + P.T) := by
  set ε₁ := A.ε₁ with hε₁def
  set v := A.v with hvdef
  have hε := hA.hε
  have hv := hA.hv
  have hεc := P.hεc
  have hμ := P.μ_pos
  have hμ4 := P.μ_lt
  refine
    { hμ := hμ
      hμ4 := hμ4
      hκ := by show 0 < (1 - 2 * P.μ) / 3; linarith
      hκμ := le_rfl
      hcc := by show (0 : ℝ) ≤ 8 * P.T; linarith [P.hT]
      hεc := hεc
      hε₁ := hε.1.le
      hε₁c := hε.2.trans P.hε₀c
      hD01 := Dfun_mem
      hba := P.hba
      hba0 := P.hba0
      hbaN := P.hbaN
      hbb := P.hbb
      hbb0 := P.hbb0
      hbbN := P.hbbN
      hNa := P.hNa
      hNb := P.hNb
      hP0 := P.hPaB
      hPN := P.hPaN
      hαt := fun t ht => ?_
      hβt := fun t ht => ?_
      hαβ := fun t htI ht m hm => ?_
      hFψ0 := fun t m => rfl
      hFψlin := fun t htI ht m hm w hw => ?_
      hdispLin := fun t htI ht m hm w w' hw hw' hww' => ?_
      hshift0 := fun t m ρ h => ?_
      hlegS := fun t htI ht m hm ρ w hw => ?_ }
  · -- the polygon of `α`
    have hr := uP_eq_sP (A := A) ht
    show polygon P.Na P.ba P.Pa ((P.data A).uP t) = P.F (P.Ψ ε₁ (t, A.R *ᵥ 0, 0))
    rw [mulVec_zero]
    rw [P.hpolyA _ (by rw [hr]; exact sP_mem t), Ψ_core hε]
    congr 3
    have h12 := P.one_sub_two_μ_pos
    show P.T / 4 + (t - P.μ) / (1 - 2 * P.μ) * (1 - 2 * (P.T / 4)) = t
    rw [show P.T / 4 = P.μ from rfl, div_mul_cancel₀ _ h12.ne']
    ring
  · -- the polygon of `β̂`
    have hr := uP_eq_sP (A := A) ht
    show polygon P.Nb P.bb P.Pb ((P.data A).uP t) =
      P.G (P.W ε₁ t (A.R *ᵥ 0)) + P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ 0)))
        (Fin.cons (-(P.data A).dep t / P.εc) 0)
    rw [mulVec_zero, hr, P.hpolyB _ (sP_mem t), W_core hε, π, P.hπγ _ (sP_mem t), dep_mid ht]
    rfl
  · -- the legs: `α = β̂`
    replace hm := (hA.hR m).trans hm
    show P.F (P.Ψ ε₁ (t, A.R *ᵥ m, 0)) =
      P.G (P.W ε₁ t (A.R *ᵥ m)) + P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ m)))
        (Fin.cons (-(P.data A).dep t / P.εc) 0)
    rcases leg_cases htI ht with ht' | ht'
    · rw [FΨ_lo hε ht' hm (by simp), GW_lo hε ht'.2 hm, dep_lo ht'.2, disp_lo hε ht'.2 hm,
        mulVec_zero, add_zero, add_zero, map_smul, smul_smul, P.hαβX,
        show P.εc * -(-t / P.εc) = t by field_simp]
      abel
    · rw [FΨ_hi hε ht' hm (by simp), GW_hi hε ht'.1 hm, dep_hi ht'.1,
        disp_hi hε ht'.1 hm (abs_dep_div_le ht') (by simp),
        mulVec_zero, add_zero, add_zero, map_smul, smul_smul, P.hαβY,
        show P.εc * (-(1 - t) / P.εc) = t - 1 by field_simp; ring]
      abel
  · -- the legs: `F ∘ Ψ` is affine in the fibre directions
    replace hm := (hA.hR m).trans hm
    show P.F (P.Ψ ε₁ (t, A.R *ᵥ m, w)) = P.F (P.Ψ ε₁ (t, A.R *ᵥ m, 0)) +
      P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ m))) (Fin.cons 0 ((ε₁ / P.εc) • w))
    rcases leg_cases htI ht with ht' | ht'
    · rw [FΨ_lo hε ht' hm hw, FΨ_lo hε ht' hm (by simp), disp_lo hε ht'.2 hm, mulVec_zero,
        add_zero, neg_zero, zero_smul, zero_add, mulVec_smul, map_smul, smul_smul,
        mul_div_cancel₀ _ hεc.ne', map_add, smul_add]
      abel
    · rw [FΨ_hi hε ht' hm hw, FΨ_hi hε ht' hm (by simp),
        disp_hi hε ht'.1 hm (by simp) (norm_scale_le hε hw), mulVec_zero,
        add_zero, zero_smul, zero_add, mulVec_smul, map_smul, smul_smul,
        mul_div_cancel₀ _ hεc.ne', map_add, smul_add]
      abel
  · -- the legs: the chart is linear in the fibre directions
    replace hm := (hA.hR m).trans hm
    show P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ m))) (Fin.cons 0 (w + w')) =
      P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ m))) (Fin.cons 0 w) +
        P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ m))) (Fin.cons 0 w')
    rcases leg_cases htI ht with ht' | ht'
    · rw [disp_lo hε ht'.2 hm, disp_lo hε ht'.2 hm, disp_lo hε ht'.2 hm, ← smul_add, ← map_add]
      congr 2
      rw [mulVec_add]; simp
    · rw [disp_hi hε ht'.1 hm (by simp) hww', disp_hi hε ht'.1 hm (by simp) hw,
        disp_hi hε ht'.1 hm (by simp) hw', ← smul_add, ← map_add]
      congr 2
      rw [mulVec_add]; simp

  · -- the shift vanishes where the push does
    have hp : P.push A t m ρ = 0 := by
      have h1 := push_eq (P := P) (A := A) t m ρ
      have hl := hA.hlam.1
      have : A.lam * P.push A t m ρ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    show P.G (P.Ws A t m ρ) = P.G (P.W ε₁ t (A.R *ᵥ m)) ∧ P.π (P.Ws A t m ρ) = P.π (P.W ε₁ t (A.R *ᵥ m))
    simp only [Ws, hp, zero_smul, add_zero]
    exact ⟨rfl, rfl⟩
  · -- on the legs the shifted chart has the same linear frame
    replace hm := (hA.hR m).trans hm
    show P.εc • P.S.disp (P.π (P.Ws A t m ρ)) (Fin.cons 0 w) =
      P.εc • P.S.disp (P.π (P.W ε₁ t (A.R *ᵥ m))) (Fin.cons 0 w)
    rcases leg_cases htI ht with ht' | ht'
    · have h1 : P.Ws A t m ρ = P.vX + (ε₁ • (P.βX *ᵥ (A.R *ᵥ m)) + P.push A t m ρ • v) := by
        rw [Ws, W_lo hε ht'.2 hm, add_assoc]
      rw [h1, disp_nearX (norm_shift_lt hA hm t m ρ).1, W_lo hε ht'.2 hm,
        disp_nearX (norm_εβ_lt hε hm).1]
    · have h1 : P.Ws A t m ρ = P.vY + (ε₁ • (P.βY *ᵥ (A.R *ᵥ m)) + P.push A t m ρ • v) := by
        rw [Ws, W_hi hε ht'.1 hm, add_assoc]
      rw [h1, disp_nearY (norm_shift_lt hA hm t m ρ).2 (by simp) hw, W_hi hε ht'.1 hm,
        disp_nearY (norm_εβ_lt hε hm).2 (by simp) hw]

end Pre

end SBox

end AdmissiblePrescribable
