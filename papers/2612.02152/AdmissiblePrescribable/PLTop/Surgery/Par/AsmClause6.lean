module

public import AdmissiblePrescribable.PLTop.Surgery.SAsmHyp
public import AdmissiblePrescribable.PLTop.Surgery.SPreBd
public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause6Lin
public import AdmissiblePrescribable.PLTop.Surgery.Par.Slab

@[expose] public section

/-!
# Clause 6 for the assembly (C1♭, `late_clause6`)

The new sheet `F' = (P.setup A hA).F'` meets `Q` only in `{X, Y}`, under:
* (i) `Q ⊆ G(b_G)`;
* weak (a⁺): near `X` (and `Y`) `Q` lies in `X + V_X`, with the `G`-path direction
  `g_X = LGX (cg − vX) ∉ V_X`;
* the `G`-path misses `Q` off its ends;
* the slab condition: the box's slab direction `R m₀` is on the good side at both ends,
  `LGX (βX (R m₀)) + a • g_X ∉ V_X` for `a ≥ 0`. This is automatic for `k ≥ 2` and is the
  residual sign condition for `k = 1`.

*Proof.*
* Off the box, `F' = F`.
* On the box, a point of `Q` lies in `G(b_G)`. By `meet_iff` (`Par/S5Setup.lean`) it is a crossing
  point, and `Q = G(W + push • v)` there (`Q_of_cross`).
  * Push `0`: the point is on a leg end, and equals `F ∘ Ψ` (`Q_of_leg_push0`).
  * Otherwise `m` lies in the support of `τ`, and either:
    * near `X`: the point is `X + LGX (2s (cg − vX) + ε₁ βX (R m) + push v)`, which misses
      `X + V_X` (`C6.not_mem_of_good`);
    * near `Y`: the same;
    * in the middle: the point is within `KG ε₁ + push ‖v‖` of the `G`-path, which keeps a margin
      from `Q` (`C6.exists_far_margin`).
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- The base near `vX`. -/
theorem W_nearX {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (hs : P.sP t ≤ 1 / 4)
    {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) :
    P.W ε₁ t m = P.vX + ((2 * P.sP t) • (P.cg - P.vX) + ε₁ • (P.βX *ᵥ m)) := by
  have h2 : P.sP t ≤ 1 / 2 := by linarith
  rw [W, P.hΨGlo ε₁ hε _ _ hs (smul_catV0_norm hε.1 hm), catC_smul_catV0, apexPath]
  simp only [h2, ↓reduceIte]
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  abel

/-- The base near `vY`. -/
theorem W_nearY {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) {t : ℝ} (hs : 3 / 4 ≤ P.sP t)
    {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) :
    P.W ε₁ t m = P.vY + ((2 - 2 * P.sP t) • (P.cg - P.vY) + ε₁ • (P.βY *ᵥ m)) := by
  have h2 : ¬ P.sP t ≤ 1 / 2 := by linarith
  rw [W, P.hΨGhi ε₁ hε _ _ hs (smul_catV0_norm hε.1 hm), catC_smul_catV0, apexPath]
  simp only [h2, ↓reduceIte]
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have : (2 * P.sP t - 1) • (P.vY - P.cg) + P.cg =
      P.vY + (2 - 2 * P.sP t) • (P.cg - P.vY) := by
    rw [show (2 : ℝ) - 2 * P.sP t = -(2 * P.sP t - 1) + 1 by ring, add_smul, one_smul, neg_smul,
      ← smul_neg, neg_sub]
    abel
  rw [this]; abel

/-- The `B`-map at `X`: `m ↦ LGX (βX m)`. -/
def BX : (Fin k → ℝ) →ₗ[ℝ] Fin d → ℝ := P.LGX ∘ₗ Matrix.mulVecLin P.βX

/-- The `B`-map at `Y`. -/
def BY : (Fin k → ℝ) →ₗ[ℝ] Fin d → ℝ := P.LGY ∘ₗ Matrix.mulVecLin P.βY

/-- The push centre. -/
def m₀ : Fin k → ℝ := Pi.single P.i₀ (1 / 4)

/-- The `M`-frame `αX` is injective (the box frame `[αX | HX | e]` is invertible). -/
theorem αX_eq_zero {m : Fin k → ℝ} (h : P.αX *ᵥ m = 0) : m = 0 := by
  have h1 := eq_zero_of_det_blk_ne_zero P.hp P.hdetB (z := catV rfl m 0) (w := 0)
    (by rw [catC_mulVec_catV, h, mulVec_zero, mulVec_zero, add_zero, zero_add])
  exact (catV_injective rfl (h1.1.trans (catV_zero rfl).symm)).1

/-- **The slab part of `C6OK`, for `k ≥ 2`.** If `V_X` and `V_Y` meet the `F`-sheets' linear ranges
only in `0` (at the use site, `DisjLocal.VX_inf`), a slab matrix `R` exists. -/
theorem exists_slab_C6 (hk : 2 ≤ k) {VX VY : Submodule ℝ (Fin d → ℝ)}
    (hVXF : VX ⊓ LinearMap.range P.LFX = ⊥) (hVYF : VY ⊓ LinearMap.range P.LFY = ⊥) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ, 0 < R.det ∧ (∀ m, ‖R.mulVec m‖ ≤ ‖m‖) ∧
      (∀ a : ℝ, 0 ≤ a →
        P.LGX (P.βX.mulVec (R.mulVec (Pi.single P.i₀ (1 / 4)))) + a • P.LGX (P.cg - P.vX) ∉ VX) ∧
      (∀ a : ℝ, 0 ≤ a →
        P.LGY (P.βY.mulVec (R.mulVec (Pi.single P.i₀ (1 / 4)))) + a • P.LGY (P.cg - P.vY) ∉ VY) := by
  have hX : ∀ m, P.BX m ∈ VX → m = 0 := by
    intro m hm
    have h1 : P.BX m = P.LFX (P.αX *ᵥ m) := (P.hαβX m).symm
    have h2 : P.BX m ∈ VX ⊓ LinearMap.range P.LFX :=
      ⟨hm, h1 ▸ LinearMap.mem_range_self _ _⟩
    rw [hVXF, Submodule.mem_bot, h1] at h2
    exact P.αX_eq_zero (P.hLFXi (h2.trans (map_zero _).symm))
  have hY : ∀ m, P.BY m ∈ VY → m = 0 := by
    intro m hm
    have h1 : P.BY m = P.LFY (P.αY *ᵥ m) := (P.hαβY m).symm
    have h2 : P.BY m ∈ VY ⊓ LinearMap.range P.LFY :=
      ⟨hm, h1 ▸ LinearMap.mem_range_self _ _⟩
    rw [hVYF, Submodule.mem_bot, h1] at h2
    have h3 : P.αY *ᵥ m = 0 := P.hLFYi (h2.trans (map_zero _).symm)
    have h4 := eq_zero_of_det_blk_ne_zero P.hp (ne_of_gt P.hdetBY) (z := catV rfl m 0) (w := 0)
      (by rw [catC_mulVec_catV, h3, mulVec_zero, mulVec_zero, add_zero, zero_add])
    exact (catV_injective rfl (h4.1.trans (catV_zero rfl).symm)).1
  exact C6.exists_slab hk P.BX P.BY hX hY _ _ P.i₀

/-- A crossing point with positive push has `m` in the support of `τ`. -/
theorem norm_sub_m₀_lt {A : Params k q d} {t : ℝ} {m : Fin k → ℝ}
    (h : 0 < P.push A t m 0) : ‖m - P.m₀‖ < A.rτ := by
  have hτ : 0 < P.τP A m := by
    unfold push at h
    have h1 := lt_max_iff.1 h
    rcases h1 with h1 | h1
    · exact absurd h1 (lt_irrefl 0)
    · have h2 := (lt_min_iff.1 h1).1
      have : max (0 : ℝ) (0 - 1 / 8) = 0 := max_eq_left (by norm_num)
      rw [this, mul_zero, sub_zero] at h2
      exact h2
  exact τfun_pos (by linarith [P.hT]) hτ

/-- A crossing point with zero push is on a leg. -/
theorem leg_of_dep_zero {A : Params k q d} {t : ℝ} (h : (P.data A).dep t = 0) :
    t ≤ (P.data A).μ ∨ 1 - (P.data A).μ ≤ t := by
  have hμ : 0 < P.μ := P.μ_pos
  change min t (min P.μ (1 - t)) = 0 at h
  change t ≤ P.μ ∨ 1 - P.μ ≤ t
  by_contra hc
  simp only [not_or, not_le] at hc
  have : min t (min P.μ (1 - t)) = P.μ := by
    rw [min_eq_left (show P.μ ≤ 1 - t by linarith), min_eq_right hc.1.le]
  linarith

/-- **Clause 6, pointwise core**, for one admissible `A`, with explicit constants. -/
theorem clause6_core {A : Params k q d} (hA : Params.Ok P A) (hS5 : P.S5Any A hA)
    {Q : Set (Fin d → ℝ)} (hQsub : Q ⊆ P.G '' {v | v ∈ unitCube q ∧ P.h (P.G v) ≤ 0})
    (hFQ : P.F '' {u | u ∈ unitCube p ∧ P.h (P.F u) ≤ 0} ∩ Q ⊆ {P.X, P.Y})
    {ρ : ℝ} {VX VY : Submodule ℝ (Fin d → ℝ)}
    (hVX : ∀ z ∈ Q, dist z P.X < ρ → z - P.X ∈ VX)
    (hVY : ∀ z ∈ Q, dist z P.Y < ρ → z - P.Y ∈ VY)
    {CX CY : ℝ} (hCX0 : 0 ≤ CX) (hCY0 : 0 ≤ CY)
    (hCX : ∀ w, ‖P.LGX w‖ ≤ CX * ‖w‖) (hCY : ∀ w, ‖P.LGY w‖ ≤ CY * ‖w‖)
    {s₁ ηX ηY ηF : ℝ} (hs₁4 : s₁ ≤ 1 / 4)
    (hσX : 2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ < P.σG)
    (hσY : 2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ < P.σG)
    (hρX : CX * (2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖) < ρ)
    (hρY : CY * (2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖) < ρ)
    (hηX : ∀ (m : Fin k → ℝ) (w : Fin d → ℝ), dist m (A.R *ᵥ P.m₀) < ηX → ‖w‖ < ηX →
      ∀ a ∈ Icc (0 : ℝ) 1, a • P.LGX (P.cg - P.vX) + (1 - a) • P.BX m + w ∉ VX)
    (hηY : ∀ (m : Fin k → ℝ) (w : Fin d → ℝ), dist m (A.R *ᵥ P.m₀) < ηY → ‖w‖ < ηY →
      ∀ a ∈ Icc (0 : ℝ) 1, a • P.LGY (P.cg - P.vY) + (1 - a) • P.BY m + w ∉ VY)
    (hrX : A.rτ ≤ ηX) (hrY : A.rτ ≤ ηY)
    (hvX : P.T / 2 * (CX * ‖A.v‖) < ηX * A.ε₁) (hvY : P.T / 2 * (CY * ‖A.v‖) < ηY * A.ε₁)
    (hfar : ∀ w ∈ unitCube q, ∀ s ∈ Icc s₁ (1 - s₁),
      dist w (apexPath P.vX P.cg P.vY s) < ηF → P.G w ∉ Q)
    (hfarε : P.KG * A.ε₁ + P.T / 2 * ‖A.v‖ < ηF) :
    (P.setup A hA).F' '' (P.setup A hA).bF ∩ Q ⊆ {P.X, P.Y} := by
  obtain ⟨Lo, Ly, δ, hS⟩ := hS5
  have hε := hA.hε
  rintro w ⟨⟨u, hu, rfl⟩, hwQ⟩
  by_cases hbox : (P.setup A hA).Ψinv u ∈ Data.box (k := k) (nN := nN) (-P.T) (1 + P.T)
  · set x := (P.setup A hA).Ψinv u with hxdef
    have hF' : (P.setup A hA).F' u = (P.data A).Q x.1 x.2.1 x.2.2 :=
      glue_of_mem (B := Data.box (-P.T) (1 + P.T)) (P.setup A hA).hΨΨinv
        (fun _ hy => clX_of_mem hy) hbox
    rw [hF'] at hwQ ⊢
    obtain ⟨v, hv, hveq⟩ := hQsub hwQ
    obtain ⟨hz, hz0⟩ := (Setup.meet_iff hS hbox).1 ⟨v, hv, hveq⟩
    have hQx := Data.Q_of_cross (P.setup A hA).hD hS (P.setup A hA).chartHyp hbox hz hz0
    replace hz0 : (P.data A).z0 x.1 x.2.1 0 = 0 := hz0
    replace hQx : (P.data A).Q x.1 x.2.1 x.2.2 = P.G ((P.setup A hA).Ws x.1 x.2.1 0) := hQx
    have htI : x.1 ∈ Icc (-P.T) (1 + P.T) := hbox.1
    have hm : ‖x.2.1‖ ≤ 1 := hbox.2.1
    have hpush := P.push_eq (A := A) x.1 x.2.1 0
    rw [hz0, zero_add] at hpush
    have hpt : (P.setup A hA).Ws x.1 x.2.1 0 =
        P.W A.ε₁ x.1 (A.R *ᵥ x.2.1) + P.push A x.1 x.2.1 0 • A.v := by
      simp only [Setup.Ws]
      rw [show (P.setup A hA).D = P.data A from rfl, P.push_div hA]
      rfl
    rw [hpt] at hQx
    rcases (P.push_nonneg A x.1 x.2.1 0).eq_or_lt with h0 | hpos
    · -- zero push: a leg end, where `Q = F ∘ Ψ`
      rw [← h0, mul_zero] at hpush
      have hleg := P.leg_of_dep_zero hpush
      have hFψ := Q_of_leg_push0 (P.good A hA) htI hleg hm (z := x.2.2) hbox.2.2
        (by rw [hz, norm_zero, hz0, hpush, neg_zero])
      have hΨ := (P.setup A hA).hΨbox x hbox
      refine hFQ ⟨⟨(P.setup A hA).Ψ x, ⟨interior_subset hΨ.1, hΨ.2.le⟩, ?_⟩, hwQ⟩
      rw [hFψ]; rfl
    · exfalso
      have hm₀ := P.norm_sub_m₀_lt hpos
      have hRm : ‖A.R *ᵥ x.2.1‖ ≤ 1 := (hA.hR _).trans hm
      have hRd : dist (A.R *ᵥ x.2.1) (A.R *ᵥ P.m₀) < A.rτ := by
        rw [dist_eq_norm, ← mulVec_sub]
        exact (hA.hR _).trans_lt hm₀
      have hpush2 : P.push A x.1 x.2.1 0 ≤ P.T / 2 := P.push_le A x.1 x.2.1 0
      have hpv : ‖P.push A x.1 x.2.1 0 • A.v‖ ≤ P.T / 2 * ‖A.v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_right hpush2 (norm_nonneg _)
      have hβX := (P.hCβ _ hRm).1
      have hβY := (P.hCβ _ hRm).2
      have hε0 := hε.1
      have hs := sP_mem (P := P) x.1
      by_cases hsX : P.sP x.1 ≤ s₁
      · -- near `X`
        set wv := ((2 * P.sP x.1) • (P.cg - P.vX) + A.ε₁ • (P.βX *ᵥ (A.R *ᵥ x.2.1))) +
          P.push A x.1 x.2.1 0 • A.v with hwv
        have hwvn : ‖wv‖ ≤ 2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) hpv)
          · rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          · rw [norm_smul, Real.norm_of_nonneg hε0.le]
            exact mul_le_mul_of_nonneg_left hβX hε0.le
        have hG : P.G (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1) + P.push A x.1 x.2.1 0 • A.v) =
            P.X + P.LGX wv := by
          rw [P.W_nearX hε (hsX.trans hs₁4) hRm, add_assoc, P.hGX _ (hwvn.trans_lt hσX)]
        rw [hG] at hQx
        have hdist : dist ((P.data A).Q x.1 x.2.1 x.2.2) P.X < ρ := by
          rw [hQx, dist_eq_norm, add_sub_cancel_left]
          exact (hCX wv).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwvn hCX0) hρX)
        have hmem := hVX _ hwQ hdist
        rw [hQx, add_sub_cancel_left] at hmem
        have hsplit : P.LGX wv = (2 * P.sP x.1) • P.LGX (P.cg - P.vX) +
            A.ε₁ • P.BX (A.R *ᵥ x.2.1) + P.push A x.1 x.2.1 0 • P.LGX A.v := by
          simp only [hwv, map_add, map_smul, BX, LinearMap.comp_apply, Matrix.mulVecLin_apply]
        rw [hsplit] at hmem
        refine C6.not_mem_of_good P.BX hηX (by linarith [hs.1]) hε0 (hRd.trans_le hrX) ?_ hmem
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        calc P.push A x.1 x.2.1 0 * ‖P.LGX A.v‖ ≤ P.T / 2 * (CX * ‖A.v‖) :=
              mul_le_mul hpush2 (hCX _) (norm_nonneg _) (by linarith [P.hT])
          _ < ηX * A.ε₁ := hvX
      by_cases hsY : 1 - s₁ ≤ P.sP x.1
      · -- near `Y`
        set wv := ((2 - 2 * P.sP x.1) • (P.cg - P.vY) + A.ε₁ • (P.βY *ᵥ (A.R *ᵥ x.2.1))) +
          P.push A x.1 x.2.1 0 • A.v with hwv
        have hwvn : ‖wv‖ ≤ 2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) hpv)
          · rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          · rw [norm_smul, Real.norm_of_nonneg hε0.le]
            exact mul_le_mul_of_nonneg_left hβY hε0.le
        have hG : P.G (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1) + P.push A x.1 x.2.1 0 • A.v) =
            P.Y + P.LGY wv := by
          rw [P.W_nearY hε (by linarith) hRm, add_assoc, P.hGY _ (hwvn.trans_lt hσY)]
        rw [hG] at hQx
        have hdist : dist ((P.data A).Q x.1 x.2.1 x.2.2) P.Y < ρ := by
          rw [hQx, dist_eq_norm, add_sub_cancel_left]
          exact (hCY wv).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwvn hCY0) hρY)
        have hmem := hVY _ hwQ hdist
        rw [hQx, add_sub_cancel_left] at hmem
        have hsplit : P.LGY wv = (2 - 2 * P.sP x.1) • P.LGY (P.cg - P.vY) +
            A.ε₁ • P.BY (A.R *ᵥ x.2.1) + P.push A x.1 x.2.1 0 • P.LGY A.v := by
          simp only [hwv, map_add, map_smul, BY, LinearMap.comp_apply, Matrix.mulVecLin_apply]
        rw [hsplit] at hmem
        refine C6.not_mem_of_good P.BY hηY (by linarith [hs.2]) hε0 (hRd.trans_le hrY) ?_ hmem
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        calc P.push A x.1 x.2.1 0 * ‖P.LGY A.v‖ ≤ P.T / 2 * (CY * ‖A.v‖) :=
              mul_le_mul hpush2 (hCY _) (norm_nonneg _) (by linarith [P.hT])
          _ < ηY * A.ε₁ := hvY
      · -- the middle, far from `X` and `Y`
        simp only [not_le] at hsX hsY
        obtain ⟨hcube, -⟩ := P.htube _ (P.Ws_mem_tube hA x.1 hbox.2.1 0)
        refine hfar _ hcube (P.sP x.1) ⟨hsX.le, hsY.le⟩ ?_ (hQx ▸ hwQ)
        have hW : dist (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1)) (apexPath P.vX P.cg P.vY (P.sP x.1)) ≤
            P.KG * A.ε₁ := P.hΨGdist A.ε₁ hε _ _ (smul_catV0_norm hε0 hRm)
        calc dist (P.Ws A x.1 x.2.1 0) (apexPath P.vX P.cg P.vY (P.sP x.1))
            ≤ dist (P.Ws A x.1 x.2.1 0) (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1)) +
              dist (P.W A.ε₁ x.1 (A.R *ᵥ x.2.1)) (apexPath P.vX P.cg P.vY (P.sP x.1)) :=
              dist_triangle _ _ _
          _ ≤ P.T / 2 * ‖A.v‖ + P.KG * A.ε₁ := by
              refine add_le_add ?_ hW
              rw [Ws, dist_eq_norm, add_sub_cancel_left]; exact hpv
          _ < ηF := by linarith
  · have hF' : (P.setup A hA).F' u = P.F u :=
      glue_of_not_mem (B := Data.box (-P.T) (1 + P.T)) (fun y hy => P.hbd hA y hy) hbox
    rw [hF'] at hwQ ⊢
    exact hFQ ⟨⟨u, hu, rfl⟩, hwQ⟩

theorem mul_lt_of_lt_div_succ {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : x < y / (c + 1)) :
    c * x < y := by
  have h1 : 0 < c + 1 := by linarith
  rw [lt_div_iff₀ h1] at h
  nlinarith

/-- **Clause 6 for the assembly.** It holds under extra premises, which `Pre.C6OK` (from
`exists_pre_apex_c6`) supplies in the assembly:
* weak (a⁺): `hVX`, `hVY`, `hgX`, `hgY`;
* the `G`-path misses `Q` off its ends: `hP2`;
* `V_X ⊓ range LFX = ⊥` and `V_Y ⊓ range LFY = ⊥` (weak (a⁺)), from which the slab matrix `R`
  comes (`exists_slab_C6`, using `2 ≤ k`). -/
theorem late_clause6 {H : ConeHyp d p q k} {P : Pre k nN q d p} (hP : P.Fits H)
    {c' : Fin d → ℝ} {δ : ℝ} (_hc : P.ApexOK H c' δ)
    {VX VY : Submodule ℝ (Fin d → ℝ)}
    (hVX : ∀ z ∈ H.Q, dist z H.X < H.ρ → z - H.X ∈ VX)
    (hVY : ∀ z ∈ H.Q, dist z H.Y < H.ρ → z - H.Y ∈ VY)
    (hgX : P.LGX (P.cg - P.vX) ∉ VX) (hgY : P.LGY (P.cg - P.vY) ∉ VY)
    (hP2 : ∀ s ∈ Ioo (0 : ℝ) 1, P.G (apexPath P.vX P.cg P.vY s) ∉ H.Q)
    (hVXF : VX ⊓ LinearMap.range P.LFX = ⊥) (hVYF : VY ⊓ LinearMap.range P.LFY = ⊥) :
    P.LateR c' (fun A hA => P.S5Any A hA →
      (P.setup A hA).F' '' (P.setup A hA).bF ∩ H.Q ⊆ {P.X, P.Y}) := by
  obtain ⟨R, hRdet, hRc, hRX, hRY⟩ := P.exists_slab_C6 H.hk2 hVXF hVYF
  obtain ⟨ηX, hηX0, hηX⟩ := C6.exists_good_nhds P.BX hgX hRX
  obtain ⟨ηY, hηY0, hηY⟩ := C6.exists_good_nhds P.BY hgY hRY
  -- the transfers along `Fits`
  have hX : P.X = H.X := hP.X
  have hY : P.Y = H.Y := hP.Y
  have hQsub : H.Q ⊆ P.G '' {v | v ∈ unitCube q ∧ P.h (P.G v) ≤ 0} := by
    rw [hP.G, hP.h]; exact H.hQsub
  have hFQ : P.F '' {u | u ∈ unitCube p ∧ P.h (P.F u) ≤ 0} ∩ H.Q ⊆ {P.X, P.Y} := by
    rw [hP.F, hP.h, hX, hY]; exact H.hFQ
  have hVX' : ∀ z ∈ H.Q, dist z P.X < H.ρ → z - P.X ∈ VX := by rw [hX]; exact hVX
  have hVY' : ∀ z ∈ H.Q, dist z P.Y < H.ρ → z - P.Y ∈ VY := by rw [hY]; exact hVY
  -- operator bounds
  set CX := ‖LinearMap.toContinuousLinearMap P.LGX‖
  set CY := ‖LinearMap.toContinuousLinearMap P.LGY‖
  have hCX0 : 0 ≤ CX := norm_nonneg _
  have hCY0 : 0 ≤ CY := norm_nonneg _
  have hCX : ∀ w, ‖P.LGX w‖ ≤ CX * ‖w‖ := fun w =>
    (LinearMap.toContinuousLinearMap P.LGX).le_opNorm w
  have hCY : ∀ w, ‖P.LGY w‖ ≤ CY * ‖w‖ := fun w =>
    (LinearMap.toContinuousLinearMap P.LGY).le_opNorm w
  -- the target size `M` of the near-end vectors
  have hCβ0 : 0 ≤ P.Cβ := (norm_nonneg _).trans (P.hCβ 0 (by simp)).1
  have hσG0 : 0 < P.σG := by have := P.hσG; have := P.hε₀; nlinarith
  set M := min P.σG (H.ρ / (CX + CY + 1)) with hMdef
  have hM0 : 0 < M := lt_min hσG0 (div_pos H.hρ (by linarith))
  have hMσ : M ≤ P.σG := min_le_left _ _
  have hMρ : M * (CX + CY + 1) ≤ H.ρ := by
    have h1 : M ≤ H.ρ / (CX + CY + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h1
  -- the end region `s ≤ s₁`
  set N := ‖P.cg - P.vX‖ + ‖P.cg - P.vY‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  set s₁ := min (1 / 4) (M / (6 * (N + 1))) with hs₁def
  have hs₁0 : 0 < s₁ := lt_min (by norm_num) (div_pos hM0 (by positivity))
  have hs₁4 : s₁ ≤ 1 / 4 := min_le_left _ _
  have hs₁N : 2 * s₁ * N < M / 3 := by
    have h1 : s₁ ≤ M / (6 * (N + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hNX : ‖P.cg - P.vX‖ ≤ N := le_add_of_nonneg_right (norm_nonneg _)
  have hNY : ‖P.cg - P.vY‖ ≤ N := le_add_of_nonneg_left (norm_nonneg _)
  have hs₁X : 2 * s₁ * ‖P.cg - P.vX‖ < M / 3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hNX (by linarith)) hs₁N
  have hs₁Y : 2 * s₁ * ‖P.cg - P.vY‖ < M / 3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hNY (by linarith)) hs₁N
  -- the far margin
  obtain ⟨ηF, hηF0, hηF⟩ := C6.exists_far_margin (G := P.G) (D := unitCube q)
    (Γ := apexPath P.vX P.cg P.vY '' Icc s₁ (1 - s₁)) (isCompact_unitCube q).isClosed
    P.hGpl.continuousOn (isCompact_Icc.image (continuous_apexPath _ _ _)) H.hQc.isClosed
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact hP2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hfar : ∀ w ∈ unitCube q, ∀ s ∈ Icc s₁ (1 - s₁),
      dist w (apexPath P.vX P.cg P.vY s) < ηF → P.G w ∉ H.Q :=
    fun w hw s hs hd => hηF w hw _ ⟨s, hs, rfl⟩ hd
  -- `ε'`
  have hKG0 := P.hKG0
  set ε' := min P.ε₀ (min (M / (3 * (P.Cβ + 1))) (ηF / (2 * (P.KG + 1)))) with hε'def
  have hε'0 : 0 < ε' := lt_min P.hε₀ (lt_min (div_pos hM0 (by positivity))
    (div_pos hηF0 (by positivity)))
  refine ⟨ε', hε'0, fun ε₁ hε₁ => ?_⟩
  set rτ := min (1 / 8) (min ηX ηY) with hrτdef
  have hrτ0 : 0 < rτ := lt_min (by norm_num) (lt_min hηX0 hηY0)
  refine ⟨R, rτ, ⟨⟨hrτ0, min_le_left _ _⟩, hRdet, hRc⟩, ?_⟩
  have hε₁0 := hε₁.1
  have hε₁β : ε₁ * P.Cβ < M / 3 := by
    have h1 : ε₁ ≤ M / (3 * (P.Cβ + 1)) := hε₁.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hε₁K : P.KG * ε₁ < ηF / 2 := by
    have h1 : ε₁ ≤ ηF / (2 * (P.KG + 1)) :=
      hε₁.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- `s` for the shift `v`
  have hT2 : 0 ≤ P.T / 2 := by linarith [P.hT]
  set sv := min (min (M / 3 / (P.T / 2 + 1)) (ηF / 2 / (P.T / 2 + 1)))
    (min (ηX * ε₁ / (P.T / 2 * CX + 1)) (ηY * ε₁ / (P.T / 2 * CY + 1))) with hsvdef
  have hsv0 : 0 < sv := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (div_pos (mul_pos hηX0 hε₁0) (by positivity))
      (div_pos (mul_pos hηY0 hε₁0) (by positivity)))
  refine ⟨sv, hsv0, fun A hA hAc hAε hAR hAr hv _ hS5 => ?_⟩
  have hvn := norm_nonneg A.v
  have hv1 : P.T / 2 * ‖A.v‖ < M / 3 :=
    mul_lt_of_lt_div_succ hT2 hvn (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hv2 : P.T / 2 * ‖A.v‖ < ηF / 2 :=
    mul_lt_of_lt_div_succ hT2 hvn (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hv3 : P.T / 2 * CX * ‖A.v‖ < ηX * ε₁ :=
    mul_lt_of_lt_div_succ (mul_nonneg hT2 hCX0) hvn
      (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hv4 : P.T / 2 * CY * ‖A.v‖ < ηY * ε₁ :=
    mul_lt_of_lt_div_succ (mul_nonneg hT2 hCY0) hvn
      (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  subst hAε
  have hsumX : 2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ < M := by linarith
  have hsumY : 2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ < M := by linarith
  refine P.clause6_core hA hS5 hQsub hFQ hVX' hVY' hCX0 hCY0 hCX hCY hs₁4
    (hsumX.trans_le hMσ) (hsumY.trans_le hMσ) ?_ ?_ (by rw [hAR]; exact hηX)
    (by rw [hAR]; exact hηY) (by rw [hAr]; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [hAr]; exact (min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    (by linarith) hfar
    (by linarith)
  · have hs0 : 0 ≤ 2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ := by positivity
    calc CX * (2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖)
        ≤ (CX + CY + 1) * (2 * s₁ * ‖P.cg - P.vX‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hs0
      _ < (CX + CY + 1) * M := mul_lt_mul_of_pos_left hsumX (by linarith)
      _ ≤ H.ρ := by linarith
  · have hs0 : 0 ≤ 2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖ := by positivity
    calc CY * (2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖)
        ≤ (CX + CY + 1) * (2 * s₁ * ‖P.cg - P.vY‖ + A.ε₁ * P.Cβ + P.T / 2 * ‖A.v‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hs0
      _ < (CX + CY + 1) * M := mul_lt_mul_of_pos_left hsumY (by linarith)
      _ ≤ H.ρ := by linarith

end Pre

end SBox

end AdmissiblePrescribable
