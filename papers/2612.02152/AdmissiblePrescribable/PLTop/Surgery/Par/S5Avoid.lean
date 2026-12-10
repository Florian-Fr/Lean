module

public import AdmissiblePrescribable.PLTop.Surgery.SGlue

@[expose] public section

/-!
# Where the surgery box map meets `G`, and clause 5 (C1♭)

Everything here is stated against the abstract box map `SBox.Data` with `Good`, plus the
hypotheses that the instantiation (`SBox.Setup`) provides, and the extra hypotheses `Data.Avoid`
(scales, and the cone at distance `δ` from `G(b_G)`).

* `Data.chart_or_far`: every box point is in chart form `GW + disp (z₀/εc, (ε₁/εc) z)` (legs, and
  the saturated middle `D m = 1`, `‖z‖ ≤ 1/4`), or it is in the middle with no collar and off the
  crossing set.
* `Data.meet_iff`: on the box, `Q` meets `G(b_G)` exactly on the crossing set
  `{z = 0, z₀(t, m, 0) = 0}`, and there `Q = G ∘ W` (`Data.Q_of_cross`).
* `Data.body_off_G`: the body misses `G(b_G)`; `Data.sat_meet`: on the saturated part, `Q` meets
  `G(b_G)` exactly on the crossing set.
* `clause5_of_local`: clause 5 from compactness, given that `δ` covers the crossing set near each
  interior point (proved for the strip `δ` in `Par/S6Delta.lean`); `Data.clause5` specialises it
  to the glued sheet.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace SBox

theorem cons_eq_zero_iff {n : ℕ} {a : ℝ} {w : Fin n → ℝ} :
    (Fin.cons a w : Fin (n + 1) → ℝ) = 0 ↔ a = 0 ∧ w = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congr_fun h 0, funext fun i => by simpa using congr_fun h i.succ⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    exact Fin.cases rfl (fun j => rfl) i

namespace Data

variable {k nN d q : ℕ} {D : Data k nN d}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

theorem dep_of_mid {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ)) : D.dep t = D.μ := by
  rw [dep, min_eq_left (by linarith [ht.2] : D.μ ≤ 1 - t), min_eq_right ht.1]

/-- **The chart form meets `G(b_G)` only at zero fibre coordinate.** -/
theorem chart_meet_iff {G : (Fin q → ℝ) → Fin d → ℝ} {bG : Set (Fin q → ℝ)} {t : ℝ}
    {m : Fin k → ℝ} {ρ : ℝ} {w : Fin q → ℝ} (hGW : D.GWs t m ρ = G w) (hw : w ∈ bG)
    (hcollar : ∀ z : Fin (nN + 1) → ℝ, z ≠ 0 → (∀ i, |z i| ≤ 1) → ∀ v ∈ bG,
      G v ≠ D.GWs t m ρ + D.dispS t m ρ z)
    (hεc : 0 < D.εc) (hε₁ : 0 < D.ε₁) (hε₁c : D.ε₁ ≤ D.εc) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1)
    {a : ℝ} (ha : |a| ≤ D.εc) :
    (∃ v ∈ bG, G v = D.GWs t m ρ + D.dispS t m ρ (Fin.cons (a / D.εc) ((D.ε₁ / D.εc) • z))) ↔
      z = 0 ∧ a = 0 := by
  constructor
  · rintro ⟨v, hv, hveq⟩
    by_contra hne
    refine hcollar _ ?_ ?_ v hv hveq
    · rw [Ne, cons_eq_zero_iff, not_and_or]
      rcases not_and_or.1 hne with h | h
      · exact Or.inr (smul_ne_zero (div_pos hε₁ hεc).ne' h)
      · exact Or.inl (div_ne_zero h hεc.ne')
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, abs_div, abs_of_pos hεc]
        exact (div_le_one hεc).2 ha
      · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (div_pos hε₁ hεc)]
        have hzj : |z j| ≤ 1 := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm z j).trans hz
        calc D.ε₁ / D.εc * |z j| ≤ 1 * 1 :=
              mul_le_mul ((div_le_one hεc).2 hε₁c) hzj (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
  · rintro ⟨rfl, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [zero_div, smul_zero, cons_eq_zero_iff.2 ⟨rfl, rfl⟩, dispS_zero, add_zero, hGW]

/-- The avoidance hypotheses, besides `Good` and the chart facts of `Setup`.
* `ε₁ > 0` (`Good` has `εc > 0`, `ε₁ ≤ εc`), and `|z₀| ≤ εc` on the box;
* the push `τ` lives where `D = 1`, and the collar is off for `‖z‖ ≥ 1/4`;
* the cone `coneSet` is at distance `≥ δ` from `G(b_G)`, and the `M`-offsets and the transverse
  part are small: `3 Lo + Ly < δ`. -/
structure Avoid (D : Data k nN d) (tlo thi : ℝ) (G : (Fin q → ℝ) → Fin d → ℝ)
    (bG : Set (Fin q → ℝ)) (Lo Ly δ : ℝ) : Prop where
  hε₁ : 0 < D.ε₁
  hz0 : ∀ x ∈ box (k := k) (nN := nN) tlo thi, |D.z0 x.1 x.2.1 ‖x.2.2‖| ≤ D.εc
  hτD : ∀ m, 0 < D.τ m → D.D m = 1
  hτcc : ∀ m, D.τ m ≤ D.cc * max 0 (1 / 4 - D.ρ₁)
  hlam0 : 0 ≤ D.lam
  /-- needed so that `τ ≤ μ/2` keeps the collar strictly below the crossing (`z₀ < 0`) -/
  hlam2 : D.lam < 2
  hoA : ∀ t ∈ Icc D.μ (1 - D.μ), ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖D.oA t m‖ ≤ Lo
  hoB : ∀ t ∈ Icc D.μ (1 - D.μ), ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖D.oB t m‖ ≤ Lo
  hyv : ∀ t ∈ Icc D.μ (1 - D.μ), ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ z : Fin nN → ℝ, ‖z‖ ≤ 1 →
    ‖D.yv t m z‖ ≤ Ly
  hLδ : 3 * Lo + Ly < δ
  hcone : ∀ y ∈ D.coneSet, ∀ v ∈ bG, δ ≤ dist y (G v)

variable {tlo thi : ℝ} {G : (Fin q → ℝ) → Fin d → ℝ} {bG : Set (Fin q → ℝ)} {Lo Ly δ : ℝ}

/-- **Chart form, or far from `G`.** Every box point is in chart form, or it lies in the middle
with no collar and off the crossing set. -/
theorem chart_or_far (hD : Good D tlo thi) (hA : Avoid D tlo thi G bG Lo Ly δ) {x : X3}
    (hx : x ∈ box tlo thi) :
    D.Q x.1 x.2.1 x.2.2 = D.GWs x.1 x.2.1 ‖x.2.2‖ + D.dispS x.1 x.2.1 ‖x.2.2‖
        (Fin.cons (D.z0 x.1 x.2.1 ‖x.2.2‖ / D.εc) ((D.ε₁ / D.εc) • x.2.2)) ∨
      (x.1 ∈ Icc D.μ (1 - D.μ) ∧ D.collar x.1 x.2.1 ‖x.2.2‖ = 0 ∧
        ¬(x.2.2 = 0 ∧ D.z0 x.1 x.2.1 0 = 0)) := by
  obtain ⟨t, m, z⟩ := x
  obtain ⟨htI, hm, hz⟩ := hx
  dsimp only at htI hm hz ⊢
  by_cases ht : t ≤ D.μ ∨ 1 - D.μ ≤ t
  · exact Or.inl (Q_of_out hD htI ht hm hz)
  simp only [not_or, not_le] at ht
  have htm : t ∈ Icc D.μ (1 - D.μ) := ⟨ht.1.le, ht.2.le⟩
  by_cases hs : D.D m = 1 ∧ ‖z‖ ≤ 1 / 4
  · exact Or.inl (Q_sat hD htm hs.1 hs.2)
  right
  have hcc := hD.hcc
  have hτfar : ∀ ρ, (D.D m ≠ 1 ∨ 1 / 4 < ρ) → D.τ m - D.cc * max 0 (ρ - D.ρ₁) ≤ 0 := by
    intro ρ h
    rcases h with h | h
    · have hτ : D.τ m ≤ 0 := not_lt.1 fun h' => h (hA.hτD m h')
      have := mul_nonneg hcc (le_max_left 0 (ρ - D.ρ₁))
      linarith
    · have h1 : D.cc * max 0 (1 / 4 - D.ρ₁) ≤ D.cc * max 0 (ρ - D.ρ₁) :=
        mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hcc
      linarith [hA.hτcc m]
  have hs' : D.D m ≠ 1 ∨ 1 / 4 < ‖z‖ := by
    rcases not_and_or.1 hs with h | h
    · exact Or.inl h
    · exact Or.inr (not_le.1 h)
  refine ⟨htm, collar_of_z0 hD (z0_of_far (hτfar _ hs')), ?_⟩
  rintro ⟨rfl, h0⟩
  have hD1 : D.D m ≠ 1 := by
    rcases hs' with h | h
    · exact h
    · simp at h; linarith
  rw [z0_of_far (hτfar 0 (Or.inl hD1)), dep_of_mid htm] at h0
  linarith [hD.hμ]

/-- In the far case, `Q` misses `G(b_G)`. -/
theorem far_ne (hD : Good D tlo thi) (hA : Avoid D tlo thi G bG Lo Ly δ) {t : ℝ}
    (ht : t ∈ Icc D.μ (1 - D.μ)) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1)
    (hcol : D.collar t m ‖z‖ = 0) : ∀ v ∈ bG, G v ≠ D.Q t m z := by
  intro v hv hveq
  obtain ⟨y, hy, m₁, m₂, m₃, h₁, h₂, h₃, hcore⟩ := core_mem hD ht hm (D.ell m ‖z‖)
  have hQ : D.Q t m z = y + ((D.oA t m₁ + D.oB t m₂ - D.oB t m₃) + D.yv t m z) := by
    rw [Q, hcore, hcol, add_zero, add_assoc]
  have hsmall : ‖(D.oA t m₁ + D.oB t m₂ - D.oB t m₃) + D.yv t m z‖ ≤ 3 * Lo + Ly := by
    calc _ ≤ ‖D.oA t m₁ + D.oB t m₂ - D.oB t m₃‖ + ‖D.yv t m z‖ := norm_add_le _ _
      _ ≤ (‖D.oA t m₁‖ + ‖D.oB t m₂‖ + ‖D.oB t m₃‖) + ‖D.yv t m z‖ := by
          gcongr
          exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ (Lo + Lo + Lo) + Ly := by
          gcongr
          · exact hA.hoA t ht m₁ h₁
          · exact hA.hoB t ht m₂ h₂
          · exact hA.hoB t ht m₃ h₃
          · exact hA.hyv t ht m hm z hz
      _ = 3 * Lo + Ly := by ring
  have hd := hA.hcone y hy v hv
  rw [hveq, hQ, dist_eq_norm, sub_add_cancel_left, norm_neg] at hd
  linarith [hA.hLδ]

/-- The chart hypotheses of `Setup` (`hGWs`, `hWsbG`, `hcollar`), as used here; `Ws t m ρ` is the
shifted base `W t m + (z₀ + dep) • v`. -/
structure ChartHyp (D : Data k nN d) (tlo thi : ℝ) (G : (Fin q → ℝ) → Fin d → ℝ)
    (bG : Set (Fin q → ℝ)) (W : ℝ → (Fin k → ℝ) → ℝ → Fin q → ℝ) : Prop where
  hGW : ∀ t m ρ, D.GWs t m ρ = G (W t m ρ)
  hWbG : ∀ t ∈ Icc tlo thi, ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ ρ, 0 ≤ ρ → W t m ρ ∈ bG
  hcollar : ∀ t ∈ Icc tlo thi, ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ ρ, 0 ≤ ρ →
    ∀ z : Fin (nN + 1) → ℝ, z ≠ 0 → (∀ i, |z i| ≤ 1) → ∀ v ∈ bG,
      G v ≠ D.GWs t m ρ + D.dispS t m ρ z

variable {W : ℝ → (Fin k → ℝ) → ℝ → Fin q → ℝ}

/-- **On the box, `Q` meets `G(b_G)` exactly on the crossing set.** -/
theorem meet_iff (hD : Good D tlo thi) (hA : Avoid D tlo thi G bG Lo Ly δ) (hC : ChartHyp D tlo thi G bG W)
    {x : X3} (hx : x ∈ box tlo thi) :
    (∃ v ∈ bG, G v = D.Q x.1 x.2.1 x.2.2) ↔ x.2.2 = 0 ∧ D.z0 x.1 x.2.1 0 = 0 := by
  rcases chart_or_far hD hA hx with h | ⟨ht, hcol, hn⟩
  · rw [h, chart_meet_iff (hC.hGW _ _ _) (hC.hWbG _ hx.1 _ hx.2.1 _ (norm_nonneg _))
      (hC.hcollar _ hx.1 _ hx.2.1 _ (norm_nonneg _)) hD.hεc hA.hε₁ hD.hε₁c hx.2.2 (hA.hz0 x hx)]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, norm_zero] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1, norm_zero]
      exact h2
  · refine iff_of_false ?_ hn
    rintro ⟨v, hv, hveq⟩
    exact far_ne hD hA ht hx.2.1 hx.2.2 hcol v hv hveq

/-- **On the crossing set, `Q = G ∘ W`.** -/
theorem Q_of_cross (hD : Good D tlo thi) (hA : Avoid D tlo thi G bG Lo Ly δ) (hC : ChartHyp D tlo thi G bG W)
    {x : X3} (hx : x ∈ box tlo thi) (h0 : x.2.2 = 0) (hz0 : D.z0 x.1 x.2.1 0 = 0) :
    D.Q x.1 x.2.1 x.2.2 = G (W x.1 x.2.1 0) := by
  rcases chart_or_far hD hA hx with h | ⟨-, -, hn⟩
  · rw [h, h0, norm_zero, hz0, zero_div, smul_zero, cons_eq_zero_iff.2 ⟨rfl, rfl⟩, dispS_zero,
      add_zero, hC.hGW]
  · exact absurd ⟨h0, hz0⟩ hn

/-- The saturated part of the middle of the box (as `Setup.satM`). -/
def satM (D : Data k nN d) (tlo thi ρ' : ℝ) : Set X3 :=
  {x | x ∈ box tlo thi ∧ x.1 ∈ Icc D.μ (1 - D.μ) ∧ ‖x.2.2‖ ≤ ρ' ∧ D.μ / 2 ≤ D.τ x.2.1}

/-- The body region (as `Setup.body`): the middle off the saturated part, and the legs away from
the core. -/
def body (D : Data k nN d) (tlo thi ρ' : ℝ) : Set X3 :=
  {x | x ∈ box tlo thi ∧ x.1 ∈ Icc D.μ (1 - D.μ) ∧
    (ρ' ≤ ‖x.2.2‖ ∨ D.τ x.2.1 ≤ D.μ / 2)} ∪
  {x | x ∈ box tlo thi ∧ (x.1 ≤ D.μ ∨ 1 - D.μ ≤ x.1) ∧ ρ' ≤ ‖x.2.2‖}

/-- **The body misses `G(b_G)`.** -/
theorem body_off_G (hD : Good D tlo thi) (hA : Avoid D tlo thi G bG Lo Ly δ) (hC : ChartHyp D tlo thi G bG W)
    {ρ' : ℝ} (hρ' : 0 < ρ') : ∀ x ∈ body D tlo thi ρ', ∀ v ∈ bG, G v ≠ D.Q x.1 x.2.1 x.2.2 := by
  rintro x (⟨hx, ht, hb⟩ | ⟨hx, -, hb⟩) v hv hveq
  swap
  · obtain ⟨h0, -⟩ := (meet_iff hD hA hC hx).1 ⟨v, hv, hveq⟩
    rw [h0, norm_zero] at hb; linarith
  obtain ⟨h0, hz0⟩ := (meet_iff hD hA hC hx).1 ⟨v, hv, hveq⟩
  rcases hb with hb | hb
  · rw [h0, norm_zero] at hb; linarith
  · rw [z0, dep_of_mid ht] at hz0
    have h1 : max 0 (min (D.τ x.2.1 - D.cc * max 0 (0 - D.ρ₁))
        (min (D.κ' * max 0 (x.1 + 2 * D.a)) (D.κ' * max 0 (1 + 2 * D.a - x.1)))) ≤ D.μ / 2 := by
      refine max_le (by linarith [hD.hμ]) ((min_le_left _ _).trans ?_)
      have := mul_nonneg hD.hcc (le_max_left 0 (0 - D.ρ₁))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hA.hlam0
    nlinarith [hD.hμ, hA.hlam2]

/-- **On the saturated part, `Q` meets `G(b_G)` exactly on the crossing set.** -/
theorem sat_meet (hD : Good D tlo thi) (hA : Avoid D tlo thi G bG Lo Ly δ) (hC : ChartHyp D tlo thi G bG W)
    {ρ' : ℝ} {x : X3} (hx : x ∈ satM D tlo thi ρ') :
    (∃ v ∈ bG, G v = D.Q x.1 x.2.1 x.2.2) ↔ x.2.2 = 0 ∧ D.z0 x.1 x.2.1 0 = 0 :=
  meet_iff hD hA hC hx.1

end Data

/-! ### Clause 5 -/

/-- **Clause 5 from compactness.** If every interior point `w` of the cube is `δ w = F' u` for some
`u ∈ b`, near which every point of `b` that `F'` sends into `Gb` is sent into `δ(I^k)`, then
clause 5 holds. -/
theorem clause5_of_local {p d k : ℕ} {F' : (Fin p → ℝ) → Fin d → ℝ} {b : Set (Fin p → ℝ)}
    {Gb : Set (Fin d → ℝ)} {δ : (Fin k → ℝ) → Fin d → ℝ} (hb : IsCompact b)
    (hF' : ContinuousOn F' b)
    (hloc : ∀ w ∈ interior (unitCube k), ∃ u ∈ b, F' u = δ w ∧
      ∃ U ∈ 𝓝 u, ∀ u' ∈ b ∩ U, F' u' ∈ Gb → F' u' ∈ δ '' unitCube k) :
    ∀ z ∈ δ '' interior (unitCube k) \ F' '' selfIntPts F' b,
      ∀ᶠ w in 𝓝 z, w ∈ F' '' b ∩ Gb → w ∈ δ '' unitCube k := by
  rintro z ⟨⟨w, hw, rfl⟩, hns⟩
  obtain ⟨u, hu, hFu, U, hU, hUδ⟩ := hloc w hw
  obtain ⟨V, hVU, hVo, huV⟩ := mem_nhds_iff.1 hU
  have hK : IsCompact (b \ V) := hb.diff hVo
  have hKc : IsClosed (F' '' (b \ V)) :=
    (hK.image_of_continuousOn (hF'.mono sdiff_subset)).isClosed
  have hz : δ w ∉ F' '' (b \ V) := by
    rintro ⟨u', ⟨hu'b, hu'V⟩, hu'eq⟩
    refine hns ⟨u, ⟨hu, u', hu'b, ?_, hu'eq.trans hFu.symm⟩, hFu⟩
    rintro rfl; exact hu'V huV
  filter_upwards [hKc.isOpen_compl.mem_nhds hz] with y hy ⟨⟨u', hu'b, hu'y⟩, hyG⟩
  have hu'V : u' ∈ V := by
    by_contra h; exact hy ⟨u', ⟨hu'b, h⟩, hu'y⟩
  rw [← hu'y] at hyG ⊢
  exact hUδ u' ⟨hu'b, hVU hu'V⟩ hyG

namespace Data

variable {k nN d q p : ℕ} {D : Data k nN d}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- **Clause 5 for the glued sheet.** Inputs besides `meet_iff`: `b_F` compact, `F'` continuous on
it, the box chart a bijection with inverse continuous on the cube, `Ψ(box)` in the interior of the
cube and in `b_F`, and the covering property `hcover` (`S6Hyp.hcover`): each interior point of `I^k`
goes to `G(W x)` for a crossing point `x` near which every crossing point goes into `δ(I^k)` (and
the box is a neighbourhood of `x`). -/
theorem clause5 {tlo thi Lo Ly δc : ℝ} {G : (Fin q → ℝ) → Fin d → ℝ}
    {bG : Set (Fin q → ℝ)} {W : ℝ → (Fin k → ℝ) → ℝ → Fin q → ℝ} (hD : Good D tlo thi)
    (hA : Avoid D tlo thi G bG Lo Ly δc) (hC : ChartHyp D tlo thi G bG W)
    {F : (Fin p → ℝ) → Fin d → ℝ} {Ψ : X3 → Fin p → ℝ} {Ψinv : (Fin p → ℝ) → X3}
    (hΨΨinv : ∀ u, Ψ (Ψinv u) = u) (hΨinvΨ : ∀ x, Ψinv (Ψ x) = x)
    (hΨinv : ContinuousOn Ψinv (unitCube p)) {bF : Set (Fin p → ℝ)} (hbF : IsCompact bF)
    (hΨbox : ∀ x ∈ box (k := k) (nN := nN) tlo thi, Ψ x ∈ interior (unitCube p) ∧ Ψ x ∈ bF)
    (hF' : ContinuousOn (glue F Ψ Ψinv (clX tlo thi) (fun x => D.Q x.1 x.2.1 x.2.2)) bF)
    {δ : (Fin k → ℝ) → Fin d → ℝ}
    (hcover : ∀ w ∈ interior (unitCube k), ∃ x : X3, x.2.2 = 0 ∧ D.z0 x.1 x.2.1 0 = 0 ∧
      δ w = G (W x.1 x.2.1 0) ∧ ∀ᶠ x' in 𝓝 x, x' ∈ box tlo thi ∧
        (x'.2.2 = 0 → D.z0 x'.1 x'.2.1 0 = 0 → G (W x'.1 x'.2.1 0) ∈ δ '' unitCube k)) :
    ∀ z ∈ δ '' interior (unitCube k) \
        glue F Ψ Ψinv (clX tlo thi) (fun x => D.Q x.1 x.2.1 x.2.2) ''
          selfIntPts (glue F Ψ Ψinv (clX tlo thi) (fun x => D.Q x.1 x.2.1 x.2.2)) bF,
      ∀ᶠ w in 𝓝 z, w ∈ glue F Ψ Ψinv (clX tlo thi) (fun x => D.Q x.1 x.2.1 x.2.2) '' bF ∩
        G '' bG → w ∈ δ '' unitCube k := by
  set F' := glue F Ψ Ψinv (clX tlo thi) (fun x => D.Q x.1 x.2.1 x.2.2)
  have hglue : ∀ u, Ψinv u ∈ box tlo thi → F' u = D.Q (Ψinv u).1 (Ψinv u).2.1 (Ψinv u).2.2 :=
    fun u hu => glue_of_mem hΨΨinv (fun x hx => clX_of_mem hx) hu
  refine clause5_of_local hbF hF' fun w hw => ?_
  obtain ⟨x, h0, hz0, hδw, hev⟩ := hcover w hw
  have hxbox : x ∈ box tlo thi := hev.self_of_nhds.1
  have hu := hΨbox x hxbox
  have hFx : F' (Ψ x) = G (W x.1 x.2.1 0) := by
    rw [hglue _ (by rw [hΨinvΨ]; exact hxbox), hΨinvΨ]
    exact Q_of_cross hD hA hC hxbox h0 hz0
  refine ⟨Ψ x, hu.2, hFx.trans hδw.symm, Ψinv ⁻¹' {x' | x' ∈ box tlo thi ∧
    (x'.2.2 = 0 → D.z0 x'.1 x'.2.1 0 = 0 → G (W x'.1 x'.2.1 0) ∈ δ '' unitCube k)}, ?_, ?_⟩
  · have hcont : ContinuousAt Ψinv (Ψ x) :=
      hΨinv.continuousAt (mem_interior_iff_mem_nhds.1 hu.1)
    refine hcont.preimage_mem_nhds ?_
    rw [hΨinvΨ]
    exact hev
  · rintro u' ⟨-, hbox, hδ'⟩ ⟨v, hv, hveq⟩
    rw [hglue u' hbox] at hveq ⊢
    obtain ⟨h0', hz0'⟩ := (meet_iff hD hA hC hbox).1 ⟨v, hv, hveq⟩
    rw [Q_of_cross hD hA hC hbox h0' hz0']
    exact hδ' h0' hz0'

end Data

end SBox

end AdmissiblePrescribable
