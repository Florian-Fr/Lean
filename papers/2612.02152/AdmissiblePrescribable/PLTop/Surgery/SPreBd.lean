module

public import AdmissiblePrescribable.PLTop.Surgery.SPreAvoid
public import AdmissiblePrescribable.PLTop.Surgery.SClause1

@[expose] public section

/-!
# The instantiation: `Q = F ∘ Ψ` on the faces of the box (C1♭)

* `SBox.Q_of_leg_push0` (abstract): on the legs, where the push is off (`z₀ = −dep`), `Q = Fψ`.
* `Pre.Q_face`: on every face of the box `[−T, 1 + T] × {‖m‖ ≤ 1} × {‖z‖ ≤ 1}`, `Q = F ∘ Ψ`.
* `Pre.hbd`: `Q (clX x) = F (Ψ (clX x))` for `x` off the box (the gluing condition of `SGlue`).
-/

noncomputable section

open Set Metric Matrix Filter Topology

namespace AdmissiblePrescribable

namespace SBox

variable {k nN d : ℕ} {D : Data k nN d} {tlo thi : ℝ}

/-- **On the legs where the push is off, `Q = Fψ`.** -/
theorem Q_of_leg_push0 (hD : Good D tlo thi) {t : ℝ} (htI : t ∈ Icc tlo thi)
    (ht : t ≤ D.μ ∨ 1 - D.μ ≤ t) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1)
    (h0 : D.z0 t m ‖z‖ = -D.dep t) : D.Q t m z = D.Fψ t m z := by
  have hsc : ‖(D.ε₁ / D.εc) • z‖ ≤ 1 := by
    have h0' : 0 ≤ D.ε₁ / D.εc := div_nonneg hD.hε₁ hD.hεc.le
    have h1 : D.ε₁ / D.εc ≤ 1 := (div_le_one hD.hεc).2 hD.hε₁c
    rw [norm_smul, Real.norm_of_nonneg h0']
    nlinarith [norm_nonneg z]
  obtain ⟨hG, hs⟩ := hD.hshift0 t m ‖z‖ h0
  rw [Data.Q_of_out hD htI ht hm hz, hG, h0, ← Data.dispS_cons_add, hD.hlegS t htI ht m hm _ _ hsc,
    hD.hFψlin t htI ht m hm z hz, hD.hαβ t htI ht m hm, Data.βh]
  have : D.dispS t m ‖z‖ (Fin.cons (-D.dep t / D.εc) 0) =
      D.disp t m (Fin.cons (-D.dep t / D.εc) 0) := by
    rw [Data.dispS, Data.disp, hs]
  rw [this]
  abel

namespace Pre

variable {q p : ℕ} (P : Pre k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

theorem τ_far {A : Params k q d} (hA : Params.Ok P A) {m : Fin k → ℝ} (hm : ‖m‖ = 1) :
    (P.data A).τ m = 0 := by
  refine τfun_of_far ?_ (by linarith [P.hT])
  have := norm_sub_norm_le m (Pi.single P.i₀ (1 / 4) : Fin k → ℝ)
  rw [hm, Pi.norm_single, Real.norm_of_nonneg (by norm_num)] at this
  linarith [hA.hr.2]

/-- **On the faces of the box, `Q = F ∘ Ψ`.** -/
theorem Q_face {A : Params k q d} (hA : Params.Ok P A) {x : X3} (hx : x ∈ Data.box (-P.T) (1 + P.T))
    (hface : x.1 = -P.T ∨ x.1 = 1 + P.T ∨ ‖x.2.1‖ = 1 ∨ ‖x.2.2‖ = 1) :
    (P.data A).Q x.1 x.2.1 x.2.2 = P.F (P.ΨR A x) := by
  obtain ⟨t, m, z⟩ := x
  obtain ⟨htI, hm, hz⟩ := hx
  have hD := P.good A hA
  have hμ := P.μ_lt
  have hT := P.hT
  have hμT := P.μ_le_T
  have hμ0 := P.μ_pos
  rcases hface with h | h | h | h
  · -- `t = −T`: the push is off
    dsimp only at h
    subst h
    refine Q_of_leg_push0 hD htI (Or.inl (show -P.T ≤ P.μ by linarith)) hm hz ?_
    have := push_eq (P := P) (A := A) (-P.T) m ‖z‖
    have hp : P.push A (-P.T) m ‖z‖ = 0 := by
      refine le_antisymm (max_le le_rfl ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
        (le_max_left _ _)
      rw [show -P.T + 2 * (P.T / 2) = 0 by ring]; simp
    rw [hp, mul_zero] at this
    linarith
  · -- `t = 1 + T`: the push is off
    dsimp only at h
    subst h
    refine Q_of_leg_push0 hD htI (Or.inr (show 1 - P.μ ≤ 1 + P.T by linarith)) hm hz ?_
    have := push_eq (P := P) (A := A) (1 + P.T) m ‖z‖
    have hp : P.push A (1 + P.T) m ‖z‖ = 0 := by
      refine le_antisymm (max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans ?_)))
        (le_max_left _ _)
      rw [show 1 + 2 * (P.T / 2) - (1 + P.T) = 0 by ring]; simp
    rw [hp, mul_zero] at this
    linarith
  · -- `‖m‖ = 1`: depth and push vanish
    exact Data.Q_of_D_zero hD htI hm (Dfun_of_ge h.ge) (P.τ_far hA h).le hz
  · -- `‖z‖ = 1`
    refine Data.Q_of_norm_one hD htI hm (Dfun_mem m).1 h ?_
    have := P.τ_le A m
    show _ - 8 * P.T * max 0 (1 - 1 / 8) ≤ 0
    rw [max_eq_right (by norm_num)]
    linarith

/-- **The gluing condition**: off the box, the clamp lands on a face, where `Q = F ∘ Ψ`. -/
theorem hbd {A : Params k q d} (hA : Params.Ok P A) (x : X3) (hx : x ∉ Data.box (-P.T) (1 + P.T)) :
    (P.data A).Q (clX (-P.T) (1 + P.T) x).1 (clX (-P.T) (1 + P.T) x).2.1
      (clX (-P.T) (1 + P.T) x).2.2 = P.F (P.ΨR A (clX (-P.T) (1 + P.T) x)) := by
  have hle : -P.T ≤ 1 + P.T := by linarith [P.hT]
  exact P.Q_face hA (clX_mem hle x) (clX_boundary hle hx)

/-- Near the ends of the core, with `‖m‖ < 1/8`, the push is off and `Q = F ∘ Ψ`. -/
theorem Q_near_end {A : Params k q d} (hA : Params.Ok P A) {x : X3} (hx : x ∈ Data.box (-P.T) (1 + P.T))
    (ht : x.1 ≤ P.μ ∨ 1 - P.μ ≤ x.1) (hm : ‖x.2.1‖ ≤ 1 / 8) :
    (P.data A).Q x.1 x.2.1 x.2.2 = P.F (P.ΨR A x) := by
  obtain ⟨t, m, z⟩ := x
  obtain ⟨htI, hm1, hz⟩ := hx
  have hD := P.good A hA
  refine Q_of_leg_push0 hD htI ht hm1 hz ?_
  have hτ : (P.data A).τ m = 0 :=
    tau_eq_zero_near_zero (by linarith [P.hT]) (by
      rw [Pi.norm_single, Real.norm_of_nonneg (by norm_num)]; dsimp only at hm; linarith [hA.hr.2])
  have hτ' : (P.data A).τ m - (P.data A).cc * max 0 (‖z‖ - (P.data A).ρ₁) ≤ 0 := by
    have : 0 ≤ (P.data A).cc * max 0 (‖z‖ - (P.data A).ρ₁) :=
      mul_nonneg (by show (0 : ℝ) ≤ 8 * P.T; linarith [P.hT]) (le_max_left _ _)
    linarith
  exact Data.z0_of_far hτ'

/-- **`F' = F` near `u_X`.** -/
theorem F'_near_uX {A : Params k q d} (hA : Params.Ok P A) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∀ᶠ u in 𝓝 (P.uX + t₀ • P.e), (P.setup A hA).F' u = P.F u := by
  set S := P.setup A hA
  have hT := P.hT
  have hμ := P.μ_pos
  have hμ4 := P.μ_lt
  have hμT := P.μ_le_T
  have hcore : P.ΨR A (t₀, 0, 0) = P.uX + t₀ • P.e := by
    rw [ΨR, mulVec_zero]; exact Ψ_core hA.hε t₀
  have hbox0 : ((t₀, 0, 0) : X3) ∈ Data.box (-P.T) (1 + P.T) :=
    ⟨⟨by rcases ht₀ with rfl | rfl <;> linarith, by rcases ht₀ with rfl | rfl <;> linarith⟩,
      by simp, by simp⟩
  have hint : P.uX + t₀ • P.e ∈ interior (unitCube p) := by
    rw [← hcore]; exact (S.hΨbox _ hbox0).1
  have hcont : ContinuousAt S.Ψinv (P.uX + t₀ • P.e) :=
    S.hΨinvpl.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hint)
  have hinv : S.Ψinv (P.uX + t₀ • P.e) = (t₀, 0, 0) := by
    rw [← hcore]; exact S.hΨinvΨ (t₀, 0, 0)
  -- an open neighbourhood of `(t₀, 0, 0)` inside the leg region
  set N : Set X3 := {x | x.1 ∈ Ioo (t₀ - P.μ) (t₀ + P.μ) ∧ ‖x.2.1‖ < 1 / 8 ∧ ‖x.2.2‖ < 1}
  have hNo : IsOpen N := by
    refine (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hN0 : ((t₀, 0, 0) : X3) ∈ N := ⟨⟨by linarith, by linarith⟩, by simp, by simp⟩
  have hev : ∀ᶠ u in 𝓝 (P.uX + t₀ • P.e), S.Ψinv u ∈ N :=
    hcont.preimage_mem_nhds (by rw [hinv]; exact hNo.mem_nhds hN0)
  filter_upwards [hev] with u hu
  obtain ⟨⟨h1, h2⟩, hm, hz⟩ := hu
  have hbox : S.Ψinv u ∈ Data.box (-P.T) (1 + P.T) := by
    refine ⟨⟨?_, ?_⟩, hm.le.trans (by norm_num), hz.le⟩ <;>
      rcases ht₀ with rfl | rfl <;> linarith
  have hleg : (S.Ψinv u).1 ≤ P.μ ∨ 1 - P.μ ≤ (S.Ψinv u).1 := by
    rcases ht₀ with rfl | rfl
    · left; linarith
    · right; linarith
  have h := Setup.F'_Ψ (S := S) hbox
  rw [S.hΨΨinv] at h
  rw [h]
  have := P.Q_near_end hA hbox hleg hm.le
  change (P.data A).Q _ _ _ = _
  rw [this]
  exact congrArg P.F (S.hΨΨinv u)

end Pre

end SBox

end AdmissiblePrescribable
