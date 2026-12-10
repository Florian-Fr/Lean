module

public import AdmissiblePrescribable.PLTop.Surgery.SAsmAvoid
public import AdmissiblePrescribable.PLTop.Surgery.Par.MidNear

@[expose] public section

/-!
# The assembly: clause 1, `h ∘ Q < 0` on the box (C1♭)

* On the legs (`Q_of_out`) and on the saturated part (`Q_sat`), `Q` is in chart form
  `G(Ws) + εc · disp(π Ws, w)` with `Ws` in the tube and `|wᵢ| ≤ 1`, so `Pre.hcneg` applies.
* In the rest of the middle the push is off (`z₀ = -μ`, `Ws = W`), and `Q` is within
  `4η + C T / 2 + C ε₁ < κ` of the cone (`mid_near_cone'`: `mid_near_cone` (`Par/MidNear.lean`)
  with `|z₀| ≤ μ` in place of `λ τ ≤ μ`), and `ApexOK.hmargin` applies.
-/

noncomputable section

open Set Filter Topology Matrix

namespace AdmissiblePrescribable.SBox

variable {k nN d : ℕ} {D : Data k nN d} {tlo thi : ℝ}

namespace Data

/-- **`mid_near_cone`, with `|z₀| ≤ μ` in place of `λ τ ≤ μ`.** -/
theorem mid_near_cone' (hD : Good D tlo thi) {C Lo Ls Ly : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s v, ‖D.S.disp s v‖ ≤ C * ‖v‖) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ))
    (hoA : ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖D.oA t m‖ ≤ Lo)
    (hoB : ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖D.oB t m‖ ≤ Lo)
    {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1) (hz0 : |D.z0 t m ‖z‖| ≤ D.μ)
    (hshift : ‖D.GWs t m ‖z‖ - D.GW t m‖ ≤ Ls)
    (hFψ : ∀ w : Fin nN → ℝ, ‖w‖ ≤ 1 → ‖D.Fψ t m w - D.α t m‖ ≤ Ly) :
    ∃ y ∈ D.coneSet, ‖D.Q t m z - y‖ ≤ 3 * Lo + Ls + 2 * C * D.μ + Ly + C * D.ε₁ := by
  have hεc := hD.hεc
  obtain ⟨y, hy, m₁, m₂, m₃, h1, h2, h3, hcore⟩ := core_mem hD ht hm (D.ell m ‖z‖)
  refine ⟨y, hy, ?_⟩
  -- `dep = μ` and `|z₀| ≤ μ` in the middle
  have hdep : D.dep t = D.μ := by
    rw [dep, min_eq_left (show D.μ ≤ 1 - t by linarith [ht.2]), min_eq_right ht.1]
  -- the collar
  have hcol : ‖D.collar t m ‖z‖‖ ≤ Ls + 2 * C * D.μ := by
    have he : D.collar t m ‖z‖ = (D.GWs t m ‖z‖ - D.GW t m) +
        D.dispS t m ‖z‖ (Fin.cons (D.z0 t m ‖z‖ / D.εc) 0) -
        D.disp t m (Fin.cons (-D.dep t / D.εc) 0) := by
      rw [collar, βh]; abel
    have hA : ‖D.dispS t m ‖z‖ (Fin.cons (D.z0 t m ‖z‖ / D.εc) 0)‖ ≤ C * D.μ := by
      refine (norm_smul_disp_le hC hεc _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC0
      calc D.εc * ‖(Fin.cons (D.z0 t m ‖z‖ / D.εc) 0 : Fin (nN + 1) → ℝ)‖
          ≤ D.εc * |D.z0 t m ‖z‖ / D.εc| :=
            mul_le_mul_of_nonneg_left (norm_cons_left_le _) hεc.le
        _ = |D.z0 t m ‖z‖| := by rw [abs_div, abs_of_pos hεc]; field_simp
        _ ≤ D.μ := hz0
    have hB : ‖D.disp t m (Fin.cons (-D.dep t / D.εc) 0)‖ ≤ C * D.μ := by
      refine (norm_smul_disp_le hC hεc _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC0
      calc D.εc * ‖(Fin.cons (-D.dep t / D.εc) 0 : Fin (nN + 1) → ℝ)‖
          ≤ D.εc * |-D.dep t / D.εc| := mul_le_mul_of_nonneg_left (norm_cons_left_le _) hεc.le
        _ = D.μ := by rw [hdep, abs_div, abs_neg, abs_of_pos hεc, abs_of_pos hD.hμ]; field_simp
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have := (norm_add_le (D.GWs t m ‖z‖ - D.GW t m)
      (D.dispS t m ‖z‖ (Fin.cons (D.z0 t m ‖z‖ / D.εc) 0))).trans (add_le_add hshift hA)
    linarith
  -- the transverse part
  have hyv : ‖D.yv t m z‖ ≤ Ly + C * D.ε₁ := by
    have hl := (hD.hD01 m).1
    have hg : ‖gy (D.D m) z‖ ≤ 1 := (norm_gy_le hl hz).trans hz
    have hsub : ‖z - gy (D.D m) z‖ ≤ 1 := (norm_sub_gy_le hl hz).trans hz
    refine (norm_add_le _ _).trans (add_le_add (hFψ _ hg) ?_)
    refine (norm_smul_disp_le hC hεc _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc D.εc * ‖(Fin.cons 0 ((D.ε₁ / D.εc) • (z - gy (D.D m) z)) : Fin (nN + 1) → ℝ)‖
        ≤ D.εc * ‖(D.ε₁ / D.εc) • (z - gy (D.D m) z)‖ :=
          mul_le_mul_of_nonneg_left (norm_cons_right_le _) hεc.le
      _ = D.ε₁ * ‖z - gy (D.D m) z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hD.hε₁ hεc.le)]; field_simp
      _ ≤ D.ε₁ := mul_le_of_le_one_right hD.hε₁ hsub
  -- the offsets
  have hoff : ‖D.oA t m₁ + D.oB t m₂ - D.oB t m₃‖ ≤ 3 * Lo := by
    refine (norm_sub_le _ _).trans ?_
    have := (norm_add_le (D.oA t m₁) (D.oB t m₂)).trans (add_le_add (hoA _ h1) (hoB _ h2))
    linarith [hoB _ h3]
  have hQ : D.Q t m z - y = (D.oA t m₁ + D.oB t m₂ - D.oB t m₃) + D.collar t m ‖z‖ +
      D.yv t m z := by
    rw [Q, hcore]; abel
  rw [hQ]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hoff hcol)) hyv).trans ?_
  linarith

end Data

namespace Pre

variable {d p q k nN : ℕ}

/-- **Chart points over the tube are in `{h < 0}`** (`Pre.hcneg` at the shifted base). -/
theorem chart_neg {P : Pre k nN q d p} {A : Params k q d} (hA : Params.Ok P A) {t : ℝ}
    (ht : t ∈ Icc (-P.T) (1 + P.T)) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ}
    (hz : ‖z‖ ≤ 1) :
    P.h ((P.data A).GWs t m ‖z‖ + (P.data A).dispS t m ‖z‖
      (Fin.cons ((P.data A).z0 t m ‖z‖ / (P.data A).εc)
        (((P.data A).ε₁ / (P.data A).εc) • z))) < 0 := by
  have hεc := P.hεc
  have hc : ∀ i, |(Fin.cons ((P.data A).z0 t m ‖z‖ / P.εc) ((A.ε₁ / P.εc) • z) :
      Fin (nN + 1) → ℝ) i| ≤ 1 :=
    Box.abs_cons_le (by rw [abs_div, abs_of_pos hεc, div_le_one hεc]; exact P.abs_z0_le hA ht m)
      (P.norm_scale_le hA.hε hz)
  exact P.hcneg _ (P.Ws_mem_tube hA t hm ‖z‖) _ hc

/-- **Clause 1: `h ∘ Q < 0` on the box.** -/
theorem late_neg {H : ConeHyp d p q k} {P : Pre k nN q d p} (hP : P.Fits H) {c' : Fin d → ℝ}
    {δ : ℝ} (hc : P.ApexOK H c' δ) :
    P.Late c' (fun A _ => ∀ x ∈ Data.box (k := k) (nN := nN) (-P.T) (1 + P.T),
      P.h ((P.data A).Q x.1 x.2.1 x.2.2) < 0) := by
  obtain ⟨κ, hκ, Cd, hCd, hCdT, hmar⟩ := hc.hmargin
  obtain ⟨C, hCdef⟩ : ∃ C, C = max Cd 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hCdef ▸ le_max_right _ _
  have hC : ∀ s v, ‖P.S.disp s v‖ ≤ C * ‖v‖ := fun s v =>
    (hCd s v).trans (mul_le_mul_of_nonneg_right (hCdef ▸ le_max_left _ _) (norm_nonneg _))
  have hT := P.hT
  have hCT : C * P.T < κ := by
    rcases le_total Cd 0 with h | h
    · rw [hCdef, max_eq_right h, zero_mul]; exact hκ
    · rw [hCdef, max_eq_left h]; exact hCdT
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = κ - C * P.T / 2 := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = ζ / (2 * (C + 5)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηζ : (C + 4) * η < ζ := by
    rw [hη, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨εo, hεo, hoff⟩ := P.exists_offsets hη0
  refine ⟨min εo η, lt_min hεo hη0, fun ε₁ hε₁ R rτ _ =>
    ⟨1, one_pos, fun A hA hAc hAε _ _ _ _ => ?_⟩⟩
  rintro ⟨t, m, z⟩ ⟨htI, hm, hz⟩
  have hD := P.good A hA
  have hε₁o : A.ε₁ ≤ εo := hAε ▸ hε₁.2.trans (min_le_left _ _)
  have hε₁η : A.ε₁ ≤ η := hAε ▸ hε₁.2.trans (min_le_right _ _)
  by_cases hleg : t ≤ P.μ ∨ 1 - P.μ ≤ t
  · show P.h ((P.data A).Q t m z) < 0
    rw [Data.Q_of_out hD htI hleg hm hz]; exact chart_neg hA htI hm hz
  have ht : t ∈ Icc P.μ (1 - P.μ) := by
    push Not at hleg; exact ⟨hleg.1.le, hleg.2.le⟩
  by_cases hsat : (P.data A).D m = 1 ∧ ‖z‖ ≤ 1 / 4
  · show P.h ((P.data A).Q t m z) < 0
    rw [Data.Q_sat hD ht hsat.1 hsat.2]; exact chart_neg hA htI hm hz
  -- the push is off
  have hτ0 : 0 ≤ P.τP A m := P.τ_nonneg hA m
  have hτT : P.τP A m ≤ P.T / 2 := P.τ_le A m
  have hpush : P.push A t m ‖z‖ = 0 := by
    refine le_antisymm (max_le le_rfl ((min_le_left _ _).trans ?_)) (P.push_nonneg A t m ‖z‖)
    rcases not_and_or.1 hsat with hDm | hz4
    · have h0 : P.τP A m = 0 := by
        by_contra hne
        exact hDm (P.τD hA m (lt_of_le_of_ne hτ0 (Ne.symm hne)))
      rw [h0]
      have := le_max_left 0 (‖z‖ - 1 / 8)
      nlinarith
    · push Not at hz4
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ ‖z‖ - 1 / 8)]
      nlinarith
  have hz0 : (P.data A).z0 t m ‖z‖ = -P.μ := by
    have h1 := P.push_eq (A := A) t m ‖z‖
    rw [hpush, mul_zero, P.dep_mid ht] at h1
    linarith
  have hz0' : |(P.data A).z0 t m ‖z‖| ≤ (P.data A).μ := by
    rw [hz0, abs_neg, abs_of_pos P.μ_pos]; rfl
  have hshift : ‖(P.data A).GWs t m ‖z‖ - (P.data A).GW t m‖ ≤ 0 := by
    show ‖P.G (P.W A.ε₁ t (A.R *ᵥ m) + P.push A t m ‖z‖ • A.v) - P.G (P.W A.ε₁ t (A.R *ᵥ m))‖ ≤ 0
    rw [hpush, zero_smul, add_zero, sub_self, norm_zero]
  obtain ⟨y, hy, hQy⟩ := Data.mid_near_cone' hD hC0 hC ht
    (fun m' hm' => (hoff A hA hε₁o t htI m' hm' 0 (by simp)).1)
    (fun m' hm' => (hoff A hA hε₁o t htI m' hm' 0 (by simp)).2.1) hm hz hz0' hshift
    (fun w hw => (hoff A hA hε₁o t htI m hm w hw).2.2.2)
  have hy' : y ∈ coneOver c' P.polys := by rw [← hAc]; exact hy
  have hμ : (P.data A).μ = P.T / 4 := rfl
  have hε : (P.data A).ε₁ = A.ε₁ := rfl
  rw [hμ, hε] at hQy
  have hlt : dist ((P.data A).Q t m z) y < κ := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt hQy ?_
    have := mul_le_mul_of_nonneg_left hε₁η hC0
    nlinarith
  have := hmar y hy' _ hlt
  show P.h ((P.data A).Q t m z) < 0
  rwa [hP.h]

end Pre

end AdmissiblePrescribable.SBox
