module

public import TopComb.PLTop.Surgery.Par.LegNear

@[expose] public section

/-!
# The middle of the box map stays near the cone (C1♭, for `S8Data.hthin` and clause 1)

In the middle `t ∈ [μ, 1 − μ]` the box map is `Q = core + collar + yv`. By `core_mem`, every core
point is a point of `coneSet` plus three `M`-offsets. The collar is `(GWs − GW)` plus two chart
displacements of size `≤ C μ`, and `yv` is an `F`-variation plus a chart displacement of size
`≤ C ε₁`. So (`mid_near_cone'`, for `|z₀| ≤ μ`; `mid_near_cone`, for `λ τ ≤ μ`)

`∃ y ∈ coneSet, ‖Q t m z − y‖ ≤ 3 Lo + Ls + 2 C μ + Ly + C ε₁`.

The hypotheses are explicit bounds, which the instantiation supplies:
* `‖oA‖, ‖oB‖ ≤ Lo` (the `M`-offsets, `O(ε₁)`);
* `‖GWs − GW‖ ≤ Ls` (the generic shift, `O(μ ‖v‖)`);
* `‖Fψ t m w − α t m‖ ≤ Ly` for `‖w‖ ≤ 1` (the `F`-variation over the fibre, `O(ε₁)`);
* `‖S.disp s v‖ ≤ C ‖v‖` (`Steps.exists_norm_disp_le`).

This covers the whole middle: the body and the saturated part. The legs are `LegNear`.
-/

noncomputable section

open Set

namespace TopComb.SBox

variable {k nN d : ℕ} {D : Data k nN d} {tlo thi : ℝ}

namespace Data

/-- A chart displacement at scale `εc` is bounded by `C · εc · ‖v‖`. -/
theorem norm_smul_disp_le {C : ℝ} (hC : ∀ s v, ‖D.S.disp s v‖ ≤ C * ‖v‖)
    (hεc : 0 < D.εc) (s : ℝ) (v : Fin (nN + 1) → ℝ) :
    ‖D.εc • D.S.disp s v‖ ≤ C * (D.εc * ‖v‖) := by
  rw [norm_smul, Real.norm_of_nonneg hεc.le]
  nlinarith [hC s v, norm_nonneg v, norm_nonneg (D.S.disp s v)]

theorem norm_cons_left_le (a : ℝ) : ‖(Fin.cons a 0 : Fin (nN + 1) → ℝ)‖ ≤ |a| :=
  Box.norm_cons_le le_rfl (by simp)

theorem norm_cons_right_le (w : Fin nN → ℝ) : ‖(Fin.cons 0 w : Fin (nN + 1) → ℝ)‖ ≤ ‖w‖ :=
  Box.norm_cons_le (by simp) le_rfl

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

/-- **The middle is near the cone.** -/
theorem mid_near_cone (hD : Good D tlo thi) (hlam : 0 ≤ D.lam) {C Lo Ls Ly : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s v, ‖D.S.disp s v‖ ≤ C * ‖v‖) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ))
    (hoA : ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖D.oA t m‖ ≤ Lo)
    (hoB : ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ‖D.oB t m‖ ≤ Lo)
    {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) (hτ : D.lam * D.τ m ≤ D.μ) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1)
    (hshift : ‖D.GWs t m ‖z‖ - D.GW t m‖ ≤ Ls)
    (hFψ : ∀ w : Fin nN → ℝ, ‖w‖ ≤ 1 → ‖D.Fψ t m w - D.α t m‖ ≤ Ly) :
    ∃ y ∈ D.coneSet, ‖D.Q t m z - y‖ ≤ 3 * Lo + Ls + 2 * C * D.μ + Ly + C * D.ε₁ :=
  mid_near_cone' hD hC0 hC ht hoA hoB hm hz (abs_z0_le_of_mid hD hlam ht hτ _) hshift hFψ

end Data

end TopComb.SBox
