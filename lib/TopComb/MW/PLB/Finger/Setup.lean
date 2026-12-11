module

public import TopComb.MW.PLB.Finger.Choice
public import TopComb.MW.PLB.Finger.Model

@[expose] public section

/-!
# The finger configuration and its properties

`TopComb.MW.L4.Finger.Setup` collects the chosen data: for each sheet `i` a base point `xᵢ` where
`Fᵢ` is affine (`Fᵢ = pᵢ + Bᵢ (· − xᵢ)` on `closedBall xᵢ (6w)`), model coordinates `eᵢ` and
offset `oᵢ`, an axis `axᵢ` and sign `σᵢ`, the target centre `z₀`, the scales `R ≫ ρ ≫ w`, corners
`cᵢ`, and the end points `mᵢ = z₀ + R σᵢ e_{axᵢ}`. The new sheet is the finger
`F'ᵢ = (fingerData i).finger Fᵢ`.

This file proves, from the hypotheses of `Setup`, everything `FingerStmt` asks of `F'`. The main
points:
* `F'ᵢ` agrees with `Fᵢ` off `closedBall xᵢ (6w)`, so on the boundary sphere;
* **values near `z₀`** (`Setup.near_cases`): a value of `F'ᵢ` in `ball z₀ (R/2)` comes from the
  model or the neck (`rad ≤ 3w`);
* **sheets `0` and `1` do not meet near `z₀`** (`Setup.j_coord_zero`, `Setup.j_coord_one`): their
  values differ in the coordinate `ax 0` (`≥ ρ/2 − κ` against `≤ κ`);
* **far from `z₀`** each value of `F'ᵢ` lies in `Aᵢ = Fᵢ(cube)` or within `5ρ` of the path `Γᵢ`,
  and the margin `μ` of `(Aⱼ ∪ Γⱼ)ⱼ` rules out an `r`-fold point (`Setup.rFoldFree`).
-/

noncomputable section

namespace TopComb.MW.L4.Finger

open Set Metric Function

/-- A coordinate lower bound: if `v = a + embL e u + β` with `a` vanishing on the range of `e`,
then `‖u‖ − ‖β‖ ≤ ‖v‖`. -/
theorem norm_sub_le_of_embL {m d : ℕ} {e : Fin m → Fin d} (he : Injective e) (a β : Fin d → ℝ)
    (ha : ∀ k, a (e k) = 0) (u : Fin m → ℝ) : ‖u‖ - ‖β‖ ≤ ‖a + embL e u + β‖ := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · rw [Subsingleton.elim u 0, norm_zero]
    linarith [norm_nonneg β, norm_nonneg (a + embL e 0 + β)]
  · obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |u k|)
      Finset.univ_nonempty
    have hu : ‖u‖ ≤ |u k| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
      rw [Real.norm_eq_abs]; exact hk j (Finset.mem_univ _)
    have h1 := norm_le_pi_norm (a + embL e u + β) (e k)
    have h2 := norm_le_pi_norm β (e k)
    rw [Pi.add_apply, Pi.add_apply, ha, zero_add, embL_apply_self he, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs] at h2
    have := abs_sub (u k + β (e k)) (β (e k))
    rw [add_sub_cancel_right] at this
    linarith

/-- The unit vector along the coordinate `j`. -/
abbrev ev {d : ℕ} (j : Fin d) : Fin d → ℝ := Pi.single j 1

theorem norm_ev {d : ℕ} (j : Fin d) : ‖ev j‖ = 1 := by
  simp [ev, Pi.norm_single]

/-- The data of the finger construction. -/
structure Setup (q d : ℕ) (n : Fin (q + 1) → ℕ) where
  /-- the original family -/
  F : ∀ i, (Fin (n i) → ℝ) → Fin d → ℝ
  /-- base points -/
  x : ∀ i, Fin (n i) → ℝ
  /-- linear parts at the base points -/
  B : ∀ i, (Fin (n i) → ℝ) →L[ℝ] (Fin d → ℝ)
  /-- model coordinates -/
  e : ∀ i, Fin (n i) → Fin d
  /-- model offsets -/
  o : Fin (q + 1) → Fin d → ℝ
  /-- axes -/
  ax : Fin (q + 1) → Fin d
  /-- signs -/
  σ : Fin (q + 1) → ℝ
  /-- the target centre -/
  z₀ : Fin d → ℝ
  /-- corners -/
  c : Fin (q + 1) → Fin d → ℝ
  /-- the paths, as sets -/
  Gp : Fin (q + 1) → Set (Fin d → ℝ)
  R : ℝ
  ρ : ℝ
  w : ℝ
  μ : ℝ
  η : ℝ
  hw : 0 < w
  hρ : 0 < ρ
  hR : 0 < R
  hρR : 100 * ρ ≤ R
  hμ : 6 * ρ < μ
  hη : 6 * ρ < η
  hB : ∀ i, 8 * w * ‖B i‖ ≤ ρ / 10
  aff : ∀ i y, ‖y - x i‖ ≤ 6 * w → F i y = F i (x i) + B i (y - x i)
  hxball : ∀ i, closedBall (x i) (6 * w) ⊆ ball 0 1
  he : ∀ i, Injective (e i)
  he_ax : ∀ i k, e i k ≠ ax i
  hσ : ∀ i, σ i = 1 ∨ σ i = -1
  ho_e : ∀ i k, o i (e i k) = 0
  ho_ax : ∀ i j, j ≠ ax i → o i j = 0
  ho_ax' : ∀ i, 0 ≤ σ i * o i (ax i) ∧ |o i (ax i)| ≤ 1 / 2
  hball4 : closedBall z₀ (4 * R) ⊆ ball 0 1
  hFfar : ∀ j, ∀ y ∈ closedBall (0 : Fin (n j) → ℝ) 1, F j y ∉ closedBall z₀ (4 * R)
  hpath : ∀ i, ∀ u ∈ path2 (F i (x i)) (c i) (z₀ + (R * σ i) • ev (ax i)),
    u = z₀ + (R * σ i) • ev (ax i) ∨ R < |u (ax i) - z₀ (ax i)|
  hpath_ball : ∀ i, ∀ u ∈ path2 (F i (x i)) (c i) (z₀ + (R * σ i) • ev (ax i)),
    closedBall u η ⊆ ball 0 1
  hΓ : ∀ i, n i ≠ 0 → path2 (F i (x i)) (c i) (z₀ + (R * σ i) • ev (ax i)) ∪
    segment ℝ (z₀ + (R / 4 * σ i) • ev (ax i)) (z₀ + (R * σ i) • ev (ax i)) ⊆ Gp i
  hq : 1 ≤ q
  he1 : ∀ k, e 1 k ≠ ax 0
  hax01 : ax 1 ≠ ax 0
  ho0 : |o 0 (ax 0)| = 1 / 2
  hG : ∀ z ∈ closedBall (0 : Fin d → ℝ) 1, R / 2 ≤ ‖z - z₀‖ →
    ∃ j, ∀ u ∈ F j '' closedBall 0 1 ∪ Gp j, μ ≤ dist z u

namespace Setup

variable {q d : ℕ} {n : Fin (q + 1) → ℕ} (S : Setup q d n)

/-- `pᵢ = Fᵢ xᵢ`. -/
def p (i : Fin (q + 1)) : Fin d → ℝ := S.F i (S.x i)

/-- `mᵢ = z₀ + R σᵢ e_{axᵢ}`. -/
def m (i : Fin (q + 1)) : Fin d → ℝ := S.z₀ + (S.R * S.σ i) • ev (S.ax i)

/-- The finger data of sheet `i`. -/
def fd (i : Fin (q + 1)) : Data (n i) d :=
  ⟨S.x i, S.p i, S.B i, S.c i, S.m i, S.z₀, S.o i, embL (S.e i), S.ρ, S.w⟩

/-- **The new family.** -/
def F' (i : Fin (q + 1)) : (Fin (n i) → ℝ) → Fin d → ℝ := (S.fd i).finger (S.F i)

@[simp] theorem fd_w (i : Fin (q + 1)) : (S.fd i).w = S.w := rfl
@[simp] theorem fd_ρ (i : Fin (q + 1)) : (S.fd i).ρ = S.ρ := rfl
@[simp] theorem fd_z (i : Fin (q + 1)) : (S.fd i).z = S.z₀ := rfl
@[simp] theorem fd_m (i : Fin (q + 1)) : (S.fd i).m = S.m i := rfl
@[simp] theorem fd_c (i : Fin (q + 1)) : (S.fd i).c = S.c i := rfl
@[simp] theorem fd_p (i : Fin (q + 1)) : (S.fd i).p = S.p i := rfl
@[simp] theorem fd_o (i : Fin (q + 1)) : (S.fd i).o = S.o i := rfl
@[simp] theorem fd_Λ (i : Fin (q + 1)) : (S.fd i).Λ = embL (S.e i) := rfl
@[simp] theorem fd_B (i : Fin (q + 1)) : (S.fd i).B = S.B i := rfl
@[simp] theorem fd_x₀ (i : Fin (q + 1)) : (S.fd i).x₀ = S.x i := rfl

theorem rad_eq (i : Fin (q + 1)) (y : Fin (n i) → ℝ) : (S.fd i).rad y = ‖y - S.x i‖ := rfl

theorem abs_σ (i : Fin (q + 1)) : |S.σ i| = 1 := by
  rcases S.hσ i with h | h <;> simp [h]

theorem m_sub (i : Fin (q + 1)) : S.m i - S.z₀ = (S.R * S.σ i) • ev (S.ax i) := by
  simp [m]

theorem m_sub_apply (i : Fin (q + 1)) (j : Fin d) :
    (S.m i - S.z₀) j = if j = S.ax i then S.R * S.σ i else 0 := by
  rw [m_sub]
  by_cases h : j = S.ax i <;> simp [ev, h]

theorem norm_o (i : Fin (q + 1)) : ‖S.o i‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  by_cases h : j = S.ax i
  · rw [h]; exact (S.ho_ax' i).2
  · rw [S.ho_ax i j h, abs_zero]; norm_num

theorem norm_τ_o (i : Fin (q + 1)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖τ • (S.ρ • S.o i)‖ ≤ S.ρ / 2 := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ0,
    abs_of_pos S.hρ]
  have := S.norm_o i
  calc τ * (S.ρ * ‖S.o i‖) ≤ 1 * (S.ρ * (1 / 2)) :=
        mul_le_mul hτ1 (mul_le_mul_of_nonneg_left this S.hρ.le)
          (mul_nonneg S.hρ.le (norm_nonneg _)) zero_le_one
    _ = S.ρ / 2 := by ring

/-- `κ`-bounds: `‖Bᵢ v‖ ≤ ρ/10` for `‖v‖ ≤ 8w`. -/
theorem norm_B_le (i : Fin (q + 1)) {v : Fin (n i) → ℝ} (hv : ‖v‖ ≤ 8 * S.w) :
    ‖S.B i v‖ ≤ S.ρ / 10 := by
  refine ((S.B i).le_opNorm v).trans ?_
  calc ‖S.B i‖ * ‖v‖ ≤ ‖S.B i‖ * (8 * S.w) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = 8 * S.w * ‖S.B i‖ := by ring
    _ ≤ S.ρ / 10 := S.hB i

theorem aff' (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hy : ‖y - S.x i‖ ≤ 6 * S.w) :
    S.F i y = (S.fd i).p + (S.fd i).B (y - (S.fd i).x₀) :=
  S.aff i y hy

/-! ### Off the finger -/

theorem F'_of_ge (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hy : 6 * S.w ≤ ‖y - S.x i‖) :
    S.F' i y = S.F i y :=
  Data.finger_of_ge S.hw _ hy

theorem F'_eq_on_sphere (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hy : y ∈ sphere 0 1) :
    S.F' i y = S.F i y := by
  refine S.F'_of_ge i ?_
  by_contra h
  push Not at h
  have := S.hxball i (mem_closedBall_iff_norm.2 h.le)
  rw [mem_ball_zero_iff] at this
  rw [mem_sphere_zero_iff_norm] at hy
  linarith

/-! ### The model -/

theorem F'_model (i : Fin (q + 1)) (v : Fin (n i) → ℝ) (hv : ‖v‖ ≤ 2) :
    S.F' i (S.x i + S.w • v) = S.z₀ + S.ρ • (S.o i + embL (S.e i) v) := by
  have hr : ‖S.x i + S.w • v - S.x i‖ ≤ 2 * S.w := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos S.hw]
    nlinarith [S.hw]
  have hr6 : ‖S.x i + S.w • v - S.x i‖ ≤ 6 * S.w := by linarith [S.hw]
  rw [F', Data.finger_of_le_two S.hw (S.aff' i hr6) hr]
  simp only [fd, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ S.hw.ne', one_smul]

/-! ### Values by phase -/

/-- The six radial phases. -/
theorem phases (r w : ℝ) : r ≤ 2 * w ∨ (2 * w ≤ r ∧ r ≤ 3 * w) ∨ (3 * w ≤ r ∧ r ≤ 4 * w) ∨
    (4 * w ≤ r ∧ r ≤ 5 * w) ∨ (5 * w ≤ r ∧ r ≤ 6 * w) ∨ 6 * w ≤ r := by
  by_cases h1 : r ≤ 2 * w
  · exact Or.inl h1
  by_cases h2 : r ≤ 3 * w
  · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  by_cases h3 : r ≤ 4 * w
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3⟩))
  by_cases h4 : r ≤ 5 * w
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h4⟩)))
  by_cases h5 : r ≤ 6 * w
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))

variable {S}

/-- Phase 1, near `z₀`. -/
theorem sub_z₀_of_le_two (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr : ‖y - S.x i‖ ≤ 2 * S.w) :
    S.F' i y - S.z₀ = S.ρ • (S.o i + embL (S.e i) (S.w⁻¹ • (y - S.x i))) := by
  rw [F', Data.finger_of_le_two S.hw (S.aff' i (by linarith [S.hw])) hr]
  simp [fd]

theorem norm_model (i : Fin (q + 1)) (v : Fin (n i) → ℝ) :
    ‖S.o i + embL (S.e i) v‖ = max ‖S.o i‖ ‖v‖ :=
  norm_add_embL (S.he i) _ (S.ho_e i) v

/-- Phase 2 (the neck), in the form `a + embL e u + β`. -/
theorem sub_z₀_of_two_three (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr₁ : 2 * S.w ≤ ‖y - S.x i‖) (hr₂ : ‖y - S.x i‖ ≤ 3 * S.w) :
    ∃ (τ : ℝ) (u : Fin (n i) → ℝ) (β : Fin d → ℝ), 0 ≤ τ ∧ τ ≤ 1 ∧ ‖u‖ = 2 * S.ρ ∧
      ‖β‖ ≤ S.ρ / 10 ∧
      S.F' i y - S.z₀ = ((1 - τ) • (S.m i - S.z₀) + τ • (S.ρ • S.o i)) + embL (S.e i) u + β := by
  obtain ⟨h1, h2⟩ := Data.finger_of_two_three S.hw (S.aff' i (by linarith [S.hw])) hr₁ hr₂
  have hw := S.hw.ne'
  simp only [fd_w, fd_ρ, fd_m, fd_Λ, fd_B, fd_x₀] at h1 h2
  refine ⟨ramp S.w (3 * S.w) ((S.fd i).rad y), (S.ρ / S.w) • (S.fd i).φ y,
    S.B i (y - S.x i - (S.fd i).φ y), ramp_nonneg, ramp_le_one, ?_, ?_, ?_⟩
  · rw [norm_smul, h2, Real.norm_eq_abs, abs_of_pos (div_pos S.hρ S.hw)]
    field_simp
  · refine S.norm_B_le i ((norm_sub_le _ _).trans ?_)
    change ‖y - S.x i‖ + ‖(S.fd i).φ y‖ ≤ 8 * S.w
    linarith
  · rw [F', h1]
    simp only [fd, map_smul]
    abel

/-- Phase 3 (the neck closes), in the form `a + embL e u + β`. -/
theorem sub_z₀_of_three_four (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr₁ : 3 * S.w ≤ ‖y - S.x i‖) (hr₂ : ‖y - S.x i‖ ≤ 4 * S.w) :
    ∃ (u : Fin (n i) → ℝ) (β : Fin d → ℝ), ‖u‖ ≤ 2 * S.ρ ∧ ‖β‖ ≤ S.ρ / 10 ∧
      S.F' i y - S.z₀ = (S.m i - S.z₀) + embL (S.e i) u + β := by
  obtain ⟨h1, h2⟩ := Data.finger_of_three_four S.hw (S.aff' i (by linarith [S.hw])) hr₁ hr₂
  have hw := S.hw.ne'
  simp only [fd_w, fd_ρ, fd_m, fd_Λ, fd_B, fd_x₀] at h1 h2
  refine ⟨(S.ρ / S.w) • (S.fd i).φ y, S.B i (y - S.x i - (S.fd i).φ y), ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos S.hρ S.hw)]
    calc S.ρ / S.w * ‖(S.fd i).φ y‖ ≤ S.ρ / S.w * (2 * S.w) :=
          mul_le_mul_of_nonneg_left h2 (div_pos S.hρ S.hw).le
      _ = 2 * S.ρ := by field_simp
  · refine S.norm_B_le i ((norm_sub_le _ _).trans ?_)
    change ‖y - S.x i‖ + ‖(S.fd i).φ y‖ ≤ 8 * S.w
    linarith
  · rw [F', h1]
    simp only [fd, map_smul]
    abel

/-- Phases 4–5 (the path `p → c → m`): within `ρ/10` of a point of the path. -/
theorem exists_path_of_four_six (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr₁ : 4 * S.w ≤ ‖y - S.x i‖) (hr₂ : ‖y - S.x i‖ ≤ 6 * S.w) :
    ∃ u ∈ path2 (S.p i) (S.c i) (S.m i), ‖S.F' i y - u‖ ≤ S.ρ / 10 := by
  have hB : ‖S.B i (y - S.x i)‖ ≤ S.ρ / 10 := S.norm_B_le i (by linarith [S.hw])
  rcases le_total ‖y - S.x i‖ (5 * S.w) with h5 | h5
  · have h := Data.finger_of_four_five S.hw (S.aff' i hr₂) hr₁ h5
    refine ⟨S.c i + ramp S.w (5 * S.w) ((S.fd i).rad y) • (S.m i - S.c i), Or.inr ?_, ?_⟩
    · rw [segment_eq_image']
      exact ⟨_, ⟨ramp_nonneg, ramp_le_one⟩, rfl⟩
    · rw [F', h]
      simpa [fd] using hB
  · have h := Data.finger_of_five_six S.hw (S.aff' i hr₂) h5
    refine ⟨S.p i + ramp S.w (6 * S.w) ((S.fd i).rad y) • (S.c i - S.p i), Or.inl ?_, ?_⟩
    · rw [segment_eq_image']
      exact ⟨_, ⟨ramp_nonneg, ramp_le_one⟩, rfl⟩
    · rw [F', h]
      simpa [fd] using hB

/-- Points of the path are at least `R` from `z₀` in the coordinate `axᵢ`. -/
theorem R_le_of_mem_path (i : Fin (q + 1)) {u : Fin d → ℝ}
    (hu : u ∈ path2 (S.p i) (S.c i) (S.m i)) : S.R ≤ |u (S.ax i) - S.z₀ (S.ax i)| := by
  rcases S.hpath i u hu with h | h
  · rw [h]
    simp [ev, abs_mul, S.abs_σ i, abs_of_pos S.hR]
  · exact h.le

/-- Values on the path are far from `z₀`. -/
theorem norm_sub_z₀_of_four_six (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr₁ : 4 * S.w ≤ ‖y - S.x i‖) (hr₂ : ‖y - S.x i‖ ≤ 6 * S.w) :
    S.R - S.ρ / 10 ≤ ‖S.F' i y - S.z₀‖ := by
  obtain ⟨u, hu, hd⟩ := exists_path_of_four_six i hr₁ hr₂
  have h1 := S.R_le_of_mem_path i hu
  have h2 := norm_le_pi_norm (u - S.z₀) (S.ax i)
  rw [Pi.sub_apply, Real.norm_eq_abs] at h2
  have := norm_sub_le_norm_sub_add_norm_sub u (S.F' i y) S.z₀
  rw [norm_sub_rev] at hd
  linarith

/-- Phase 3 values are far from `z₀`. -/
theorem norm_sub_z₀_of_three_four (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr₁ : 3 * S.w ≤ ‖y - S.x i‖) (hr₂ : ‖y - S.x i‖ ≤ 4 * S.w) :
    S.R - S.ρ / 10 ≤ ‖S.F' i y - S.z₀‖ := by
  obtain ⟨u, β, -, hβ, h⟩ := sub_z₀_of_three_four i hr₁ hr₂
  have hc : (S.F' i y - S.z₀) (S.ax i) = S.R * S.σ i + β (S.ax i) := by
    rw [h, Pi.add_apply, Pi.add_apply, embL_apply_of_forall_ne u fun k => S.he_ax i k,
      m_sub_apply, ite_eq_left rfl, add_zero]
  have h1 := norm_le_pi_norm (S.F' i y - S.z₀) (S.ax i)
  have h2 := norm_le_pi_norm β (S.ax i)
  rw [hc, Real.norm_eq_abs] at h1
  rw [Real.norm_eq_abs] at h2
  have h3 : |S.R * S.σ i| = S.R := by rw [abs_mul, S.abs_σ i, abs_of_pos S.hR, mul_one]
  have := abs_sub (S.R * S.σ i + β (S.ax i)) (β (S.ax i))
  rw [add_sub_cancel_right, h3] at this
  linarith

/-! ### Consequences -/

theorem ρ_le_R : S.ρ ≤ S.R / 100 := by linarith [S.hρR]

theorem F_far (j : Fin (q + 1)) {y : Fin (n j) → ℝ} (hy : y ∈ closedBall 0 1) :
    4 * S.R < ‖S.F j y - S.z₀‖ := by
  have := S.hFfar j y hy
  rw [mem_closedBall, dist_eq_norm, not_le] at this
  exact this

/-- Phase 1 values are within `2ρ` of `z₀`. -/
theorem norm_sub_z₀_of_le_two (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr : ‖y - S.x i‖ ≤ 2 * S.w) : ‖S.F' i y - S.z₀‖ ≤ 2 * S.ρ := by
  rw [sub_z₀_of_le_two i hr, norm_smul, Real.norm_eq_abs, abs_of_pos S.hρ, norm_model]
  have h1 := S.norm_o i
  have h2 : ‖S.w⁻¹ • (y - S.x i)‖ ≤ 2 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos S.hw, inv_mul_le_iff₀ S.hw]
    linarith
  have := max_le (h1.trans (by norm_num : (1 : ℝ) / 2 ≤ 2)) h2
  nlinarith [S.hρ]

/-- Phase 2 values are within `R + 3ρ` of `z₀`, and at least `2ρ − ρ/10` from it. -/
theorem norm_sub_z₀_of_two_three (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hr₁ : 2 * S.w ≤ ‖y - S.x i‖) (hr₂ : ‖y - S.x i‖ ≤ 3 * S.w) :
    2 * S.ρ - S.ρ / 10 ≤ ‖S.F' i y - S.z₀‖ ∧ ‖S.F' i y - S.z₀‖ ≤ S.R + 3 * S.ρ := by
  obtain ⟨τ, u, β, hτ0, hτ1, hu, hβ, h⟩ := sub_z₀_of_two_three i hr₁ hr₂
  have ha : ∀ k, ((1 - τ) • (S.m i - S.z₀) + τ • (S.ρ • S.o i)) (S.e i k) = 0 := fun k => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, m_sub_apply,
      ite_eq_right (S.he_ax i k), S.ho_e i k]
    simp
  refine ⟨?_, ?_⟩
  · have := norm_sub_le_of_embL (S.he i) _ β ha u
    rw [← h, hu] at this
    linarith
  · rw [h]
    have h1 : ‖(1 - τ) • (S.m i - S.z₀)‖ ≤ S.R := by
      rw [norm_smul, m_sub, norm_smul, norm_ev, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        S.abs_σ i, abs_of_pos S.hR, abs_of_nonneg (by linarith)]
      nlinarith [S.hR]
    have h2 := S.norm_τ_o i hτ0 hτ1
    have h3 : ‖embL (S.e i) u‖ = 2 * S.ρ := by rw [norm_embL (S.he i), hu]
    calc ‖(1 - τ) • (S.m i - S.z₀) + τ • (S.ρ • S.o i) + embL (S.e i) u + β‖
        ≤ ‖(1 - τ) • (S.m i - S.z₀)‖ + ‖τ • (S.ρ • S.o i)‖ + ‖embL (S.e i) u‖ + ‖β‖ := by
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add₃_le)
      _ ≤ S.R + 3 * S.ρ := by linarith [S.hρ]

/-- **Near `z₀`, only the model and the neck occur.** -/
theorem rad_le_three_of_near (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hy : y ∈ closedBall 0 1)
    (hz : ‖S.F' i y - S.z₀‖ < S.R / 2) : ‖y - S.x i‖ ≤ 3 * S.w := by
  have hρR := S.ρ_le_R
  have hR := S.hR
  rcases phases ‖y - S.x i‖ S.w with h | ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · linarith [S.hw]
  · exact h
  · have := norm_sub_z₀_of_three_four i h1 h2
    linarith
  · have := norm_sub_z₀_of_four_six i h1 (by linarith [S.hw])
    linarith
  · have := norm_sub_z₀_of_four_six i (by linarith [S.hw]) h2
    linarith
  · rw [S.F'_of_ge i h] at hz
    have := S.F_far i hy
    linarith

/-- The coordinate `ax 0` of the values of sheet `0` near `z₀`. -/
theorem coord_zero {y : Fin (n 0) → ℝ} (hr : ‖y - S.x 0‖ ≤ 3 * S.w) :
    S.ρ / 2 - S.ρ / 10 ≤ |(S.F' 0 y - S.z₀) (S.ax 0)| := by
  have hρR := S.ρ_le_R
  have hσo : S.o 0 (S.ax 0) = S.σ 0 / 2 := by
    obtain ⟨h1, -⟩ := S.ho_ax' 0
    have hs2 : S.σ 0 * S.σ 0 = 1 := by rcases S.hσ 0 with h | h <;> rw [h] <;> norm_num
    have hso : S.σ 0 * S.o 0 (S.ax 0) = 1 / 2 := by
      rw [← abs_of_nonneg h1, abs_mul, S.abs_σ 0, one_mul, S.ho0]
    calc S.o 0 (S.ax 0) = (S.σ 0 * S.σ 0) * S.o 0 (S.ax 0) := by rw [hs2, one_mul]
      _ = S.σ 0 * (S.σ 0 * S.o 0 (S.ax 0)) := by ring
      _ = S.σ 0 / 2 := by rw [hso]; ring
  rcases le_total ‖y - S.x 0‖ (2 * S.w) with h | h
  · rw [sub_z₀_of_le_two 0 h, Pi.smul_apply, Pi.add_apply,
      embL_apply_of_forall_ne _ fun k => S.he_ax 0 k, add_zero, hσo, smul_eq_mul, abs_mul,
      abs_of_pos S.hρ, abs_div, S.abs_σ 0]
    linarith [S.hρ]
  · obtain ⟨τ, u, β, hτ0, hτ1, -, hβ, hh⟩ := sub_z₀_of_two_three 0 h hr
    have hc : (S.F' 0 y - S.z₀) (S.ax 0) = S.σ 0 * ((1 - τ) * S.R + τ * (S.ρ / 2)) +
        β (S.ax 0) := by
      rw [hh, Pi.add_apply, Pi.add_apply, embL_apply_of_forall_ne _ fun k => S.he_ax 0 k,
        add_zero, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, m_sub_apply,
        ite_eq_left rfl, hσo, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have h2 := norm_le_pi_norm β (S.ax 0)
    rw [Real.norm_eq_abs] at h2
    have h3 : |S.σ 0 * ((1 - τ) * S.R + τ * (S.ρ / 2))| = (1 - τ) * S.R + τ * (S.ρ / 2) := by
      rw [abs_mul, S.abs_σ 0, one_mul, abs_of_nonneg (by nlinarith [S.hR, S.hρ])]
    have h4 : S.ρ / 2 ≤ (1 - τ) * S.R + τ * (S.ρ / 2) := by nlinarith [S.hR, S.hρ]
    have := abs_sub (S.σ 0 * ((1 - τ) * S.R + τ * (S.ρ / 2)) + β (S.ax 0)) (β (S.ax 0))
    rw [add_sub_cancel_right, h3] at this
    rw [hc]
    linarith

/-- The coordinate `ax 0` of the values of sheet `1` near `z₀` is small. -/
theorem coord_one {y : Fin (n 1) → ℝ} (hr : ‖y - S.x 1‖ ≤ 3 * S.w) :
    |(S.F' 1 y - S.z₀) (S.ax 0)| ≤ S.ρ / 10 := by
  have ho : S.o 1 (S.ax 0) = 0 := S.ho_ax 1 _ (Ne.symm S.hax01)
  rcases le_total ‖y - S.x 1‖ (2 * S.w) with h | h
  · rw [sub_z₀_of_le_two 1 h, Pi.smul_apply, Pi.add_apply, embL_apply_of_forall_ne _ S.he1,
      ho, add_zero, smul_zero, abs_zero]
    linarith [S.hρ]
  · obtain ⟨τ, u, β, -, -, -, hβ, hh⟩ := sub_z₀_of_two_three 1 h hr
    have hc : (S.F' 1 y - S.z₀) (S.ax 0) = β (S.ax 0) := by
      rw [hh, Pi.add_apply, Pi.add_apply, embL_apply_of_forall_ne _ S.he1, add_zero,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, m_sub_apply,
        ite_eq_right (Ne.symm S.hax01), ho]
      simp
    rw [hc, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm β _).trans hβ

/-- **`F'ᵢ⁻¹(D)` is the sub-cube `closedBall xᵢ w`.** -/
theorem mem_D_iff (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hy : y ∈ closedBall 0 1) :
    S.F' i y ∈ closedBall S.z₀ S.ρ ↔ y ∈ closedBall (S.x i) S.w := by
  have hρR := S.ρ_le_R
  have hR := S.hR
  rw [mem_closedBall, dist_eq_norm, mem_closedBall, dist_eq_norm]
  constructor
  · intro hz
    by_contra hy'
    push Not at hy'
    rcases phases ‖y - S.x i‖ S.w with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · rw [sub_z₀_of_le_two i h, norm_smul, Real.norm_eq_abs, abs_of_pos S.hρ, norm_model] at hz
      have : 1 < ‖S.w⁻¹ • (y - S.x i)‖ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos S.hw, lt_inv_mul_iff₀ S.hw]
        linarith
      have := lt_of_lt_of_le this (le_max_right ‖S.o i‖ _)
      nlinarith [S.hρ]
    · have := (norm_sub_z₀_of_two_three i h1 h2).1
      linarith [S.hρ]
    · have := norm_sub_z₀_of_three_four i h1 h2
      linarith [S.hρ]
    · have := norm_sub_z₀_of_four_six i h1 (by linarith [S.hw])
      linarith [S.hρ]
    · have := norm_sub_z₀_of_four_six i (by linarith [S.hw]) h2
      linarith [S.hρ]
    · rw [S.F'_of_ge i h] at hz
      have := S.F_far i hy
      linarith [S.hρ]
  · intro h
    rw [sub_z₀_of_le_two i (by linarith [S.hw]), norm_smul, Real.norm_eq_abs, abs_of_pos S.hρ,
      norm_model]
    have h1 : ‖S.w⁻¹ • (y - S.x i)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos S.hw, inv_mul_le_iff₀ S.hw]
      linarith
    have := max_le ((S.norm_o i).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) h1
    nlinarith [S.hρ]

/-- **Values on the finger lie in the open unit ball.** -/
theorem mem_ball_of_lt (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hr : ‖y - S.x i‖ < 6 * S.w) :
    S.F' i y ∈ ball 0 1 := by
  have hρR := S.ρ_le_R
  have hR := S.hR
  have hnear : ‖S.F' i y - S.z₀‖ ≤ 4 * S.R → S.F' i y ∈ ball 0 1 := fun h =>
    S.hball4 (by rw [mem_closedBall, dist_eq_norm]; exact h)
  rcases phases ‖y - S.x i‖ S.w with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · have := norm_sub_z₀_of_le_two i h
    exact hnear (by linarith)
  · have := (norm_sub_z₀_of_two_three i h1 h2).2
    exact hnear (by linarith)
  · obtain ⟨u, β, hu, hβ, hh⟩ := sub_z₀_of_three_four i h1 h2
    refine hnear ?_
    rw [hh]
    have h3 : ‖S.m i - S.z₀‖ = S.R := by
      rw [m_sub, norm_smul, norm_ev, Real.norm_eq_abs, abs_mul, S.abs_σ i, abs_of_pos S.hR]
      ring
    have := norm_add₃_le (a := S.m i - S.z₀) (b := embL (S.e i) u) (c := β)
    rw [norm_embL (S.he i)] at this
    linarith
  · obtain ⟨u, hu, hd⟩ := exists_path_of_four_six i h1 (by linarith [S.hw])
    exact S.hpath_ball i u hu (by rw [mem_closedBall, dist_eq_norm]; linarith [S.hη, S.hρ])
  · obtain ⟨u, hu, hd⟩ := exists_path_of_four_six i (by linarith [S.hw]) h2
    exact S.hpath_ball i u hu (by rw [mem_closedBall, dist_eq_norm]; linarith [S.hη, S.hρ])
  · linarith

/-- **Far from `z₀`, a value of `F'ᵢ` is a value of `Fᵢ` or within `5ρ` of the path `Γᵢ`.** -/
theorem far_cases (i : Fin (q + 1)) {y : Fin (n i) → ℝ} (hy : y ∈ closedBall 0 1)
    (hz : S.R / 2 ≤ ‖S.F' i y - S.z₀‖) :
    S.F' i y ∈ S.F i '' closedBall 0 1 ∨ ∃ u ∈ S.Gp i, dist (S.F' i y) u ≤ 5 * S.ρ := by
  have hρR := S.ρ_le_R
  have hR := S.hR
  have hρ0 := S.hρ
  rcases le_total (6 * S.w) ‖y - S.x i‖ with h | h
  · exact Or.inl ⟨y, hy, (S.F'_of_ge i h).symm⟩
  right
  -- the domain is not a point
  have hn : n i ≠ 0 := by
    intro hn0
    have : IsEmpty (Fin (n i)) := by rw [hn0]; exact Fin.isEmpty'
    have hyx : y = S.x i := Subsingleton.elim _ _
    have := norm_sub_z₀_of_le_two i (y := y) (by rw [hyx, sub_self, norm_zero]; linarith [S.hw])
    linarith
  have hΓ := S.hΓ i hn
  rcases phases ‖y - S.x i‖ S.w with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h'
  · have := norm_sub_z₀_of_le_two i h'
    linarith
  · obtain ⟨τ, u, β, hτ0, hτ1, hu, hβ, hh⟩ := sub_z₀_of_two_three i h1 h2
    -- the point `z₀ + (1 − τ)(m − z₀)` on the radial segment
    set v := S.z₀ + (1 - τ) • (S.m i - S.z₀) with hv
    have hdist : ‖S.F' i y - v‖ ≤ 3 * S.ρ := by
      have : S.F' i y - v = τ • (S.ρ • S.o i) + embL (S.e i) u + β := by
        rw [hv, ← sub_sub, hh]; abel
      rw [this]
      have h2' := S.norm_τ_o i hτ0 hτ1
      have := norm_add₃_le (a := τ • (S.ρ • S.o i)) (b := embL (S.e i) u) (c := β)
      rw [norm_embL (S.he i), hu] at this
      linarith
    have hvz : ‖v - S.z₀‖ = (1 - τ) * S.R := by
      rw [hv, add_sub_cancel_left, norm_smul, m_sub, norm_smul, norm_ev, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, S.abs_σ i, abs_of_pos S.hR, abs_of_nonneg (by linarith)]
      ring
    have hs : 1 / 4 ≤ 1 - τ := by
      have := norm_sub_le_norm_sub_add_norm_sub (S.F' i y) v S.z₀
      nlinarith
    refine ⟨v, hΓ (Or.inr ?_), by rw [dist_eq_norm]; linarith⟩
    -- `v` lies on the segment from `z₀ + (R/4) σ e` to `m`
    refine ⟨(1 - (1 - τ - 1 / 4) / (3 / 4)), (1 - τ - 1 / 4) / (3 / 4), by
      rw [sub_nonneg, div_le_one (by norm_num)]; linarith, by
      apply div_nonneg <;> linarith, by ring, ?_⟩
    rw [hv, m_sub]
    simp only [smul_add, smul_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨u, β, hu, hβ, hh⟩ := sub_z₀_of_three_four i h1 h2
    refine ⟨S.m i, hΓ (Or.inl (Or.inr (right_mem_segment ℝ _ _))), ?_⟩
    rw [dist_eq_norm, show S.F' i y - S.m i = embL (S.e i) u + β by
      rw [← sub_sub_sub_cancel_right (S.F' i y) (S.m i) S.z₀, hh]; abel]
    have := norm_add_le (embL (S.e i) u) β
    rw [norm_embL (S.he i)] at this
    linarith
  · obtain ⟨u, hu, hd⟩ := exists_path_of_four_six i h1 (by linarith [S.hw])
    exact ⟨u, hΓ (Or.inl hu), by rw [dist_eq_norm]; linarith⟩
  · obtain ⟨u, hu, hd⟩ := exists_path_of_four_six i (by linarith [S.hw]) h2
    exact ⟨u, hΓ (Or.inl hu), by rw [dist_eq_norm]; linarith⟩
  · obtain ⟨u, hu, hd⟩ := exists_path_of_four_six i (by linarith [S.hw]) h
    exact ⟨u, hΓ (Or.inl hu), by rw [dist_eq_norm]; linarith⟩

/-- **Properness of the new sheets.** -/
theorem proper (i : Fin (q + 1)) {y : Fin (n i) → ℝ}
    (hF : S.F i y ∈ closedBall 0 1 ∧ (S.F i y ∈ sphere 0 1 ↔ y ∈ sphere 0 1)) :
    S.F' i y ∈ closedBall 0 1 ∧ (S.F' i y ∈ sphere 0 1 ↔ y ∈ sphere 0 1) := by
  rcases le_or_gt (6 * S.w) ‖y - S.x i‖ with h | h
  · rw [S.F'_of_ge i h]
    exact hF
  · have h1 := mem_ball_of_lt i h
    have h2 : y ∈ ball (0 : Fin (n i) → ℝ) 1 :=
      S.hxball i (mem_closedBall_iff_norm.2 h.le)
    refine ⟨ball_subset_closedBall h1, ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · rw [mem_sphere_zero_iff_norm] at h3
      rw [mem_ball_zero_iff] at h1
      linarith
    · rw [mem_sphere_zero_iff_norm] at h3
      rw [mem_ball_zero_iff] at h2
      linarith

/-- **The new family is `r`-fold free.** -/
theorem rFoldFree (hFc : ∀ i, ∀ y ∈ closedBall (0 : Fin (n i) → ℝ) 1,
      S.F i y ∈ closedBall 0 1 ∧ (S.F i y ∈ sphere 0 1 ↔ y ∈ sphere 0 1))
    (x : ∀ i, Fin (n i) → ℝ) (hx : ∀ i, x i ∈ closedBall (0 : Fin (n i) → ℝ) 1) :
    ∃ i j, S.F' i (x i) ≠ S.F' j (x j) := by
  by_contra hcon
  push Not at hcon
  have hρ0 := S.hρ
  set z := S.F' 0 (x 0) with hz
  have hzi : ∀ i, S.F' i (x i) = z := fun i => hcon i 0
  have hzB : z ∈ closedBall (0 : Fin d → ℝ) 1 := (proper 0 (hFc 0 _ (hx 0))).1
  rcases lt_or_ge ‖z - S.z₀‖ (S.R / 2) with hnear | hfar
  · have h0 := rad_le_three_of_near 0 (hx 0) hnear
    have h1 := rad_le_three_of_near 1 (hx 1) (by rw [hzi 1]; exact hnear)
    have c0 := coord_zero h0
    have c1 := coord_one h1
    rw [hzi 1] at c1
    linarith
  · obtain ⟨j, hj⟩ := S.hG z hzB hfar
    rcases far_cases j (hx j) (by rw [hzi j]; exact hfar) with ⟨y, hy, hyz⟩ | ⟨u, hu, hd⟩
    · have := hj z (Or.inl ⟨y, hy, by rw [hyz, hzi j]⟩)
      rw [dist_self] at this
      linarith [S.hμ]
    · rw [hzi j] at hd
      have := hj u (Or.inr hu)
      linarith [S.hμ]

end Setup

end TopComb.MW.L4.Finger
