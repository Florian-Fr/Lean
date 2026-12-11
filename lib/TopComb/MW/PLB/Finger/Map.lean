module

public import TopComb.PLTop.PLKit.PLOps
public import TopComb.PLTop.PLKit.Polygon

@[expose] public section

/-!
# The finger map (`FingerStmt`)

A sheet `f : ℝⁿ → ℝᵈ` that is affine near a base point `x₀`, `f x = p + B (x − x₀)`, is replaced
near `x₀` by a **finger**: with `y = x − x₀`, `r = ‖y‖` (sup norm) and a width `w > 0`,

`finger f x = f x + τa(r) (c − p) + τb(r) (m − c) + τ₂(r) (z + ρ o − m) + M (clamp_{g(r)} y)`,

where `M = (ρ/w) Λ − B`, the ramps `τa, τb, τ₂` drop from `1` to `0` on `[5w, 6w]`, `[4w, 5w]`,
`[2w, 3w]`, the clamp radius `g = 2w · ramp` drops from `2w` to `0` on `[3w, 4w]`, and `clamp_g`
clamps each coordinate to `[−g, g]`. It is PL whenever `f` is (all terms are PL scalars times
constant vectors), and equals `f` for `r ≥ 6w`. In the affine region its phases are
(`TopComb.MW.L4.Finger.finger_of_le_two`, …):
* `r ≤ 2w`: the **model** `z + ρ (o + Λ (y / w))`;
* `2w ≤ r ≤ 3w`: `z + (1 − τ₂)(m − z) + τ₂ ρ o + (ρ/w) Λ φ + B (y − φ)`, `‖φ‖ = 2w` (the neck from
  `z` to `m`);
* `3w ≤ r ≤ 4w`: `m + (ρ/w) Λ φ + B (y − φ)`, `‖φ‖ ≤ 2w` (the neck closes);
* `4w ≤ r ≤ 5w`: `c + τb (m − c) + B y`; `5w ≤ r ≤ 6w`: `p + τa (c − p) + B y` (the two segments
  of the path `p → c → m`).
-/

noncomputable section

namespace TopComb.MW.L4.Finger

open Set Metric TopComb

/-! ### Ramps and clamps -/

/-- The ramp: `1` on `(−∞, a − w]`, `0` on `[a, ∞)`, affine in between. -/
def ramp (w a r : ℝ) : ℝ := max 0 (min 1 ((a - r) / w))

variable {w a r : ℝ}

theorem ramp_nonneg : 0 ≤ ramp w a r := le_max_left _ _

theorem ramp_le_one : ramp w a r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_of_le (hw : 0 < w) (h : r ≤ a - w) : ramp w a r = 1 := by
  have : 1 ≤ (a - r) / w := by rw [le_div_iff₀ hw]; linarith
  simp [ramp, min_eq_left this]

theorem ramp_of_ge (hw : 0 < w) (h : a ≤ r) : ramp w a r = 0 := by
  have : (a - r) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  simp [ramp, min_eq_right (this.trans zero_le_one), this]

theorem isPiecewiseAffineOn_ramp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {S : Set E} {φ : E → ℝ} (hφ : TauCeti.IsPiecewiseAffineOn φ S) (w a : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x => ramp w a (φ x)) S := by
  have h1 : TauCeti.IsPiecewiseAffineOn (fun x => (a - φ x) / w) S := by
    have := ((TauCeti.isPiecewiseAffineOn_const a S).sub hφ).clm_comp
      (w⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    refine this.congr fun x _ => ?_
    simp [div_eq_inv_mul]
  exact (TauCeti.isPiecewiseAffineOn_const 0 S).max
    ((TauCeti.isPiecewiseAffineOn_const 1 S).min h1)

/-- The coordinatewise clamp of `y` to `[−g, g]`. -/
def clampVec {n : ℕ} (g : ℝ) (y : Fin n → ℝ) : Fin n → ℝ := fun k => clampS g (y k)

theorem clampVec_of_norm_le {n : ℕ} {g : ℝ} {y : Fin n → ℝ} (h : ‖y‖ ≤ g) : clampVec g y = y :=
  funext fun k => clampS_of_abs_le ((Real.norm_eq_abs _ ▸ norm_le_pi_norm y k).trans h)

theorem abs_clampS_le_left {g x : ℝ} (hg : 0 ≤ g) : |clampS g x| ≤ g := by
  unfold clampS
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem norm_clampVec_le {n : ℕ} {g : ℝ} (hg : 0 ≤ g) (y : Fin n → ℝ) : ‖clampVec g y‖ ≤ g :=
  (pi_norm_le_iff_of_nonneg hg).2 fun k => by
    rw [Real.norm_eq_abs]
    exact abs_clampS_le_left hg

theorem norm_clampVec_le_norm {n : ℕ} {g : ℝ} (hg : 0 ≤ g) (y : Fin n → ℝ) :
    ‖clampVec g y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    rw [Real.norm_eq_abs]
    exact (abs_clampS_le hg).trans (Real.norm_eq_abs (y k) ▸ norm_le_pi_norm y k)

theorem abs_clampS_eq {g : ℝ} (hg : 0 ≤ g) (x : ℝ) : |clampS g x| = min |x| g := by
  unfold clampS
  rcases le_total 0 x with hx | hx
  · rcases le_total x g with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg hx, min_eq_left h]
    · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg hg, abs_of_nonneg hx,
        min_eq_right h]
  · rw [min_eq_left (hx.trans hg), abs_of_nonpos hx]
    rcases le_total (-g) x with h | h
    · rw [max_eq_right h, abs_of_nonpos hx, min_eq_left (by linarith)]
    · rw [max_eq_left h, abs_neg, abs_of_nonneg hg, min_eq_right (by linarith)]

/-- If `g ≤ ‖y‖`, the clamp has norm exactly `g`. -/
theorem norm_clampVec_of_le {n : ℕ} {g : ℝ} (hg : 0 ≤ g) {y : Fin n → ℝ} (h : g ≤ ‖y‖) :
    ‖clampVec g y‖ = g := by
  refine le_antisymm (norm_clampVec_le hg y) ?_
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · rw [Subsingleton.elim y 0, norm_zero] at h
    exact (le_antisymm h hg).symm ▸ norm_nonneg _
  · obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |y k|)
      Finset.univ_nonempty
    have hyk : ‖y‖ ≤ |y k| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
        rw [Real.norm_eq_abs]
        exact hk j (Finset.mem_univ _)
    have := norm_le_pi_norm (clampVec g y) k
    rw [Real.norm_eq_abs] at this
    calc g = min |y k| g := (min_eq_right (h.trans hyk)).symm
      _ = |clampVec g y k| := (abs_clampS_eq hg _).symm
      _ ≤ _ := this

/-! ### The finger -/

/-- The data of a finger: base point `x₀`, the affine germ `p + B (x − x₀)`, the path
`p → c → m → z`, the model `z + ρ (o + Λ (· / w))`, and the width `w`. -/
structure Data (n d : ℕ) where
  /-- the base point -/
  x₀ : Fin n → ℝ
  /-- `f x₀` -/
  p : Fin d → ℝ
  /-- the linear part of `f` at `x₀` -/
  B : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)
  /-- the corner of the path -/
  c : Fin d → ℝ
  /-- the end of the path -/
  m : Fin d → ℝ
  /-- the centre of the target cube -/
  z : Fin d → ℝ
  /-- the offset of the model -/
  o : Fin d → ℝ
  /-- the linear part of the model -/
  Λ : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)
  /-- the radius of the target cube -/
  ρ : ℝ
  /-- the width of the finger -/
  w : ℝ

namespace Data

variable {n d : ℕ} (D : Data n d)

/-- The correction `M = (ρ/w) Λ − B`. -/
def M : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ) := (D.ρ / D.w) • D.Λ - D.B

/-- The radius `‖x − x₀‖`. -/
def rad (x : Fin n → ℝ) : ℝ := ‖x - D.x₀‖

/-- The clamp of `x − x₀` at the radius `g = 2w · ramp`. -/
def φ (x : Fin n → ℝ) : Fin n → ℝ :=
  clampVec (2 * D.w * ramp D.w (4 * D.w) (D.rad x)) (x - D.x₀)

/-- **The finger** of `f`. -/
def finger (f : (Fin n → ℝ) → Fin d → ℝ) (x : Fin n → ℝ) : Fin d → ℝ :=
  f x + ramp D.w (6 * D.w) (D.rad x) • (D.c - D.p) + ramp D.w (5 * D.w) (D.rad x) • (D.m - D.c) +
    ramp D.w (3 * D.w) (D.rad x) • (D.z + D.ρ • D.o - D.m) + D.M (D.φ x)

theorem isPiecewiseAffineOn_rad (S : Set (Fin n → ℝ)) :
    TauCeti.IsPiecewiseAffineOn D.rad S := by
  have hA := TauCeti.isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin n → ℝ) D.x₀) S
  refine ((isPL_norm n).comp hA (mapsTo_univ _ _)).congr fun x _ => ?_
  simp [rad]

theorem M_φ (x : Fin n → ℝ) :
    D.M (D.φ x) = ∑ k : Fin n, D.φ x k • D.M (Pi.single k 1) := by
  conv_lhs => rw [show D.φ x = ∑ k : Fin n, D.φ x k • Pi.single k (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem isPiecewiseAffineOn_finger {f : (Fin n → ℝ) → Fin d → ℝ} {S : Set (Fin n → ℝ)}
    (hf : TauCeti.IsPiecewiseAffineOn f S) : TauCeti.IsPiecewiseAffineOn (D.finger f) S := by
  have hr := D.isPiecewiseAffineOn_rad S
  have hφ : ∀ k, TauCeti.IsPiecewiseAffineOn (fun x => D.φ x k) S := fun k => by
    have hg := (isPiecewiseAffineOn_ramp hr D.w (4 * D.w)).clm_comp
      ((2 * D.w) • ContinuousLinearMap.id ℝ ℝ)
    have hc := (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).toContinuousAffineMap)
        S).sub (TauCeti.isPiecewiseAffineOn_const (D.x₀ k) S)
    refine (hg.clampS hc).congr fun x _ => ?_
    simp [φ, clampVec]
  have hsum := TauCeti.IsPiecewiseAffineOn.finset_sum Finset.univ
    (fun k _ => (hφ k).smul_const (D.M (Pi.single k 1)))
  refine ((((hf.vadd ((isPiecewiseAffineOn_ramp hr D.w (6 * D.w)).smul_const (D.c - D.p))).vadd
    ((isPiecewiseAffineOn_ramp hr D.w (5 * D.w)).smul_const (D.m - D.c))).vadd
    ((isPiecewiseAffineOn_ramp hr D.w (3 * D.w)).smul_const (D.z + D.ρ • D.o - D.m))).vadd
    hsum).congr fun x _ => ?_
  rw [finger, M_φ]

/-! ### Phases -/

variable {D}

theorem finger_of_ge (hw : 0 < D.w) (f : (Fin n → ℝ) → Fin d → ℝ) {x : Fin n → ℝ}
    (hx : 6 * D.w ≤ D.rad x) : D.finger f x = f x := by
  have hφ : D.φ x = 0 := by
    simp only [φ, ramp_of_ge hw (show 4 * D.w ≤ D.rad x by linarith), mul_zero]
    funext k
    exact clampS_zero_left _
  simp [finger, ramp_of_ge hw hx, ramp_of_ge hw (show 5 * D.w ≤ D.rad x by linarith),
    ramp_of_ge hw (show 3 * D.w ≤ D.rad x by linarith), hφ]

/-- In the affine region: `finger f = p + B y + τa (c − p) + τb (m − c) + τ₂ (z + ρ o − m)
+ (ρ/w) Λ φ − B φ`. -/
theorem finger_eq {f : (Fin n → ℝ) → Fin d → ℝ} (x : Fin n → ℝ)
    (hf : f x = D.p + D.B (x - D.x₀)) :
    D.finger f x = D.p + D.B (x - D.x₀) + ramp D.w (6 * D.w) (D.rad x) • (D.c - D.p) +
      ramp D.w (5 * D.w) (D.rad x) • (D.m - D.c) +
      ramp D.w (3 * D.w) (D.rad x) • (D.z + D.ρ • D.o - D.m) +
      (D.ρ / D.w) • D.Λ (D.φ x) - D.B (D.φ x) := by
  rw [finger, hf, M]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply]
  abel

/-- **Phase 1 (the model)**, `r ≤ 2w`: `finger f x = z + ρ (o + Λ (y / w))`. -/
theorem finger_of_le_two (hw : 0 < D.w) {f : (Fin n → ℝ) → Fin d → ℝ} {x : Fin n → ℝ}
    (hf : f x = D.p + D.B (x - D.x₀)) (hx : D.rad x ≤ 2 * D.w) :
    D.finger f x = D.z + D.ρ • (D.o + D.Λ (D.w⁻¹ • (x - D.x₀))) := by
  have hφ : D.φ x = x - D.x₀ := by
    simp only [φ, ramp_of_le hw (show D.rad x ≤ 4 * D.w - D.w by linarith), mul_one]
    exact clampVec_of_norm_le hx
  rw [finger_eq x hf, ramp_of_le hw (show D.rad x ≤ 6 * D.w - D.w by linarith),
    ramp_of_le hw (show D.rad x ≤ 5 * D.w - D.w by linarith),
    ramp_of_le hw (show D.rad x ≤ 3 * D.w - D.w by linarith), hφ, map_smul, smul_add,
    smul_smul, div_eq_mul_inv]
  simp only [one_smul]
  abel

/-- **Phase 2 (the neck)**, `2w ≤ r ≤ 3w`. -/
theorem finger_of_two_three (hw : 0 < D.w) {f : (Fin n → ℝ) → Fin d → ℝ} {x : Fin n → ℝ}
    (hf : f x = D.p + D.B (x - D.x₀)) (hx₁ : 2 * D.w ≤ D.rad x) (hx₂ : D.rad x ≤ 3 * D.w) :
    D.finger f x = D.z + (1 - ramp D.w (3 * D.w) (D.rad x)) • (D.m - D.z) +
      ramp D.w (3 * D.w) (D.rad x) • (D.ρ • D.o) + (D.ρ / D.w) • D.Λ (D.φ x) +
      D.B (x - D.x₀ - D.φ x) ∧ ‖D.φ x‖ = 2 * D.w := by
  refine ⟨?_, ?_⟩
  · rw [finger_eq x hf, ramp_of_le hw (show D.rad x ≤ 6 * D.w - D.w by linarith),
      ramp_of_le hw (show D.rad x ≤ 5 * D.w - D.w by linarith)]
    simp only [map_sub, one_smul, sub_smul, smul_sub, smul_add]
    abel
  · simp only [φ, ramp_of_le hw (show D.rad x ≤ 4 * D.w - D.w by linarith), mul_one]
    exact norm_clampVec_of_le (by linarith) hx₁

/-- **Phase 3 (the neck closes)**, `3w ≤ r ≤ 4w`. -/
theorem finger_of_three_four (hw : 0 < D.w) {f : (Fin n → ℝ) → Fin d → ℝ} {x : Fin n → ℝ}
    (hf : f x = D.p + D.B (x - D.x₀)) (hx₁ : 3 * D.w ≤ D.rad x) (hx₂ : D.rad x ≤ 4 * D.w) :
    D.finger f x = D.m + (D.ρ / D.w) • D.Λ (D.φ x) + D.B (x - D.x₀ - D.φ x) ∧
      ‖D.φ x‖ ≤ 2 * D.w := by
  refine ⟨?_, ?_⟩
  · rw [finger_eq x hf, ramp_of_le hw (show D.rad x ≤ 6 * D.w - D.w by linarith),
      ramp_of_le hw (show D.rad x ≤ 5 * D.w - D.w by linarith), ramp_of_ge hw hx₁]
    simp only [map_sub, one_smul, zero_smul]
    abel
  · have := norm_clampVec_le (n := n) (g := 2 * D.w * ramp D.w (4 * D.w) (D.rad x))
      (mul_nonneg (by linarith) ramp_nonneg) (x - D.x₀)
    exact this.trans (mul_le_of_le_one_right (by linarith) ramp_le_one)

/-- **Phase 4 (the second segment)**, `4w ≤ r ≤ 5w`. -/
theorem finger_of_four_five (hw : 0 < D.w) {f : (Fin n → ℝ) → Fin d → ℝ} {x : Fin n → ℝ}
    (hf : f x = D.p + D.B (x - D.x₀)) (hx₁ : 4 * D.w ≤ D.rad x) (hx₂ : D.rad x ≤ 5 * D.w) :
    D.finger f x = D.c + ramp D.w (5 * D.w) (D.rad x) • (D.m - D.c) + D.B (x - D.x₀) := by
  have hφ : D.φ x = 0 := by
    simp only [φ, ramp_of_ge hw hx₁, mul_zero]
    funext k
    exact clampS_zero_left _
  rw [finger_eq x hf, ramp_of_le hw (show D.rad x ≤ 6 * D.w - D.w by linarith),
    ramp_of_ge hw (show 3 * D.w ≤ D.rad x by linarith), hφ]
  simp only [one_smul, zero_smul, map_zero, smul_zero, sub_zero, add_zero]
  abel

/-- **Phase 5 (the first segment)**, `5w ≤ r ≤ 6w`. -/
theorem finger_of_five_six (hw : 0 < D.w) {f : (Fin n → ℝ) → Fin d → ℝ} {x : Fin n → ℝ}
    (hf : f x = D.p + D.B (x - D.x₀)) (hx₁ : 5 * D.w ≤ D.rad x) :
    D.finger f x = D.p + ramp D.w (6 * D.w) (D.rad x) • (D.c - D.p) + D.B (x - D.x₀) := by
  have hφ : D.φ x = 0 := by
    simp only [φ, ramp_of_ge hw (show 4 * D.w ≤ D.rad x by linarith), mul_zero]
    funext k
    exact clampS_zero_left _
  rw [finger_eq x hf, ramp_of_ge hw hx₁, ramp_of_ge hw (show 3 * D.w ≤ D.rad x by linarith), hφ]
  simp only [zero_smul, map_zero, smul_zero, sub_zero, add_zero]
  abel

end Data


end TopComb.MW.L4.Finger
