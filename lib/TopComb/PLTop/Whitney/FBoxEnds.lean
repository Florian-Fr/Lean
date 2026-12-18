module

public import TopComb.PLTop.Whitney.FBox
public import TopComb.PLTop.Whitney.EndFrame
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Topology.PL.Lipschitz

@[expose] public section

/-!
# The box of `F` with its end frames

`exists_fbox_ends` combines the box of `F` (`exists_fbox`, `PLTop/Whitney/FBox.lean`) with the
end frame `Q` of `exists_end_frame` (`PLTop/Whitney/EndFrame.lean`). The box is the chart
`fchart t w = bend (a + t d₁ + slice Q d₁ (ρ t) w)`, `d₁ = 2 (c - a)`, for `t ∈ [-T, 1 + T]` and
`‖w‖ ≤ ε₁`; `F (fchart t w) = F (fchart t 0) + D t w`. Near the ends it is affine:
`F (fchart t w) = F a + P₀ (-t, w)` near `t = 0` and `F (fchart t w) = F b + P₁ (t - 1, w)` near
`t = 1`, with `P₀ = AFX [d₁ | Q] R` and `P₁ = AFY L [d₁ | Q]` (`L` the linear part of the bend),
and both have positive block determinants against the sheets of `G`. These are the end frames
of the slab along `G` (`InjMove.exists_slab`, `PLTop/Whitney/Slab.lean`). If `F` is injective on
`U`, short secants of the core arc `F (fchart t 0)` are transverse to `D t`.
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

variable {p' d : ℕ}

/-- The chart of the box of `F`. -/
def fchart (a c b ℓ : Fin (p' + 1) → ℝ) (Q : Matrix (Fin (p' + 1)) (Fin p') ℝ)
    (ρ : ℝ → Fin p' → ℝ) (t : ℝ) (w : Fin p' → ℝ) : Fin (p' + 1) → ℝ :=
  GBase.bend a (b - (2 : ℝ) • c + a) ℓ
    (a + t • ((2 : ℝ) • (c - a)) + WallBox.slice Q ((2 : ℝ) • (c - a)) (ρ t) w)

/-- The linear part of the bend on its far side, as a matrix. -/
def bendMat (w ℓ : Fin (p' + 1) → ℝ) : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ :=
  1 + replicateCol Unit ((2 : ℝ) • w) * replicateRow Unit ℓ

theorem bendMat_mulVec (w ℓ v : Fin (p' + 1) → ℝ) :
    bendMat w ℓ *ᵥ v = v + (2 * (ℓ ⬝ᵥ v)) • w := by
  rw [bendMat, add_mulVec, one_mulVec, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct, replicateCol, replicateRow]
  ring

theorem det_bendMat {w ℓ : Fin (p' + 1) → ℝ} (h : ℓ ⬝ᵥ w = 0) : (bendMat w ℓ).det = 1 := by
  rw [bendMat, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, h, smul_zero,
    add_zero]

theorem slice_smul {n : ℕ} (Q : Matrix (Fin (p' + 1)) (Fin n) ℝ) (e : Fin (p' + 1) → ℝ)
    (ρ : Fin n → ℝ) (r : ℝ) (y : Fin n → ℝ) :
    r • WallBox.slice Q e ρ y = WallBox.slice Q e ρ (r • y) := by
  simp only [WallBox.slice, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_add, smul_smul]

theorem slice_zero {n : ℕ} (Q : Matrix (Fin (p' + 1)) (Fin n) ℝ) (e : Fin (p' + 1) → ℝ)
    (ρ : Fin n → ℝ) : WallBox.slice Q e ρ 0 = 0 := by
  simp [WallBox.slice]

theorem slice_of_zero {n : ℕ} (Q : Matrix (Fin (p' + 1)) (Fin n) ℝ) (e : Fin (p' + 1) → ℝ)
    (y : Fin n → ℝ) : WallBox.slice Q e 0 y = Q *ᵥ y := by
  simp [WallBox.slice]

set_option maxHeartbeats 1000000 in
/-- **The box of `F` with its end frames.** -/
theorem exists_fbox_ends {q : ℕ} (hpq : p' + 1 + q = d) (hp : 1 ≤ p')
    {F : (Fin (p' + 1) → ℝ) → Fin d → ℝ} (hF : TauCeti.IsPiecewiseAffineOn F (unitCube (p' + 1)))
    {U : Set (Fin (p' + 1) → ℝ)} (hUo : IsOpen U) (hUI : U ⊆ interior (unitCube (p' + 1)))
    {a b : Fin (p' + 1) → ℝ} (hab : a ≠ b) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε₀ ⊆ U)
    {AFX AFY : (Fin (p' + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ} {ρX ρY : ℝ} (hρX : 0 < ρX) (hρY : 0 < ρY)
    (hAX : ∀ x ∈ ball a ρX, F x = AFX x) (hAY : ∀ x ∈ ball b ρY, F x = AFY x)
    {AGX AGY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ}
    (hX : LinearMap.range AFX.linear ⊔ LinearMap.range AGX = ⊤)
    (hY : LinearMap.range AFY.linear ⊔ LinearMap.range AGY = ⊤)
    (hs : sign₂ AFX.linear AGX = -sign₂ AFY.linear AGY) :
    ∃ (Q : Matrix (Fin (p' + 1)) (Fin p') ℝ) (c ℓ : Fin (p' + 1) → ℝ) (T : ℝ)
      (ρ : ℝ → Fin p' → ℝ) (D : ℝ → (Fin p' → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (ε₁ T₀ : ℝ),
      c ∈ ball (midpoint ℝ a b) ε₀ ∧ ℓ ⬝ᵥ ((2 : ℝ) • (c - a)) = 1 ∧
      ℓ ⬝ᵥ (b - (2 : ℝ) • c + a) = 0 ∧ 0 < T ∧ 0 < ε₁ ∧ 0 < T₀ ∧ T₀ ≤ T ∧
      0 < (blk hpq (LinearMap.toMatrix' AFX.linear * consCols ((2 : ℝ) • (c - a)) Q *
        reflM _ 0) (LinearMap.toMatrix' AGX)).det ∧
      0 < (blk hpq (LinearMap.toMatrix' AFY.linear * (bendMat (b - (2 : ℝ) • c + a) ℓ *
        consCols ((2 : ℝ) • (c - a)) Q)) (LinearMap.toMatrix' AGY)).det ∧
      (∀ t ∈ Icc (-T) (1 + T), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
        fchart a c b ℓ Q ρ t w ∈ U ∧
        F (fchart a c b ℓ Q ρ t w) = F (fchart a c b ℓ Q ρ t 0) + D t w) ∧
      InjOn (fun x : ℝ × (Fin p' → ℝ) => fchart a c b ℓ Q ρ x.1 x.2)
        (Icc (-T) (1 + T) ×ˢ closedBall 0 ε₁) ∧
      (∀ t ∈ Icc (-T₀) T₀, ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
        F (fchart a c b ℓ Q ρ t w) = F a + (LinearMap.toMatrix' AFX.linear *
          consCols ((2 : ℝ) • (c - a)) Q * reflM _ 0) *ᵥ Fin.cons (-t) w) ∧
      (∀ t ∈ Icc (1 - T₀) (1 + T₀), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
        F (fchart a c b ℓ Q ρ t w) = F b + (LinearMap.toMatrix' AFY.linear *
          (bendMat (b - (2 : ℝ) • c + a) ℓ * consCols ((2 : ℝ) • (c - a)) Q)) *ᵥ
            Fin.cons (t - 1) w) ∧
      (InjOn F U → ∃ r > 0, ∀ t ∈ Icc (-T) (1 + T), ∀ t₁ t₂ : ℝ, |t₁ - t| < r → |t₂ - t| < r →
        t₁ ≠ t₂ → ∀ (v : ℝ) (w : Fin p' → ℝ),
          v • (F (fchart a c b ℓ Q ρ t₂ 0) - F (fchart a c b ℓ Q ρ t₁ 0)) + D t w = 0 →
            v = 0 ∧ w = 0) ∧
      (∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (-T) (1 + T), ∀ t' ∈ Icc (-T) (1 + T),
        ‖F (fchart a c b ℓ Q ρ t 0) - F (fchart a c b ℓ Q ρ t' 0)‖ ≤ L * |t - t'| ∧
        ∀ w : Fin p' → ℝ, ‖D t w - D t' w‖ ≤ L * |t - t'| * ‖w‖) ∧
      Continuous (fun x : ℝ × (Fin p' → ℝ) => fchart a c b ℓ Q ρ x.1 x.2) ∧
      TauCeti.IsPiecewiseAffineOn (fun t => F (fchart a c b ℓ Q ρ t 0)) (Icc (-T) (1 + T)) := by
  have he : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨Q, κ, hκ, hQ⟩ := exists_end_frame hpq hp hX hY hs he
  set ε₀' := min ε₀ (κ / 2) with hε₀'
  have hε₀'0 : 0 < ε₀' := lt_min hε₀ (by positivity)
  have hdist : ∀ c ∈ ball (midpoint ℝ a b) ε₀', dist ((2 : ℝ) • (c - a)) (b - a) < κ := by
    intro c hc
    have e : (2 : ℝ) • (c - a) - (b - a) = (2 : ℝ) • (c - midpoint ℝ a b) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [dist_eq_norm, e, norm_smul, Real.norm_two]
    have := mem_ball_iff_norm.1 hc
    linarith [min_le_right ε₀ (κ / 2)]
  obtain ⟨c, hc, -, ℓ, hℓ1, hℓ0, T, hT, ρ, hρ0, hρLip, D, ε₁, hε₁, hbox, htr⟩ :=
    WallBox.exists_fbox (n := p') (by omega) hF hUo hUI hab hε₀'0
      (fun t ht w hw => hUε t ht (ball_subset_ball (min_le_left _ _) hw)) hρX hρY hAX hAY Q
      (fun c hc y τ hyτ => by
        have hdet := (hQ _ (hdist c hc)).1
        have hu : IsUnit (consCols ((2 : ℝ) • (c - a)) Q) :=
          (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
        have h0 : (Fin.cons τ y : Fin (p' + 1) → ℝ) = 0 := by
          apply mulVec_injective_iff_isUnit.2 hu
          simp only [consCols_mulVec, Matrix.mulVec_zero]
          exact (add_comm _ _).trans hyτ
        exact ⟨funext fun j => by simpa using congrFun h0 j.succ, by simpa using congrFun h0 0⟩)
  set d₁ : Fin (p' + 1) → ℝ := (2 : ℝ) • (c - a) with hd₁
  set wb : Fin (p' + 1) → ℝ := b - (2 : ℝ) • c + a with hwb
  have hQc := hQ _ (hdist c hc)
  -- the box with `w` in place of `ε • y`
  have hbox' : ∀ t ∈ Icc (-T) (1 + T), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
      fchart a c b ℓ Q ρ t w ∈ U ∧
      F (fchart a c b ℓ Q ρ t w) = F (fchart a c b ℓ Q ρ t 0) + D t w := by
    intro t ht w hw
    have hy : ‖ε₁⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε₁]
      rw [mem_closedBall, dist_zero_right] at hw
      exact (inv_mul_le_one₀ hε₁).2 hw
    obtain ⟨h1, h2⟩ := (hbox ε₁ ⟨hε₁, le_rfl⟩).1 t ht _ hy
    have hw' : ε₁ • WallBox.slice Q d₁ (ρ t) (ε₁⁻¹ • w) = WallBox.slice Q d₁ (ρ t) w := by
      rw [slice_smul, smul_smul, mul_inv_cancel₀ hε₁.ne', one_smul]
    have hDw : ε₁ • D t (ε₁⁻¹ • w) = D t w := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hε₁.ne', one_smul]
    simp only [fchart]
    rw [hw'] at h1 h2
    rw [hDw] at h2
    refine ⟨h1, ?_⟩
    rw [h2, slice_zero, add_zero]
  have hinj' : InjOn (fun x : ℝ × (Fin p' → ℝ) => fchart a c b ℓ Q ρ x.1 x.2)
      (Icc (-T) (1 + T) ×ˢ closedBall 0 ε₁) := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ heq
    have hy : ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁, ε₁⁻¹ • w ∈ closedBall (0 : Fin p' → ℝ) 1 :=
      fun w hw => by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hε₁]
        rw [mem_closedBall, dist_zero_right] at hw
        exact (inv_mul_le_one₀ hε₁).2 hw
    have := (hbox ε₁ ⟨hε₁, le_rfl⟩).2 (show (t, ε₁⁻¹ • w) ∈ Icc (-T) (1 + T) ×ˢ closedBall 0 1
      from ⟨ht, hy w hw⟩) (show (t', ε₁⁻¹ • w') ∈ Icc (-T) (1 + T) ×ˢ closedBall 0 1
      from ⟨ht', hy w' hw'⟩) (by
        have key : ∀ (t : ℝ) (w : Fin p' → ℝ),
            ε₁ • WallBox.slice Q d₁ (ρ t) (ε₁⁻¹ • w) = WallBox.slice Q d₁ (ρ t) w :=
          fun t w => by rw [slice_smul, smul_smul, mul_inv_cancel₀ hε₁.ne', one_smul]
        show GBase.bend a wb ℓ (a + t • d₁ + ε₁ • WallBox.slice Q d₁ (ρ t) (ε₁⁻¹ • w)) =
          GBase.bend a wb ℓ (a + t' • d₁ + ε₁ • WallBox.slice Q d₁ (ρ t') (ε₁⁻¹ • w'))
        rw [key t w, key t' w']
        exact heq)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, h2⟩ := this
    rw [Prod.mk.injEq]
    exact ⟨rfl, smul_right_injective _ (inv_ne_zero hε₁.ne') h2⟩
  -- the ends: smallness
  obtain ⟨CQ, hCQ, hQb⟩ := exists_mulVec_bound Q
  set Lℓ := ∑ i, |ℓ i| with hLℓ
  have hLℓ0 : 0 ≤ Lℓ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hdotQ : ∀ w : Fin p' → ℝ, |ℓ ⬝ᵥ (Q *ᵥ w)| ≤ Lℓ * (CQ * ‖w‖) := fun w =>
    (abs_dotProduct_le ℓ _).trans (mul_le_mul_of_nonneg_left (hQb w) hLℓ0)
  obtain ⟨T₀, hT₀, hT₀l⟩ := WallBox.exists_pos_lt_of_finset
    {T, 1 / 8, ρX / (2 * (‖d₁‖ + 1)), ρY / (2 * (‖d₁‖ + ‖wb‖ * 2 + 1))}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl) <;> positivity)
  have hT₀T : T₀ < T := hT₀l _ (by simp)
  have hT₀8 : T₀ < 1 / 8 := hT₀l _ (by simp)
  have hT₀X : T₀ * (2 * (‖d₁‖ + 1)) < ρX :=
    (lt_div_iff₀ (by positivity)).1 (hT₀l _ (by simp))
  have hT₀Y : T₀ * (2 * (‖d₁‖ + ‖wb‖ * 2 + 1)) < ρY :=
    (lt_div_iff₀ (by positivity)).1 (hT₀l _ (by simp))
  obtain ⟨ε₂, hε₂, hε₂l⟩ := WallBox.exists_pos_lt_of_finset
    {ε₁, 1 / (8 * (Lℓ * CQ + 1)), ρX / (2 * (CQ + 1)),
      ρY / (2 * ((CQ + 1) * (1 + 2 * Lℓ * ‖wb‖) + 1))}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl) <;> positivity)
  have hε₂1 : ε₂ < ε₁ := hε₂l _ (by simp)
  have hε₂ℓ : ε₂ * (8 * (Lℓ * CQ + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 (hε₂l _ (by simp))
  have hε₂X : ε₂ * (2 * (CQ + 1)) < ρX := (lt_div_iff₀ (by positivity)).1 (hε₂l _ (by simp))
  have hε₂Y : ε₂ * (2 * ((CQ + 1) * (1 + 2 * Lℓ * ‖wb‖) + 1)) < ρY :=
    (lt_div_iff₀ (by positivity)).1 (hε₂l _ (by simp))
  have hLC : Lℓ * CQ * ε₂ < 1 / 8 := by nlinarith
  have hsmall : ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₂, |ℓ ⬝ᵥ (Q *ᵥ w)| ≤ Lℓ * CQ * ε₂ ∧
      ‖Q *ᵥ w‖ ≤ CQ * ε₂ := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    refine ⟨(hdotQ w).trans ?_, (hQb w).trans (mul_le_mul_of_nonneg_left hw hCQ)⟩
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hCQ) hLℓ0
  -- the chart near the ends
  have hρT : ∀ t, (t ≤ T₀ ∨ 1 - T₀ ≤ t) → ρ t = 0 := fun t ht =>
    hρ0 t (ht.imp (fun h => h.trans hT₀T.le) (fun h => le_trans (by linarith) h))
  have hchX : ∀ t ∈ Icc (-T₀) T₀, ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₂,
      fchart a c b ℓ Q ρ t w = a + (t • d₁ + Q *ᵥ w) := by
    intro t ht w hw
    rw [fchart, hρT t (.inl ht.2), slice_of_zero, GBase.bend_of_le]
    · abel
    · rw [add_assoc, add_sub_cancel_left, dotProduct_add, dotProduct_smul, smul_eq_mul, hℓ1,
        mul_one]
      have := (hsmall w hw).1
      rw [abs_le] at this
      linarith [ht.2]
  have hchY : ∀ t ∈ Icc (1 - T₀) (1 + T₀), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₂,
      fchart a c b ℓ Q ρ t w = b + bendMat wb ℓ *ᵥ ((t - 1) • d₁ + Q *ᵥ w) := by
    intro t ht w hw
    have hdot : ℓ ⬝ᵥ ((t - 1) • d₁ + Q *ᵥ w) = t - 1 + ℓ ⬝ᵥ (Q *ᵥ w) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hℓ1, mul_one]
    rw [fchart, hρT t (.inr ht.1), slice_of_zero, GBase.bend_of_ge, bendMat_mulVec, hdot]
    · rw [show b = a + d₁ + wb by rw [hd₁, hwb]; module]
      have : ℓ ⬝ᵥ (a + t • d₁ + Q *ᵥ w - a) = t + ℓ ⬝ᵥ (Q *ᵥ w) := by
        rw [add_assoc, add_sub_cancel_left, dotProduct_add, dotProduct_smul, smul_eq_mul, hℓ1,
          mul_one]
      rw [this]
      module
    · rw [add_assoc, add_sub_cancel_left, dotProduct_add, dotProduct_smul, smul_eq_mul, hℓ1,
        mul_one]
      have := (hsmall w hw).1
      rw [abs_le] at this
      linarith [ht.1]
  set P₀ := LinearMap.toMatrix' AFX.linear * consCols d₁ Q * reflM _ 0 with hP₀
  set P₁ := LinearMap.toMatrix' AFY.linear * (bendMat wb ℓ * consCols d₁ Q) with hP₁
  have hrefl : ∀ (t : ℝ) (w : Fin p' → ℝ),
      reflM (p' + 1) 0 *ᵥ (Fin.cons (-t) w : Fin (p' + 1) → ℝ) = Fin.cons t w := by
    intro t w
    rw [reflM_mulVec]
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  -- Lipschitz bounds for the core arc and the box frame
  obtain ⟨Lρ, hLρ, hρL⟩ := hρLip
  obtain ⟨KF, hKF⟩ := hF.exists_lipschitzOnWith (convex_unitCube _)
  have hKF0 : (0 : ℝ) ≤ KF := KF.2
  set Lb : ℝ := 1 + 2 * Lℓ * ‖wb‖ with hLb
  have hLb0 : 0 ≤ Lb := by positivity
  have hchU : ∀ t ∈ Icc (-T) (1 + T), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₂,
      fchart a c b ℓ Q ρ t w ∈ unitCube (p' + 1) := fun t ht w hw =>
    interior_subset (hUI (hbox' t ht w (closedBall_subset_closedBall hε₂1.le hw)).1)
  have hsum : ∀ x : Fin p' → ℝ, (∑ i, |x i|) ≤ p' * ‖x‖ := fun x => by
    refine (Finset.sum_le_sum fun i _ => (norm_le_pi_norm x i : ‖x i‖ ≤ ‖x‖)).trans ?_
    simp
  have hch : ∀ t t' (w : Fin p' → ℝ), ‖fchart a c b ℓ Q ρ t w - fchart a c b ℓ Q ρ t' w‖ ≤
      Lb * ((1 + p' * Lρ * ‖w‖) * ‖d₁‖ * |t - t'|) := by
    intro t t' w
    simp only [fchart]
    refine (GBase.norm_bend_sub_le _ _).trans ?_
    rw [← hLℓ, ← hwb, ← hd₁]
    refine mul_le_mul_of_nonneg_left ?_ hLb0
    have e : a + t • d₁ + WallBox.slice Q d₁ (ρ t) w - (a + t' • d₁ + WallBox.slice Q d₁ (ρ t') w)
        = ((t - t') + (ρ t - ρ t') ⬝ᵥ w) • d₁ := by
      simp only [WallBox.slice, sub_dotProduct]; module
    rw [e, norm_smul, Real.norm_eq_abs]
    have h1 : |(ρ t - ρ t') ⬝ᵥ w| ≤ p' * Lρ * ‖w‖ * |t - t'| := by
      refine (abs_dotProduct_le _ _).trans ?_
      calc (∑ i, |(ρ t - ρ t') i|) * ‖w‖ ≤ (p' * (Lρ * |t - t'|)) * ‖w‖ := by
            gcongr; exact (hsum _).trans (by gcongr; exact hρL t t')
        _ = p' * Lρ * ‖w‖ * |t - t'| := by ring
    have h2 := abs_add_le (t - t') ((ρ t - ρ t') ⬝ᵥ w)
    calc |t - t' + (ρ t - ρ t') ⬝ᵥ w| * ‖d₁‖ ≤ (|t - t'| + p' * Lρ * ‖w‖ * |t - t'|) * ‖d₁‖ := by
          gcongr; linarith
      _ = (1 + p' * Lρ * ‖w‖) * ‖d₁‖ * |t - t'| := by ring
  have hFd : ∀ t ∈ Icc (-T) (1 + T), ∀ t' ∈ Icc (-T) (1 + T), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₂,
      ‖F (fchart a c b ℓ Q ρ t w) - F (fchart a c b ℓ Q ρ t' w)‖ ≤
        KF * (Lb * ((1 + p' * Lρ * ‖w‖) * ‖d₁‖ * |t - t'|)) := by
    intro t ht t' ht' w hw
    rw [← dist_eq_norm]
    refine (hKF.dist_le_mul _ (hchU t ht w hw) _ (hchU t' ht' w hw)).trans ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hch t t' w) hKF0
  set K := KF * (Lb * ((1 + p' * Lρ * ε₂) * ‖d₁‖)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hα : ∀ t ∈ Icc (-T) (1 + T), ∀ t' ∈ Icc (-T) (1 + T),
      ‖F (fchart a c b ℓ Q ρ t 0) - F (fchart a c b ℓ Q ρ t' 0)‖ ≤ K * |t - t'| := by
    intro t ht t' ht'
    have h1 := hFd t ht t' ht' 0 (mem_closedBall_self hε₂.le)
    rw [norm_zero, mul_zero, add_zero, one_mul] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ (p' : ℝ) * Lρ * ε₂ := by positivity
    have h3 : 0 ≤ ‖d₁‖ * |t - t'| := by positivity
    calc KF * (Lb * (‖d₁‖ * |t - t'|)) ≤
          KF * (Lb * ((1 + p' * Lρ * ε₂) * (‖d₁‖ * |t - t'|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left h3 (by linarith)) hLb0) hKF0
      _ = K * |t - t'| := by rw [hK]; ring
  have hDsph : ∀ t ∈ Icc (-T) (1 + T), ∀ t' ∈ Icc (-T) (1 + T), ∀ w : Fin p' → ℝ, ‖w‖ = ε₂ →
      ‖D t w - D t' w‖ ≤ 2 * K * |t - t'| := by
    intro t ht t' ht' w hw
    have hwb' : w ∈ closedBall (0 : Fin p' → ℝ) ε₂ := by rw [mem_closedBall, dist_zero_right, hw]
    have e1 := (hbox' t ht w (closedBall_subset_closedBall hε₂1.le hwb')).2
    have e2 := (hbox' t' ht' w (closedBall_subset_closedBall hε₂1.le hwb')).2
    have e : D t w - D t' w = (F (fchart a c b ℓ Q ρ t w) - F (fchart a c b ℓ Q ρ t' w)) -
        (F (fchart a c b ℓ Q ρ t 0) - F (fchart a c b ℓ Q ρ t' 0)) := by
      rw [e1, e2]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hFd t ht t' ht' w hwb'
    rw [hw] at h1
    have h2 := hα t ht t' ht'
    have h3 : KF * (Lb * ((1 + p' * Lρ * ε₂) * ‖d₁‖ * |t - t'|)) = K * |t - t'| := by
      rw [hK]; ring
    linarith
  have hDL : ∀ t ∈ Icc (-T) (1 + T), ∀ t' ∈ Icc (-T) (1 + T), ∀ w : Fin p' → ℝ,
      ‖D t w - D t' w‖ ≤ 2 * K / ε₂ * |t - t'| * ‖w‖ := by
    intro t ht t' ht' w
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set w' := (ε₂ / ‖w‖) • w with hw'
    have hnw' : ‖w'‖ = ε₂ := by
      rw [hw', norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
    have hww : D t w - D t' w = (‖w‖ / ε₂) • (D t w' - D t' w') := by
      rw [hw', map_smul, map_smul, ← smul_sub, smul_smul, div_mul_div_cancel₀ hε₂.ne',
        div_self hn.ne', one_smul]
    have h1 := hDsph t ht t' ht' w' hnw'
    rw [hww, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ‖w‖ / ε₂ * ‖D t w' - D t' w'‖ ≤ ‖w‖ / ε₂ * (2 * K * |t - t'|) := by gcongr
      _ = 2 * K / ε₂ * |t - t'| * ‖w‖ := by ring
  refine ⟨Q, c, ℓ, T, ρ, D, ε₂, T₀, ball_subset_ball (min_le_left _ _) hc, hℓ1, hℓ0, hT,
    hε₂, hT₀, hT₀T.le, hQc.2.1, hQc.2.2 _ (det_bendMat hℓ0), fun t ht w hw =>
      hbox' t ht w (closedBall_subset_closedBall hε₂1.le hw),
    hinj'.mono (prod_mono subset_rfl (closedBall_subset_closedBall hε₂1.le)), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro t ht w hw
    have hin : fchart a c b ℓ Q ρ t w ∈ ball a ρX := by
      rw [hchX t ht w hw, mem_ball, dist_eq_norm, add_sub_cancel_left]
      have h1 : ‖t • d₁‖ ≤ T₀ * ‖d₁‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (norm_nonneg _)
      have h2 := (hsmall w hw).2
      calc ‖t • d₁ + Q *ᵥ w‖ ≤ T₀ * ‖d₁‖ + CQ * ε₂ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ < ρX := by nlinarith [norm_nonneg d₁]
    rw [hAX _ hin, hchX t ht w hw, WallBox.aff_add, ← hAX a (mem_ball_self hρX),
      ← Matrix.mulVec_mulVec, hrefl, ← Matrix.mulVec_mulVec, consCols_mulVec,
      LinearMap.toMatrix'_mulVec]
  · intro t ht w hw
    have hin : fchart a c b ℓ Q ρ t w ∈ ball b ρY := by
      rw [hchY t ht w hw, mem_ball, dist_eq_norm, add_sub_cancel_left, bendMat_mulVec]
      have h1 : ‖(t - 1) • d₁‖ ≤ T₀ * ‖d₁‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (norm_nonneg _)
      have h2 := (hsmall w hw).2
      have h3 : ‖(2 * (ℓ ⬝ᵥ ((t - 1) • d₁ + Q *ᵥ w))) • wb‖ ≤
          2 * (T₀ + Lℓ * CQ * ε₂) * ‖wb‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hℓ1, mul_one]
        have h5 := (hsmall w hw).1
        have h4 : |t - 1| ≤ T₀ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := abs_add_le (t - 1) (ℓ ⬝ᵥ (Q *ᵥ w))
        linarith
      calc ‖(t - 1) • d₁ + Q *ᵥ w + (2 * (ℓ ⬝ᵥ ((t - 1) • d₁ + Q *ᵥ w))) • wb‖
          ≤ T₀ * ‖d₁‖ + CQ * ε₂ + 2 * (T₀ + Lℓ * CQ * ε₂) * ‖wb‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
        _ < ρY := by
            have e1 : T₀ * (‖d₁‖ + 2 * ‖wb‖) < ρY / 2 := by nlinarith [norm_nonneg wb]
            have e2 : ε₂ * (CQ + 2 * Lℓ * CQ * ‖wb‖) < ρY / 2 := by
              have : CQ + 2 * Lℓ * CQ * ‖wb‖ ≤ (CQ + 1) * (1 + 2 * Lℓ * ‖wb‖) := by
                nlinarith [norm_nonneg wb]
              nlinarith [norm_nonneg wb]
            nlinarith [norm_nonneg wb]
    rw [hAY _ hin, hchY t ht w hw, WallBox.aff_add, ← hAY b (mem_ball_self hρY),
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, consCols_mulVec,
      LinearMap.toMatrix'_mulVec]
  · intro hFinj
    obtain ⟨r, hr, H⟩ := htr hFinj
    refine ⟨r, hr, fun t ht t₁ t₂ h1 h2 hne v w hvw => H t ht t₁ t₂ h1 h2 hne v w ?_⟩
    rw [fchart, fchart, slice_zero, slice_zero, add_zero, add_zero] at hvw
    exact hvw
  · refine ⟨max K (2 * K / ε₂), le_max_of_le_left hK0, fun t ht t' ht' => ⟨?_, fun w => ?_⟩⟩
    · exact (hα t ht t' ht').trans (by gcongr; exact le_max_left _ _)
    · exact (hDL t ht t' ht' w).trans (by gcongr; exact le_max_right _ _)
  · -- the chart is continuous
    have hρc : Continuous ρ :=
      (LipschitzWith.of_dist_le_mul (K := ⟨Lρ, hLρ⟩) fun t t' => by
        rw [dist_eq_norm, Real.dist_eq]; exact hρL t t').continuous
    refine (continuousOn_univ.1 (GBase.isPL_bend a wb ℓ).continuousOn).comp ?_
    have hQc : Continuous fun x : ℝ × (Fin p' → ℝ) => Q *ᵥ x.2 :=
      (Matrix.mulVecLin Q).continuous_of_finiteDimensional.comp continuous_snd
    have hdc : Continuous fun x : ℝ × (Fin p' → ℝ) => ρ x.1 ⬝ᵥ x.2 :=
      (hρc.comp continuous_fst).dotProduct continuous_snd
    simp only [WallBox.slice]
    exact ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (hQc.add (hdc.smul continuous_const)))
  · -- the core arc is piecewise affine
    have hid : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => t) univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ
    have hl : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => fchart a c b ℓ Q ρ t 0) univ :=
      ((GBase.isPL_bend a wb ℓ).comp ((hid.smul_const d₁).vadd
        (TauCeti.isPiecewiseAffineOn_vconst a _)) (mapsTo_univ _ _)).congr fun t _ => by
          simp only [fchart, slice_zero, add_zero, Function.comp_apply]
          rw [add_comm (t • d₁) a]
    exact hF.comp (hl.mono (subset_univ _)) fun t ht => hchU t ht 0 (mem_closedBall_self hε₂.le)

end InjMove

end TopComb
