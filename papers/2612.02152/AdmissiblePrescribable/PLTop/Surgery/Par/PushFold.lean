module

public import AdmissiblePrescribable.PLTop.Surgery.Par.PushFrames
public import AdmissiblePrescribable.PLTop.Whitney.CellBuild

@[expose] public section

/-!
# The push direction does not fold (C1♭ for `q = d − 2`)

The frame `[c − λ_G(s) | W]` must be complementary to every interpolation `(1 − l) L₁ + l L₂` of the
two local pieces of `G` (non-folding). This holds because the rays from the circle to the apex
miss `G` (H′):
* `not_mem_range_interp`: in the middle, at `P = G v₀` with a wall `φ` crossed by the segment
  direction `dir`, `c − P ∉ range ((1 − l) L₁ + l L₂)`. If `c − P = L_l w` with `φ(w) ≥ 0`, the ray
  from the piece-1 point `G(v₀ + τ dir)`, `τ = −ρκ(1 − l)/(1 − ρ)`, to `c` meets piece 2 at
  `G(v₀ + ρ(w_H + κ l dir))` (`κ = φ(w)/φ(dir)`, `w_H = w − κ dir`); `φ(w) ≤ 0` is symmetric.
* `not_mem_range_end`: near `X`, where `G` is one affine sheet `A`, `α a + θ (c − X) ∉ range L_A`
  for `α, θ ≥ 0`, `α + θ = 1` (`a = AF e`): by transversality (`θ = 0`), by (B) (`α = 0`), and by
  H′ on the `F`-side of the circle (`X + τ a`) otherwise.
* `inj_consCol`: `[u | L]` is injective when `L` is and `u ∉ range L`.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace Push

variable {q d : ℕ}

/-- `[u | L]` is injective when `L` is and `u ∉ range L`. -/
theorem inj_consCol {u : Fin d → ℝ} {L : Matrix (Fin d) (Fin q) ℝ}
    (hL : Function.Injective L.mulVec) (hu : ∀ w, L *ᵥ w ≠ u) :
    Function.Injective (consCol u L).mulVec := by
  have hker : ∀ v : Fin (q + 1) → ℝ, consCol u L *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [← Fin.cons_self_tail v, consCol_mulVec] at hv
    by_cases hx : v 0 = 0
    · rw [hx, zero_smul, zero_add] at hv
      have ht : Fin.tail v = 0 := hL (by rw [hv, mulVec_zero])
      rw [← Fin.cons_self_tail v, hx, ht]
      ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
    · exfalso
      apply hu ((-(v 0)⁻¹) • Fin.tail v)
      rw [mulVec_smul, eq_neg_of_add_eq_zero_right hv, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ hx, one_smul]
  intro v v' hvv
  exact sub_eq_zero.1 (hker _ (by rw [mulVec_sub, hvv, sub_self]))

/-- The two pieces agree on the wall directions. -/
theorem linear_eq_of_wall {G : (Fin q → ℝ) → Fin d → ℝ} {v₀ : Fin q → ℝ} {r : ℝ} (hr : 0 < r)
    {φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ} {B₁ B₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} (hφ0 : φ v₀ = 0)
    (htwo : ∀ x ∈ ball v₀ r, (φ x ≤ 0 → G x = B₁ x) ∧ (0 ≤ φ x → G x = B₂ x))
    {h : Fin q → ℝ} (hh : φ.linear h = 0) : B₁.linear h = B₂.linear h := by
  set ε := r / (2 * (‖h‖ + 1))
  have hε : 0 < ε := by positivity
  have hx : ε • h + v₀ ∈ ball v₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖h‖ ≤ ε * (‖h‖ + 1) := by nlinarith
    have e : ε * (‖h‖ + 1) = r / 2 := by simp only [ε]; field_simp
    linarith
  have hφx : φ (ε • h + v₀) = 0 := by
    rw [← vadd_eq_add, AffineMap.map_vadd, hφ0, map_smul, hh, smul_zero, vadd_eq_add, add_zero]
  have e1 := (htwo _ hx).1 hφx.le
  have e2 := (htwo _ hx).2 hφx.ge
  have e0 : B₁ v₀ = B₂ v₀ := by
    rw [← (htwo v₀ (mem_ball_self hr)).1 hφ0.le, (htwo v₀ (mem_ball_self hr)).2 hφ0.ge]
  rw [e1, ← vadd_eq_add, AffineMap.map_vadd, AffineMap.map_vadd, e0, vadd_eq_add, vadd_eq_add,
    map_smul, map_smul] at e2
  exact smul_right_injective _ hε.ne' (add_right_cancel e2)

/-- **No fold, one side** (`φ(w) ≥ 0`). -/
theorem not_mem_range_interp_core {G : (Fin q → ℝ) → Fin d → ℝ} {v₀ dir : Fin q → ℝ} {r : ℝ}
    (hr : 0 < r) {φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ} {B₁ B₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)}
    (hφ0 : φ v₀ = 0) (hdir : φ.linear dir ≠ 0)
    (htwo : ∀ x ∈ ball v₀ r, (φ x ≤ 0 → G x = B₁ x) ∧ (0 ≤ φ x → G x = B₂ x))
    {c : Fin d → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hH : ∀ τ, |τ| < τ₀ → ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ ball v₀ r,
      G (τ • dir + v₀) + ρ • (c - G (τ • dir + v₀)) ≠ G y)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {w : Fin q → ℝ} (hw : 0 ≤ φ.linear w) :
    (1 - l) • B₁.linear w + l • B₂.linear w ≠ c - G v₀ := by
  intro heq
  set a := φ.linear dir
  set κ := φ.linear w / a
  set wH := w - κ • dir
  have hwH : φ.linear wH = 0 := by
    simp only [wH, map_sub, map_smul, smul_eq_mul, κ]; field_simp; ring
  have hL : B₁.linear wH = B₂.linear wH := linear_eq_of_wall hr hφ0 htwo hwH
  have hP1 : G v₀ = B₁ v₀ := (htwo v₀ (mem_ball_self hr)).1 hφ0.le
  have hP2 : G v₀ = B₂ v₀ := (htwo v₀ (mem_ball_self hr)).2 hφ0.ge
  have hw' : w = wH + κ • dir := by simp only [wH]; abel
  -- the scale
  set C := 2 * |κ| * ‖dir‖ + ‖wH‖ + |κ| * ‖dir‖ + 2 * |κ| + 1
  have hk0 := abs_nonneg κ
  have hd0 := norm_nonneg dir
  have hw0 := norm_nonneg wH
  have hCa : 2 * |κ| ≤ C := by
    have : 0 ≤ 2 * |κ| * ‖dir‖ + ‖wH‖ + |κ| * ‖dir‖ + 1 := by positivity
    simp only [C]; linarith
  have hCb : 2 * |κ| * ‖dir‖ ≤ C := by
    have : 0 ≤ ‖wH‖ + |κ| * ‖dir‖ + 2 * |κ| + 1 := by positivity
    simp only [C]; linarith
  have hCc : ‖wH‖ + |κ| * ‖dir‖ ≤ C := by
    have : 0 ≤ 2 * |κ| * ‖dir‖ + 2 * |κ| + 1 := by positivity
    simp only [C]; linarith
  have hC : 1 ≤ C := by
    have : 0 ≤ 2 * |κ| * ‖dir‖ + ‖wH‖ + |κ| * ‖dir‖ + 2 * |κ| := by positivity
    simp only [C]; linarith
  set ρ := min (1 / 2) (min r τ₀ / (2 * C))
  have hρ0 : 0 < ρ := lt_min (by norm_num) (div_pos (lt_min hr hτ₀) (by positivity))
  have hρ2 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρC : ρ * C ≤ min r τ₀ / 2 := by
    have := min_le_right (1 / 2 : ℝ) (min r τ₀ / (2 * C))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hmr := min_le_left r τ₀
  have hmt := min_le_right r τ₀
  set τ := -(ρ * κ * (1 - l)) / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hτb : |τ| ≤ 2 * ρ * |κ| := by
    rw [abs_div, abs_of_pos h1ρ, div_le_iff₀ h1ρ, abs_neg, abs_mul, abs_mul,
      abs_of_pos hρ0, abs_of_nonneg (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l)]
    have e1 : ρ * |κ| * (1 - l) ≤ ρ * |κ| :=
      mul_le_of_le_one_right (by positivity) (by linarith [hl.1])
    have e2 : ρ * |κ| ≤ 2 * ρ * |κ| * (1 - ρ) := by
      have : ρ * |κ| * 1 ≤ ρ * |κ| * (2 * (1 - ρ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hτ : |τ| < τ₀ := by
    have : 2 * ρ * |κ| ≤ ρ * C := by
      have := mul_le_mul_of_nonneg_left hCa hρ0.le; linarith
    linarith
  -- the point on piece 1
  set x := τ • dir + v₀
  have hx : x ∈ ball v₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
    have : |τ| * ‖dir‖ ≤ ρ * C := by
      calc |τ| * ‖dir‖ ≤ 2 * ρ * |κ| * ‖dir‖ := by gcongr
        _ = ρ * (2 * |κ| * ‖dir‖) := by ring
        _ ≤ ρ * C := mul_le_mul_of_nonneg_left hCb hρ0.le
    linarith
  have hφx : φ x ≤ 0 := by
    simp only [x]
    rw [← vadd_eq_add, AffineMap.map_vadd, hφ0, vadd_eq_add, add_zero, map_smul, smul_eq_mul]
    have : τ * a = -(ρ * (1 - l) * φ.linear w) / (1 - ρ) := by
      simp only [τ, κ]; field_simp
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (mul_nonneg hρ0.le
      (by linarith [hl.2])) hw)) h1ρ.le
  -- the point on piece 2
  set y := ρ • (wH + (κ * l) • dir)
  have hy : y + v₀ ∈ ball v₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    have : ‖y‖ ≤ ρ * C := by
      simp only [y]
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hl.1]
      have : |κ| * l * ‖dir‖ ≤ |κ| * ‖dir‖ := by
        have : |κ| * l ≤ |κ| := mul_le_of_le_one_right hk0 hl.2
        exact mul_le_mul_of_nonneg_right this hd0
      linarith
    linarith
  have hφy : 0 ≤ φ (y + v₀) := by
    rw [← vadd_eq_add, AffineMap.map_vadd, hφ0, vadd_eq_add, add_zero]
    simp only [y, map_smul, map_add, hwH, smul_eq_mul, zero_add]
    have : ρ * (κ * l * a) = ρ * l * φ.linear w := by simp only [κ]; field_simp
    rw [this]
    exact mul_nonneg (mul_nonneg hρ0.le hl.1) hw
  apply hH τ hτ ρ ⟨hρ0, by linarith⟩ (y + v₀) hy
  rw [(htwo x hx).1 hφx, (htwo _ hy).2 hφy]
  have hc : c = G v₀ + ((1 - l) • B₁.linear w + l • B₂.linear w) := by rw [heq]; abel
  have hGx : B₁ x = B₁ v₀ + τ • B₁.linear dir := by
    simp only [x]; rw [← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_smul, add_comm]
  have hGy : B₂ (y + v₀) = B₁ v₀ + ρ • (B₁.linear wH + (κ * l) • B₂.linear dir) := by
    rw [← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, ← hP2, hP1, add_comm]
    simp only [y, map_smul, map_add, hL]
  have hL1w : B₁.linear w = B₁.linear wH + κ • B₁.linear dir := by
    conv_lhs => rw [hw']
    rw [map_add, map_smul]
  have hL2w : B₂.linear w = B₁.linear wH + κ • B₂.linear dir := by
    conv_lhs => rw [hw']
    rw [map_add, map_smul, hL]
  rw [hc, hP1, hGx, hGy, hL1w, hL2w]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, τ]
  field_simp
  ring

/-- **No fold** in the middle: `c − G v₀ ∉ range ((1 − l) L₁ + l L₂)`. -/
theorem not_mem_range_interp {G : (Fin q → ℝ) → Fin d → ℝ} {v₀ dir : Fin q → ℝ} {r : ℝ}
    (hr : 0 < r) {φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ} {B₁ B₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)}
    (hφ0 : φ v₀ = 0) (hdir : φ.linear dir ≠ 0)
    (htwo : ∀ x ∈ ball v₀ r, (φ x ≤ 0 → G x = B₁ x) ∧ (0 ≤ φ x → G x = B₂ x))
    {c : Fin d → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hH : ∀ τ, |τ| < τ₀ → ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ ball v₀ r,
      G (τ • dir + v₀) + ρ • (c - G (τ • dir + v₀)) ≠ G y)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (w : Fin q → ℝ) :
    (1 - l) • B₁.linear w + l • B₂.linear w ≠ c - G v₀ := by
  rcases le_or_gt 0 (φ.linear w) with hw | hw
  · exact not_mem_range_interp_core hr hφ0 hdir htwo hτ₀ hH hl hw
  · have h' := not_mem_range_interp_core (φ := -φ) (B₁ := B₂) (B₂ := B₁) hr
      (by simp [hφ0]) (by simpa using hdir)
      (fun x hx => ⟨fun h => (htwo x hx).2 (by simpa using h),
        fun h => (htwo x hx).1 (by simpa using h)⟩) hτ₀ hH
      (l := 1 - l) ⟨by linarith [hl.2], by linarith [hl.1]⟩ (w := w) (by simp; linarith)
    rwa [sub_sub_cancel, add_comm] at h'

/-- **No fold near the ends**: `α a + θ (c − X) ∉ range L_A`. -/
theorem not_mem_range_end {G : (Fin q → ℝ) → Fin d → ℝ} {v₀ : Fin q → ℝ} {r : ℝ} (hr : 0 < r)
    {A : (Fin q → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} (hA : ∀ x ∈ ball v₀ r, G x = A x) {c a : Fin d → ℝ}
    (hB : c ∉ range A) (ha : ∀ w, A.linear w ≠ a) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hH : ∀ τ ∈ Ioo (0 : ℝ) τ₀, ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ ball v₀ r,
      (G v₀ + τ • a) + ρ • (c - (G v₀ + τ • a)) ≠ G y)
    {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hαθ : α + θ = 1) (w : Fin q → ℝ) :
    A.linear w ≠ α • a + θ • (c - G v₀) := by
  intro heq
  have hGv : G v₀ = A v₀ := hA v₀ (mem_ball_self hr)
  rcases eq_or_lt_of_le hθ with hθ0 | hθ0
  · rw [← hθ0, show α = 1 by linarith, zero_smul, add_zero, one_smul] at heq
    exact ha w heq
  rcases eq_or_lt_of_le hα with hα0 | hα0
  · rw [← hα0, show θ = 1 by linarith, zero_smul, zero_add, one_smul] at heq
    apply hB
    refine ⟨w + v₀, ?_⟩
    rw [← vadd_eq_add, AffineMap.map_vadd, heq, ← hGv, vadd_eq_add, sub_add_cancel]
  -- both positive: the ray from `X + τ a` meets `G` near `X`
  set ρ := min (1 / 2) (min (θ * τ₀ / (4 * α + 1)) (θ * r / (2 * (‖w‖ + 1))))
  have hρ0 : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ2 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρτ : ρ ≤ θ * τ₀ / (4 * α + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ θ * r / (2 * (‖w‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1ρ : 0 < 1 - ρ := by linarith
  set τ := ρ * α / (θ * (1 - ρ))
  have hτ0 : 0 < τ := by positivity
  have hτ : τ < τ₀ := by
    have h1 : τ ≤ 2 * ρ * α / θ := by
      rw [div_le_div_iff₀ (by positivity) hθ0]
      have : ρ * α * θ ≤ 2 * ρ * α * (θ * (1 - ρ)) := by
        have : ρ * α * θ * 1 ≤ ρ * α * θ * (2 * (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    have h2 : 2 * ρ * α / θ ≤ 2 * α * τ₀ / (4 * α + 1) := by
      rw [div_le_iff₀ hθ0]
      have := mul_le_mul_of_nonneg_left hρτ (by positivity : (0 : ℝ) ≤ 2 * α)
      calc 2 * ρ * α = 2 * α * ρ := by ring
        _ ≤ 2 * α * (θ * τ₀ / (4 * α + 1)) := this
        _ = 2 * α * τ₀ / (4 * α + 1) * θ := by ring
    have h3 : 2 * α * τ₀ / (4 * α + 1) < τ₀ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  set y := (ρ / θ) • w + v₀
  have hy : y ∈ ball v₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hρθ : ρ / θ ≤ r / (2 * (‖w‖ + 1)) := by
      rw [div_le_iff₀ hθ0]
      calc ρ ≤ θ * r / (2 * (‖w‖ + 1)) := hρr
        _ = r / (2 * (‖w‖ + 1)) * θ := by ring
    have : ρ / θ * ‖w‖ ≤ r / (2 * (‖w‖ + 1)) * ‖w‖ :=
      mul_le_mul_of_nonneg_right hρθ (norm_nonneg w)
    have h2 : r / (2 * (‖w‖ + 1)) * ‖w‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    linarith
  apply hH τ ⟨hτ0, hτ⟩ ρ ⟨hρ0, by linarith⟩ y hy
  have hAy : A y = A v₀ + (ρ / θ) • A.linear w := by
    simp only [y]; rw [← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_smul, add_comm]
  rw [hA y hy, hAy, ← hGv, heq]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, τ]
  field_simp
  ring

end Push

end AdmissiblePrescribable
