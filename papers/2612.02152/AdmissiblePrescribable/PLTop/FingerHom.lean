module

public import AdmissiblePrescribable.PLTop.Bump
public import AdmissiblePrescribable.PLTop.Design

@[expose] public section

/-!
# The finger homotopy

Steps 4–6 of the finger-crossing proof of [paper, Lemma 5.1] (the steps are listed in
`PLTop/Finger.lean`).

Let `μ` be a cell of dimension `(r-1)d - 1`, `yₖ = bary μₖ`, and fix a design `D`
(`PLTop/Design.lean`), a target point `z*`, `Qₖ = z* - f yₖ`, a crossing tip `k₀` with a
direction `v₀`, `γ_{k₀} v₀ = 1`, an amplitude `s₀ > 0` and a radius `ρ > 0`. With
`Lₖ p = f yₖ + Bₖ (p - yₖ)`, the outer tent `φ⁰ₖ` of radius `ρ` and the inner tent `φₖ` of radius
`ρ/2` about `yₖ`, the homotopy is
`H₀ t = f + ∑ₖ α(t) φ⁰ₖ (Lₖ - f) + ∑ₖ φₖ wₖ(t)`, `wₖ(t) = τ(t) Qₖ + [k = k₀] (2σ(t) - τ(t)) s₀ v₀`,
with `α = clamp(4t)`, `τ = clamp(4t - 1)`, `σ = clamp(4t - 2)`:
* `t ∈ [0, 1/4]`: `f` is replaced by `Lₖ` near `yₖ`;
* `t ∈ [1/4, 1/2]`: the tips travel towards `z*`, the tip `k₀` aims at `z* - s₀ v₀`;
* `t ∈ [1/2, 3/4]`: the tip `k₀` crosses from `z* - s₀ v₀` to `z* + s₀ v₀`.

`FingerData.H₀_mem_farSet` is the analysis of step 5: a point moved by at least the margin `m`
of `f` ends up at distance `≥ η/2` from `f(|K|)`. `FingerData.eq_of_mem_interPts` is step 6: the
only coincidence of `H₀` on `μ` is `x = y` at `t = 5/8`. Apply `∑ₖ γₖ` to the equations of a
coincidence; robust transversality of the design then puts all points on the plateaus of the
inner tents.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-! ### Time profiles -/

theorem clamp01_four_mul_eq_one {t : ℝ} (h : 0 < clamp01 (4 * t - 1)) : clamp01 (4 * t) = 1 :=
  clamp01_of_one_le (by have := clamp01_pos h; linarith)

theorem clamp01_sub_one_eq_one {t : ℝ} (h : 0 < clamp01 (4 * t - 2)) :
    clamp01 (4 * t - 1) = 1 :=
  clamp01_of_one_le (by have := clamp01_pos h; linarith)

theorem clamp01_sub_two_le (t : ℝ) : clamp01 (4 * t - 2) ≤ clamp01 (4 * t - 1) :=
  clamp01_mono (by linarith)

theorem abs_two_mul_clamp01_sub_le (t : ℝ) :
    |2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)| ≤ 1 := by
  have h1 := clamp01_sub_two_le t
  have h2 := clamp01_nonneg (4 * t - 2)
  have h3 := clamp01_le_one (4 * t - 2)
  have h4 := clamp01_le_one (4 * t - 1)
  rw [abs_le]
  constructor <;> linarith

/-- Two barycentres of disjoint nonempty faces are at distance at least `1/(N+1)`. -/
theorem le_dist_bary_bary {μ : Fin r → Finset (Fin (N + 1))} (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) {k l : Fin r} (hkl : k ≠ l) :
    ((N : ℝ) + 1)⁻¹ ≤ dist (bary (μ l)) (bary (μ k)) := by
  obtain ⟨v, hv⟩ := hμ k
  exact le_dist_bary hv (bary_of_notMem (Finset.disjoint_left.1 (hdisj k l hkl) hv))

theorem mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

/-- The points at distance at least `η/2` from `f(|K|)`. -/
def farSet (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (K : Cx N) (η : ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ q ∈ f '' K.space, η / 2 ≤ dist z q}

/-! ### The data and the homotopy -/

/-- The parameters of the finger homotopy for the cell `μ`. -/
structure FingerData (r N d : ℕ) (μ : Fin r → Finset (Fin (N + 1))) where
  /-- The linear design. -/
  D : Design r N d μ
  /-- The target point `z*`. -/
  target : Fin d → ℝ
  /-- The crossing tip. -/
  k₀ : Fin r
  /-- The crossing direction (`γ k₀ v₀ = 1`). -/
  v₀ : Fin d → ℝ
  /-- The crossing amplitude. -/
  s₀ : ℝ
  /-- The radius of the outer tents. -/
  ρ : ℝ

namespace FingerData

variable {μ : Fin r → Finset (Fin (N + 1))} (F : FingerData r N d μ)
  (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)

/-- `Qₖ = z* - f yₖ`. -/
def Q (k : Fin r) : Fin d → ℝ := F.target - f (bary (μ k))

/-- The affine model `Lₖ p = f yₖ + Bₖ (p - yₖ)` of the tip `k`. -/
def L (k : Fin r) (p : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  f (bary (μ k)) + F.D.bmap k (p - bary (μ k))

/-- The outer tent about `yₖ`, of radius `ρ`. -/
def outer (k : Fin r) (p : Fin (N + 1) → ℝ) : ℝ := tent (bary (μ k)) F.ρ p

/-- The inner tent about `yₖ`, of radius `ρ/2`. -/
def inner (k : Fin r) (p : Fin (N + 1) → ℝ) : ℝ := tent (bary (μ k)) (F.ρ / 2) p

/-- The displacement of the tip `k` at time `t`. -/
def w (k : Fin r) (t : ℝ) : Fin d → ℝ :=
  clamp01 (4 * t - 1) • F.Q f k +
    if k = F.k₀ then ((2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)) * F.s₀) • F.v₀ else 0

/-- The finger homotopy, `t ∈ [0, 3/4]` (constant for `t ≥ 3/4`). -/
def H₀ (t : ℝ) (p : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  f p + ∑ k, (clamp01 (4 * t) * F.outer k p) • (F.L f k p - f p) + ∑ k, F.inner k p • F.w f k t

/-- The finger homotopy followed by the straight line from `H₀ 1` to `g`, `t ∈ [3/4, 1]`. -/
def H (g : (Fin (N + 1) → ℝ) → Fin d → ℝ) (t : ℝ) (p : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  F.H₀ f t p + clamp01 (4 * t - 3) • (g p - F.H₀ f 1 p)

theorem norm_w_sub_le (hs : 0 ≤ F.s₀) (k : Fin r) (t : ℝ) :
    ‖F.w f k t - clamp01 (4 * t - 1) • F.Q f k‖ ≤ F.s₀ * ‖F.v₀‖ := by
  unfold w
  rw [add_sub_cancel_left]
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
    have h1 := abs_two_mul_clamp01_sub_le t
    have h2 : 0 ≤ F.s₀ * ‖F.v₀‖ := mul_nonneg hs (norm_nonneg _)
    calc |2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)| * F.s₀ * ‖F.v₀‖
        = |2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)| * (F.s₀ * ‖F.v₀‖) := by ring
      _ ≤ 1 * (F.s₀ * ‖F.v₀‖) := mul_le_mul_of_nonneg_right h1 h2
      _ = F.s₀ * ‖F.v₀‖ := one_mul _
  · rw [norm_zero]
    exact mul_nonneg hs (norm_nonneg _)

theorem w_eq_zero {t : ℝ} (h : clamp01 (4 * t - 1) = 0) (k : Fin r) : F.w f k t = 0 := by
  have h2 : clamp01 (4 * t - 2) = 0 :=
    le_antisymm (h ▸ clamp01_sub_two_le t) (clamp01_nonneg _)
  simp [w, h, h2]

/-- Away from all the barycentres, `H₀` is `f`. -/
theorem H₀_eq_self (hρ : 0 < F.ρ) {p : Fin (N + 1) → ℝ}
    (h : ∀ k, F.ρ ≤ dist p (bary (μ k))) (t : ℝ) : F.H₀ f t p = f p := by
  have ho : ∀ k, F.outer k p = 0 := fun k => tent_eq_zero hρ (h k)
  have hi : ∀ k, F.inner k p = 0 := fun k =>
    tent_eq_zero (half_pos hρ) ((half_le_self hρ.le).trans (h k))
  simp [H₀, ho, hi]

theorem le_dist_of_dist_lt (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹)
    {p : Fin (N + 1) → ℝ} {l : Fin r} (h : dist p (bary (μ l)) < F.ρ) {k : Fin r} (hkl : k ≠ l) :
    F.ρ ≤ dist p (bary (μ k)) := by
  have h1 := le_dist_bary_bary hμ hdisj hkl
  have h2 := dist_triangle (bary (μ l)) p (bary (μ k))
  rw [dist_comm] at h
  linarith

/-- Near `y_l`, only the bumps of the tip `l` act. -/
theorem H₀_eq_of_dist_lt (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) (hρ : 0 < F.ρ)
    (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹) {p : Fin (N + 1) → ℝ} {l : Fin r}
    (h : dist p (bary (μ l)) < F.ρ) (t : ℝ) :
    F.H₀ f t p = f p + (clamp01 (4 * t) * F.outer l p) • (F.L f l p - f p) +
      F.inner l p • F.w f l t := by
  have hk : ∀ k, k ≠ l → F.outer k p = 0 ∧ F.inner k p = 0 := fun k hkl => by
    have := F.le_dist_of_dist_lt hμ hdisj hρle h hkl
    exact ⟨tent_eq_zero hρ this, tent_eq_zero (half_pos hρ) ((half_le_self hρ.le).trans this)⟩
  unfold H₀
  rw [Finset.sum_eq_single l (fun k _ hkl => by simp [(hk k hkl).1]) (by simp),
    Finset.sum_eq_single l (fun k _ hkl => by simp [(hk k hkl).2]) (by simp)]

/-- At a point moved by `H₀`, the tip formula holds: the outer tent is `1`, the first phase is
over, and `H₀ = L_l + φ_l w_l`. -/
theorem H₀_eq_tip (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) (hρ : 0 < F.ρ)
    (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹) {p : Fin (N + 1) → ℝ} {l : Fin r}
    (h : dist p (bary (μ l)) < F.ρ) {t : ℝ} (hw : F.inner l p • F.w f l t ≠ 0) :
    0 < F.inner l p ∧ dist p (bary (μ l)) < F.ρ / 2 ∧ 0 < clamp01 (4 * t - 1) ∧
      F.H₀ f t p = F.L f l p + F.inner l p • F.w f l t := by
  have hin : 0 < F.inner l p := by
    rcases (tent_nonneg _ _ _ : 0 ≤ F.inner l p).lt_or_eq with h' | h'
    · exact h'
    · have h0 : F.inner l p = 0 := h'.symm
      rw [h0, zero_smul] at hw
      exact absurd rfl hw
  have hτ : 0 < clamp01 (4 * t - 1) := by
    rcases (clamp01_nonneg _).lt_or_eq with h' | h'
    · exact h'
    · rw [F.w_eq_zero f h'.symm, smul_zero] at hw
      exact absurd rfl hw
  have hd : dist p (bary (μ l)) < F.ρ / 2 := dist_lt_of_tent_pos (half_pos hρ) hin
  have hout : F.outer l p = 1 := tent_eq_one hρ hd.le
  refine ⟨hin, hd, hτ, ?_⟩
  rw [F.H₀_eq_of_dist_lt f hμ hdisj hρ hρle h t, hout, clamp01_four_mul_eq_one hτ, mul_one,
    one_smul, add_sub_cancel]

/-- The near-tip estimate `‖L_l p - f p‖ < β`. -/
theorem norm_L_sub_lt {K : Cx N} {β : ℝ}
    (hnear : ∀ k, ∀ p ∈ K.space, dist p (bary (μ k)) < F.ρ →
      ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖F.D.bmap k (p - bary (μ k))‖ < β / 2)
    {p : Fin (N + 1) → ℝ} (hp : p ∈ K.space) {l : Fin r} (hl : dist p (bary (μ l)) < F.ρ) :
    ‖F.L f l p - f p‖ < β := by
  obtain ⟨hf1, hb1⟩ := hnear l p hp hl
  have : F.L f l p - f p = (f (bary (μ l)) - f p) + F.D.bmap l (p - bary (μ l)) := by
    simp only [L]
    abel
  rw [this]
  calc _ ≤ ‖f (bary (μ l)) - f p‖ + ‖F.D.bmap l (p - bary (μ l))‖ := norm_add_le _ _
    _ < β / 2 + β / 2 := by rw [norm_sub_rev]; exact add_lt_add hf1 hb1
    _ = β := by ring

/-- If the bump term vanishes, `H₀` moves `p` by less than `β`. -/
theorem dist_H₀_lt {K : Cx N} {β : ℝ} (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) (hρ : 0 < F.ρ)
    (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹)
    (hnear : ∀ k, ∀ p ∈ K.space, dist p (bary (μ k)) < F.ρ →
      ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖F.D.bmap k (p - bary (μ k))‖ < β / 2)
    {p : Fin (N + 1) → ℝ} (hp : p ∈ K.space) {l : Fin r} (hl : dist p (bary (μ l)) < F.ρ)
    (t : ℝ) :
    dist (F.H₀ f t p) (f p) < β + ‖F.inner l p • F.w f l t‖ := by
  rw [F.H₀_eq_of_dist_lt f hμ hdisj hρ hρle hl t, dist_eq_norm]
  set a := clamp01 (4 * t) * F.outer l p
  have hrw : f p + a • (F.L f l p - f p) + F.inner l p • F.w f l t - f p =
      a • (F.L f l p - f p) + F.inner l p • F.w f l t := by abel
  rw [hrw]
  have ha0 : 0 ≤ a := mul_nonneg (clamp01_nonneg _) (tent_nonneg _ _ _)
  have ha1 : a ≤ 1 := mul_le_one_of_le (clamp01_le_one _) (tent_nonneg _ _ _) (tent_le_one _ _ _)
  have hLf := F.norm_L_sub_lt f hnear hp hl
  have hA : ‖a • (F.L f l p - f p)‖ < β := by
    rw [norm_smul, Real.norm_of_nonneg ha0]
    calc a * ‖F.L f l p - f p‖ ≤ 1 * ‖F.L f l p - f p‖ :=
          mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)
      _ < β := by rw [one_mul]; exact hLf
  calc ‖a • (F.L f l p - f p) + F.inner l p • F.w f l t‖
      ≤ ‖a • (F.L f l p - f p)‖ + ‖F.inner l p • F.w f l t‖ := norm_add_le _ _
    _ < β + ‖F.inner l p • F.w f l t‖ := by linarith

/-- **Step 5.** A point moved by at least the margin `m` lands at distance `≥ η/2` from `f(|K|)`.
The far parts (`c ≥ m/(2 Qmax)`) of the rays `f yₖ + c Qₖ` keep distance `≥ η` from `f(|K|)`. -/
theorem H₀_mem_farSet {K : Cx N} {m η β Qmax : ℝ} (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) (hρ : 0 < F.ρ)
    (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹)
    (hnear : ∀ k, ∀ p ∈ K.space, dist p (bary (μ k)) < F.ρ →
      ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖F.D.bmap k (p - bary (μ k))‖ < β / 2)
    (hm : 0 < m) (hβm : β ≤ m / 4) (hβη : β ≤ η / 2) (hs : 0 ≤ F.s₀)
    (hsm : F.s₀ * ‖F.v₀‖ ≤ m / 4) (hsη : F.s₀ * ‖F.v₀‖ ≤ η / 4)
    (hQ : ∀ k, ‖F.Q f k‖ ≤ Qmax) (hQpos : 0 < Qmax)
    (hseg : ∀ k, ∀ c ∈ Set.Icc (m / (2 * Qmax)) 1, ∀ q ∈ f '' K.space,
      η ≤ dist (f (bary (μ k)) + c • (F.target - f (bary (μ k)))) q)
    (t : ℝ) {p : Fin (N + 1) → ℝ} (hp : p ∈ K.space) (hfar : m ≤ dist (F.H₀ f t p) (f p)) :
    F.H₀ f t p ∈ farSet f K η := by
  obtain ⟨l, hl⟩ : ∃ l, dist p (bary (μ l)) < F.ρ := by
    by_contra hcon
    push Not at hcon
    rw [F.H₀_eq_self f hρ hcon, dist_self] at hfar
    linarith
  have hlt := F.dist_H₀_lt f hμ hdisj hρ hρle hnear hp hl t
  have hB : 3 * m / 4 < ‖F.inner l p • F.w f l t‖ := by linarith
  have hw : F.inner l p • F.w f l t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB
    linarith
  obtain ⟨hin, -, hτ, heq⟩ := F.H₀_eq_tip f hμ hdisj hρ hρle hl hw
  -- decompose the displacement along the ray
  set c := F.inner l p * clamp01 (4 * t - 1) with hc
  set e := F.w f l t - clamp01 (4 * t - 1) • F.Q f l with he
  have hc0 : 0 ≤ c := mul_nonneg hin.le (clamp01_nonneg _)
  have hc1 : c ≤ 1 := mul_le_one_of_le (tent_le_one _ _ _) (clamp01_nonneg _) (clamp01_le_one _)
  have hsplit : F.inner l p • F.w f l t = c • F.Q f l + F.inner l p • e := by
    rw [he, smul_sub, smul_smul, hc]
    abel
  have he' : ‖F.inner l p • e‖ ≤ F.s₀ * ‖F.v₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hin.le]
    calc F.inner l p * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right (tent_le_one _ _ _)
          (norm_nonneg _)
      _ ≤ F.s₀ * ‖F.v₀‖ := by rw [one_mul]; exact F.norm_w_sub_le f hs l t
  have hcQ : m / 2 < ‖c • F.Q f l‖ := by
    have := norm_add_le (c • F.Q f l) (F.inner l p • e)
    rw [← hsplit] at this
    linarith
  have hca : m / (2 * Qmax) ≤ c := by
    rw [norm_smul, Real.norm_of_nonneg hc0] at hcQ
    have h1 : c * ‖F.Q f l‖ ≤ c * Qmax := mul_le_mul_of_nonneg_left (hQ l) hc0
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [farSet, Set.mem_ofPred_eq]
  intro q hq
  have hη := hseg l c ⟨hca, hc1⟩ q hq
  have hclose : dist (F.H₀ f t p) (f (bary (μ l)) + c • (F.target - f (bary (μ l)))) <
      η / 2 := by
    rw [heq, hsplit, dist_eq_norm]
    have : F.L f l p + (c • F.Q f l + F.inner l p • e) -
        (f (bary (μ l)) + c • (F.target - f (bary (μ l)))) =
        F.D.bmap l (p - bary (μ l)) + F.inner l p • e := by
      simp only [L, Q]
      abel
    rw [this]
    have hb := (hnear l p hp hl).2
    calc _ ≤ ‖F.D.bmap l (p - bary (μ l))‖ + ‖F.inner l p • e‖ := norm_add_le _ _
      _ < β / 2 + F.s₀ * ‖F.v₀‖ := by linarith
      _ ≤ η / 2 := by linarith
  have := dist_triangle (f (bary (μ l)) + c • (F.target - f (bary (μ l)))) (F.H₀ f t p) q
  rw [dist_comm] at hclose
  linarith

/-- Points sent far from `f(|K|)` lie in the cones over the `μⱼ`. -/
theorem exists_mem_upCone {K : Cx N} {η : ℝ} (hη : 0 < η) (hρ : 0 < F.ρ)
    (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹) (t : ℝ) {p : Fin (N + 1) → ℝ} (hp : p ∈ K.space)
    (h : F.H₀ f t p ∈ farSet f K η) : ∃ j, p ∈ upCone (μ j) := by
  by_contra hcon
  push Not at hcon
  have hfar : ∀ k, F.ρ ≤ dist p (bary (μ k)) := fun k => by
    by_contra h'
    push Not at h'
    exact hcon k (mem_upCone_of_dist_bary_lt ⟨hp.1, hp.2.1⟩ (by linarith))
  rw [F.H₀_eq_self f hρ hfar] at h
  have := h (f p) ⟨p, hp, rfl⟩
  rw [dist_self] at this
  linarith


/-- Apply `∑ₖ γₖ` to the tip equations of a coincidence: the gap identity
`∑ⱼ (1 - φⱼ τ) γⱼ(Qⱼ) = φ_{k₀} (2σ - τ) s₀`. -/
theorem sum_gap_eq (hγv : F.D.γ F.k₀ F.v₀ = 1) {t : ℝ} {z : Fin d → ℝ}
    {x : Fin r → Fin (N + 1) → ℝ}
    (htip : ∀ j, z = F.L f j (x j) + F.inner j (x j) • F.w f j t) :
    ∑ j, (1 - F.inner j (x j) * clamp01 (4 * t - 1)) * F.D.γ j (F.Q f j) =
      F.inner F.k₀ (x F.k₀) * ((2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)) * F.s₀) := by
  have hγz : ∀ j, F.D.γ j z = F.D.γ j (f (bary (μ j))) +
      F.inner j (x j) * (clamp01 (4 * t - 1) * F.D.γ j (F.Q f j)) +
      (if j = F.k₀ then
        F.inner j (x j) * ((2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)) * F.s₀) else 0) := by
    intro j
    rw [htip j]
    simp only [L, w, map_add, map_smul, F.D.γ_bmap, smul_eq_mul]
    split_ifs with hj
    · rw [hj, map_smul, hγv, smul_eq_mul]
      ring
    · rw [map_zero]
      ring
  have h0 : ∑ j, F.D.γ j z = 0 := F.D.sum_γ z
  have hQ : ∑ j, F.D.γ j (F.Q f j) = -∑ j, F.D.γ j (f (bary (μ j))) := by
    simp only [Q, map_sub, sum_sub_distrib, F.D.sum_γ, zero_sub]
  simp only [hγz, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true] at h0
  have hsplit : ∑ j, (1 - F.inner j (x j) * clamp01 (4 * t - 1)) * F.D.γ j (F.Q f j) =
      ∑ j, F.D.γ j (F.Q f j) -
        ∑ j, F.inner j (x j) * (clamp01 (4 * t - 1) * F.D.γ j (F.Q f j)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsplit, hQ]
  linarith

/-- The tip point `y` is a coincidence of `H₀` at `t = 5/8`, with value `z*`. -/
theorem H₀_bary (hμ : ∀ k, (μ k).Nonempty) (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l))
    (hρ : 0 < F.ρ) (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹) (j : Fin r) :
    F.H₀ f (5 / 8) (bary (μ j)) = F.target := by
  have h0 : dist (bary (μ j)) (bary (μ j)) < F.ρ := by rw [dist_self]; exact hρ
  rw [F.H₀_eq_of_dist_lt f hμ hdisj hρ hρle h0]
  have ho : F.outer j (bary (μ j)) = 1 := tent_eq_one hρ (by rw [dist_self]; positivity)
  have hi : F.inner j (bary (μ j)) = 1 :=
    tent_eq_one (half_pos hρ) (by rw [dist_self]; positivity)
  have h1 : clamp01 (4 * (5 / 8 : ℝ)) = 1 := clamp01_of_one_le (by norm_num)
  have h2 : clamp01 (4 * (5 / 8 : ℝ) - 1) = 1 := clamp01_of_one_le (by norm_num)
  have h3 : clamp01 (4 * (5 / 8 : ℝ) - 2) = 1 / 2 := by
    rw [show (4 * (5 / 8 : ℝ) - 2) = 1 / 2 by norm_num]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  have h4 : (2 * (1 / 2 : ℝ) - 1) * F.s₀ = 0 := by ring
  simp only [w, L, Q, ho, hi, h1, h2, h3, h4, sub_self, map_zero, add_zero, one_smul, mul_one,
    zero_smul, ite_self]
  abel

/-- Near the crossing, `H₀` is affine on the tip `j`. -/
theorem H₀_eq_affine (hμ : ∀ k, (μ k).Nonempty) (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l))
    (hρ : 0 < F.ρ) (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹) (j : Fin r) {t : ℝ}
    (ht : |t - 5 / 8| < 1 / 8) {p : Fin (N + 1) → ℝ} (hp : dist p (bary (μ j)) < F.ρ / 4) :
    F.H₀ f t p = f (bary (μ j)) + F.D.bmap j (p - bary (μ j)) + F.Q f j +
      (if j = F.k₀ then ((8 * t - 5) * F.s₀) • F.v₀ else 0) := by
  rw [abs_lt] at ht
  have hp' : dist p (bary (μ j)) < F.ρ := by linarith
  rw [F.H₀_eq_of_dist_lt f hμ hdisj hρ hρle hp']
  have ho : F.outer j p = 1 := tent_eq_one hρ (by linarith)
  have hi : F.inner j p = 1 := tent_eq_one (half_pos hρ) (by linarith)
  have h1 : clamp01 (4 * t) = 1 := clamp01_of_one_le (by linarith)
  have h2 : clamp01 (4 * t - 1) = 1 := clamp01_of_one_le (by linarith)
  have h3 : clamp01 (4 * t - 2) = 4 * t - 2 := clamp01_of_mem (by linarith) (by linarith)
  have h4 : (2 * (4 * t - 2) - 1) * F.s₀ = (8 * t - 5) * F.s₀ := by ring
  simp only [w, L, ho, hi, h1, h2, h3, h4, one_smul, mul_one]
  abel

/-- **Step 6.** The only coincidence of `H₀` on `μ` is the tip point `y` at time `5/8`. -/
theorem eq_of_mem_interPts {K : Cx N} {m η β Qmax g C : ℝ} (hμ : ∀ k, (μ k).Nonempty)
    (hdisj : ∀ k l, k ≠ l → Disjoint (μ k) (μ l)) (hμK : ∀ k, μ k ∈ K.faces) (hρ : 0 < F.ρ)
    (hρle : 2 * F.ρ ≤ ((N : ℝ) + 1)⁻¹)
    (hnear : ∀ k, ∀ p ∈ K.space, dist p (bary (μ k)) < F.ρ →
      ‖f p - f (bary (μ k))‖ < β / 2 ∧ ‖F.D.bmap k (p - bary (μ k))‖ < β / 2)
    (hm : 0 < m) (hη : 0 < η) (hβm : β ≤ m / 4) (hβη : β ≤ η / 2) (hs : 0 < F.s₀)
    (hsm : F.s₀ * ‖F.v₀‖ ≤ m / 4) (hsη : F.s₀ * ‖F.v₀‖ ≤ η / 4)
    (hQ : ∀ k, ‖F.Q f k‖ ≤ Qmax) (hQpos : 0 < Qmax)
    (hseg : ∀ k, ∀ c ∈ Set.Icc (m / (2 * Qmax)) 1, ∀ q ∈ f '' K.space,
      η ≤ dist (f (bary (μ k)) + c • (F.target - f (bary (μ k)))) q)
    (hmargin : ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (μ i)) →
      ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    (hγv : F.D.γ F.k₀ F.v₀ = 1) (hg : 0 < g) (hγQ : ∀ k, g ≤ F.D.γ k (F.Q f k))
    (hC : ∀ (u : Fin r → Fin (N + 1) → ℝ) (ζ : Fin d → ℝ) (δ : ℝ),
      (∀ k, ∀ v ∉ μ k, u k v = 0) → (∀ k, ∑ v, u k v = 0) →
      (∀ k, ‖F.D.bmap k (u k) - ζ‖ ≤ δ) → ∀ k, ‖u k‖ ≤ C * δ)
    (hsC : C * (F.s₀ * (Qmax / g + ‖F.v₀‖)) < F.ρ / 4)
    {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts (F.H₀ f t) μ) :
    t = 5 / 8 ∧ x = fun k => bary (μ k) := by
  have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hμK k) (hx.1 k)
  obtain ⟨k₁, -⟩ := hmargin x hx.1 0
  have hz : ∀ j, F.H₀ f t (x j) = F.H₀ f t (x k₁) := fun j => hx.2 j k₁
  obtain ⟨k, hk⟩ := hmargin x hx.1 (F.H₀ f t (x k₁))
  have hzU : F.H₀ f t (x k₁) ∈ farSet f K η := by
    rw [← hz k] at hk ⊢
    exact F.H₀_mem_farSet f hμ hdisj hρ hρle hnear hm hβm hβη hs.le hsm hsη hQ hQpos hseg t
      (hxK k) hk
  -- every point of the coincidence sits at its own tip
  have htip : ∀ j, 0 < F.inner j (x j) ∧ 0 < clamp01 (4 * t - 1) ∧
      F.H₀ f t (x k₁) = F.L f j (x j) + F.inner j (x j) • F.w f j t := by
    intro j
    obtain ⟨l, hl⟩ : ∃ l, dist (x j) (bary (μ l)) < F.ρ := by
      by_contra hcon
      push Not at hcon
      have := hzU (f (x j)) ⟨x j, hxK j, rfl⟩
      rw [← hz j, F.H₀_eq_self f hρ hcon, dist_self] at this
      linarith
    have hlj : l = j := by
      by_contra hne
      have := le_dist_bary_of_mem_face (hμ l) (hdisj l j hne) (hx.1 j)
      linarith
    rw [hlj] at hl
    have hw : F.inner j (x j) • F.w f j t ≠ 0 := by
      intro h0
      have h1 := F.dist_H₀_lt f hμ hdisj hρ hρle hnear (hxK j) hl t
      rw [h0, norm_zero, add_zero, hz j] at h1
      have := hzU (f (x j)) ⟨x j, hxK j, rfl⟩
      linarith
    obtain ⟨hin, -, hτ, heq⟩ := F.H₀_eq_tip f hμ hdisj hρ hρle hl hw
    exact ⟨hin, hτ, by rw [← hz j, heq]⟩
  have hgap := F.sum_gap_eq f hγv (fun j => (htip j).2.2)
  have hτ : 0 < clamp01 (4 * t - 1) := (htip k).2.1
  have hin : ∀ j, 0 < F.inner j (x j) := fun j => (htip j).1
  have hin1 : ∀ j, F.inner j (x j) ≤ 1 := fun j => tent_le_one _ _ _
  have hGpos : ∀ j, 0 < F.D.γ j (F.Q f j) := fun j => hg.trans_le (hγQ j)
  have hterm : ∀ j,
      0 ≤ (1 - F.inner j (x j) * clamp01 (4 * t - 1)) * F.D.γ j (F.Q f j) := fun j =>
    mul_nonneg (sub_nonneg.2 (mul_le_one_of_le (hin1 j) (clamp01_nonneg _) (clamp01_le_one _)))
      (hGpos j).le
  have hRHS : 0 ≤ F.inner F.k₀ (x F.k₀) *
      ((2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1)) * F.s₀) :=
    hgap ▸ sum_nonneg fun j _ => hterm j
  have h2στ : 0 ≤ 2 * clamp01 (4 * t - 2) - clamp01 (4 * t - 1) :=
    (mul_nonneg_iff_of_pos_right hs).1 ((mul_nonneg_iff_of_pos_left (hin F.k₀)).1 hRHS)
  have hσpos : 0 < clamp01 (4 * t - 2) := by linarith
  have hτ1 : clamp01 (4 * t - 1) = 1 := clamp01_sub_one_eq_one hσpos
  rw [hτ1] at hgap hterm
  have hσ1 := clamp01_le_one (4 * t - 2)
  have hsle : (2 * clamp01 (4 * t - 2) - 1) * F.s₀ ≤ F.s₀ := by nlinarith
  have hsnn : 0 ≤ (2 * clamp01 (4 * t - 2) - 1) * F.s₀ := mul_nonneg (by linarith) hs.le
  -- each gap term is at most `s₀`
  have hgapj : ∀ j, 1 - F.inner j (x j) ≤ F.s₀ / g := by
    intro j
    have h1 : (1 - F.inner j (x j) * 1) * F.D.γ j (F.Q f j) ≤
        F.inner F.k₀ (x F.k₀) * ((2 * clamp01 (4 * t - 2) - 1) * F.s₀) := by
      rw [← hgap]
      exact single_le_sum (fun j _ => hterm j) (mem_univ j)
    have h2 : F.inner F.k₀ (x F.k₀) * ((2 * clamp01 (4 * t - 2) - 1) * F.s₀) ≤ F.s₀ :=
      (mul_le_of_le_one_left hsnn (hin1 F.k₀)).trans hsle
    have h3 : (1 - F.inner j (x j)) * g ≤ (1 - F.inner j (x j)) * F.D.γ j (F.Q f j) :=
      mul_le_mul_of_nonneg_left (hγQ j) (sub_nonneg.2 (hin1 j))
    rw [le_div_iff₀ hg]
    rw [mul_one] at h1
    linarith
  -- robust transversality
  set u : Fin r → Fin (N + 1) → ℝ := fun j => x j - bary (μ j) with hu
  set ζ : Fin d → ℝ := F.H₀ f t (x k₁) - F.target with hζ
  have hu0 : ∀ j, ∀ v ∉ μ j, u j v = 0 := by
    intro j v hv
    have h1 : x j v = 0 := notMem_supp.1 fun h => hv ((hx.1 j).2 h)
    simp [hu, h1, bary_of_notMem hv]
  have husum : ∀ j, ∑ v, u j v = 0 := by
    intro j
    simp only [hu, Pi.sub_apply, sum_sub_distrib, (hx.1 j).1.2, (bary_mem_simplex (hμ j)).2,
      sub_self]
  have hdiff : ∀ j, F.D.bmap j (u j) - ζ = (1 - F.inner j (x j)) • F.Q f j -
      (if j = F.k₀ then (F.inner j (x j) * ((2 * clamp01 (4 * t - 2) - 1) * F.s₀)) • F.v₀
        else 0) := by
    intro j
    rw [hζ, (htip j).2.2]
    simp only [L, w, hτ1, one_smul, hu, Q]
    split_ifs
    · module
    · module
  have hbound : ∀ j, ‖F.D.bmap j (u j) - ζ‖ ≤ F.s₀ * (Qmax / g + ‖F.v₀‖) := by
    intro j
    rw [hdiff j]
    have hq : ‖(1 - F.inner j (x j)) • F.Q f j‖ ≤ F.s₀ / g * Qmax := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hin1 j))]
      exact mul_le_mul (hgapj j) (hQ j) (norm_nonneg _) (div_nonneg hs.le hg.le)
    have hv : ‖(if j = F.k₀ then (F.inner j (x j) * ((2 * clamp01 (4 * t - 2) - 1) * F.s₀)) •
        F.v₀ else 0)‖ ≤ F.s₀ * ‖F.v₀‖ := by
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hin j).le hsnn)]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hsnn (hin1 j)).trans hsle)
          (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg hs.le (norm_nonneg _)
    calc _ ≤ ‖(1 - F.inner j (x j)) • F.Q f j‖ + ‖(if j = F.k₀ then
            (F.inner j (x j) * ((2 * clamp01 (4 * t - 2) - 1) * F.s₀)) • F.v₀ else 0)‖ :=
          norm_sub_le _ _
      _ ≤ F.s₀ / g * Qmax + F.s₀ * ‖F.v₀‖ := add_le_add hq hv
      _ = F.s₀ * (Qmax / g + ‖F.v₀‖) := by ring
  have hsmall := hC u ζ _ hu0 husum hbound
  -- all points are on the plateaus of the inner tents
  have hone : ∀ j, F.inner j (x j) = 1 := fun j =>
    tent_eq_one (half_pos hρ) (by
      have : dist (x j) (bary (μ j)) = ‖u j‖ := dist_eq_norm _ _
      linarith [hsmall j])
  simp only [hone, mul_one, sub_self, zero_mul, sum_const_zero, one_mul] at hgap
  have hσ : clamp01 (4 * t - 2) = 1 / 2 := by
    have := (mul_eq_zero.1 hgap.symm).resolve_right hs.ne'
    linarith
  have ht : t = 5 / 8 := by
    by_cases h1 : 4 * t - 2 ≤ 0
    · rw [clamp01_of_nonpos h1] at hσ
      norm_num at hσ
    by_cases h2 : 1 ≤ 4 * t - 2
    · rw [clamp01_of_one_le h2] at hσ
      norm_num at hσ
    rw [clamp01_of_mem (by linarith) (by linarith)] at hσ
    linarith
  refine ⟨ht, funext fun j => ?_⟩
  have hzero : ∀ j, ‖F.D.bmap j (u j) - ζ‖ ≤ 0 := fun j => by
    rw [hdiff j, hone j, hσ]
    norm_num
  have := hC u ζ 0 hu0 husum hzero j
  rw [mul_zero] at this
  have h0 : u j = 0 := norm_le_zero_iff.1 this
  exact sub_eq_zero.1 h0

end FingerData

end AdmissiblePrescribable

end
