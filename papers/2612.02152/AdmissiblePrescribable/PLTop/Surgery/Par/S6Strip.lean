module

public import AdmissiblePrescribable.PLTop.Surgery.STau

@[expose] public section

/-!
# The U-strip in the crossing level set (C1♭, abstract part of the new ball `δ`)

Box coordinates `(t, m)`, `m ∈ ℝ^k`, the push `τ = τfun μ' c₂ m₀ r` (sup norm) and the collar
depth `dp μ t = min t (min μ (1 − t))`. The crossing level set is `{dp t = τ m}`. The parameters
(`Prm`): `0 < μ < 1/4`, `μ < μ'`, `0 < c₂`, `μ / c₂ < r`, and an index `i₀` with
`r < a := m₀ i₀ ≤ 1/2` and `|m₀ j| < bw := (r − μ/c₂)/2` for `j ≠ i₀`.

Near the strip `|m j − m₀ j| ≤ bw` (`j ≠ i₀`) the level set is the product of the U-curve

`θ ↦ (Tc θ, yc θ)`, `θ ∈ [−a, 1 + a]`, in the `(t, y = m i₀ − a)`-plane:
`(0, −r − a) → (0, −r) → (μ, −r + μ/c₂) → (1 − μ, −r + μ/c₂) → (1, −r) → (1, −r − a)`

with the cube of the other coordinates. The strip is parametrised by the cube,
`φ u = (Tc (th (u i₀)), mc u)`:
* `cross`: `φ(I^k)` lies in the level set;
* `cross_inv`: conversely, every point of the level set in the strip is on the U-curve;
* `rc_cl`: the U-curve is injective even after clamping `t` to `[μ, 1 − μ]` (`cl`);
* `near_wX`, `near_wY`: near `wX ↦ (0, 0)`, resp. `wY ↦ (1, 0)`, `φ` is
  `(0, cX ⊙ (u − wX))`, resp. `(1, cY ⊙ (u − wY))`;
* `isPL_φ`: `φ` is PL; `prod_cY`: the orientation flips between the ends.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace SBox

namespace S6

variable {k : ℕ}

/-- The parameters of the push and the strip. -/
structure Prm (k : ℕ) (μ : ℝ) where
  μ' : ℝ
  c₂ : ℝ
  r : ℝ
  m₀ : Fin k → ℝ
  i₀ : Fin k
  hμ : 0 < μ
  hμ4 : μ < 1 / 4
  hμ' : μ < μ'
  hc₂ : 0 < c₂
  hρ : c₂⁻¹ * μ < r
  hr : r < m₀ i₀
  ha : m₀ i₀ ≤ 1 / 2
  hm₀ : ∀ j, j ≠ i₀ → |m₀ j| < (r - c₂⁻¹ * μ) / 2

variable {μ : ℝ} (P : Prm k μ)

/-- The collar depth (`Data.dep`). -/
def dp (μ t : ℝ) : ℝ := min t (min μ (1 - t))

/-- The `t`-coordinate of the U-curve. -/
def Tc (θ : ℝ) : ℝ := max 0 (min 1 θ)

namespace Prm

/-- The `i₀`-coordinate of the push centre. -/
def a : ℝ := P.m₀ P.i₀

/-- The half-width of the strip. -/
def bw : ℝ := (P.r - P.c₂⁻¹ * μ) / 2

/-- The U-curve parameter from the cube coordinate. -/
def th (s : ℝ) : ℝ := -P.a + (1 + 2 * P.a) * s

/-- The `y = m i₀ − a`-coordinate of the U-curve. -/
def yc (θ : ℝ) : ℝ := -P.r + P.c₂⁻¹ * dp μ (Tc θ) - max 0 (-θ) - max 0 (θ - 1)

/-- The `m`-coordinates of the strip. -/
def mc (u : Fin k → ℝ) : Fin k → ℝ :=
  fun j => if j = P.i₀ then P.a + P.yc (P.th (u P.i₀)) else P.m₀ j + P.bw * (2 * u j - 1)

/-- **The strip parametrisation.** -/
def φ (u : Fin k → ℝ) : ℝ × (Fin k → ℝ) := (Tc (P.th (u P.i₀)), P.mc u)

/-- The push. -/
def tauS : (Fin k → ℝ) → ℝ := τfun P.μ' P.c₂ P.m₀ P.r

/-- Reconstructing `θ` from the clamped `t` and `y`. -/
def rc (c y : ℝ) : ℝ :=
  if c ≤ μ then (if y ≤ -P.r then y + P.r else P.c₂ * (y + P.r))
  else if 1 - μ ≤ c then (if y ≤ -P.r then 1 - (y + P.r) else 1 - P.c₂ * (y + P.r))
  else c

/-- The end points. -/
def wX : Fin k → ℝ :=
  fun j => if j = P.i₀ then P.r / (1 + 2 * P.a) else (1 - P.m₀ j / P.bw) / 2

def wY : Fin k → ℝ :=
  fun j => if j = P.i₀ then (1 + 2 * P.a - P.r) / (1 + 2 * P.a) else (1 - P.m₀ j / P.bw) / 2

/-- The linear parts of `φ` at the ends. -/
def cX : Fin k → ℝ := fun j => if j = P.i₀ then 1 + 2 * P.a else 2 * P.bw

def cY : Fin k → ℝ := fun j => if j = P.i₀ then -(1 + 2 * P.a) else 2 * P.bw

end Prm

/-- Clamping `t` to `[μ, 1 − μ]`. -/
def cl (μ t : ℝ) : ℝ := max μ (min (1 - μ) t)

/-- The diagonal linear map. -/
def diagL (c : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ :=
  LinearMap.pi fun j => c j • LinearMap.proj j

theorem diagL_apply (c v : Fin k → ℝ) (j : Fin k) : diagL c v j = c j * v j := by
  simp [diagL]

/-! ### Elementary facts -/

theorem ite_t {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem Tc_of_nonpos {θ : ℝ} (h : θ ≤ 0) : Tc θ = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem Tc_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Tc θ = θ := by
  rw [Tc, min_eq_right h1, max_eq_right h0]

theorem Tc_of_one_le {θ : ℝ} (h : 1 ≤ θ) : Tc θ = 1 := by
  rw [Tc, min_eq_left h, max_eq_right zero_le_one]

theorem Tc_mem (θ : ℝ) : Tc θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem dp_nonneg (hμ : 0 ≤ μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ dp μ t :=
  le_min ht.1 (le_min hμ (by linarith [ht.2]))

theorem dp_le (t : ℝ) : dp μ t ≤ μ := (min_le_right _ _).trans (min_le_left _ _)

theorem dp_zero (hμ : 0 ≤ μ) : dp μ 0 = 0 := min_eq_left (le_min hμ (by norm_num))

theorem dp_one (hμ : 0 ≤ μ) : dp μ 1 = 0 := by
  rw [dp, sub_self, min_eq_right hμ, min_eq_right zero_le_one]

theorem dp_of_neg (hμ : 0 ≤ μ) {t : ℝ} (ht : t < 0) : dp μ t = t :=
  min_eq_left (le_min (by linarith) (by linarith))

theorem dp_of_gt (hμ : 0 ≤ μ) {t : ℝ} (ht : 1 < t) : dp μ t = 1 - t := by
  rw [dp, min_eq_right (by linarith : 1 - t ≤ μ), min_eq_right (by linarith)]

theorem dp_lo (hμ4 : μ < 1 / 4) {t : ℝ} (ht : t ≤ μ) : dp μ t = t :=
  min_eq_left (le_min ht (by linarith))

theorem dp_mid {t : ℝ} (h1 : μ ≤ t) (h2 : t ≤ 1 - μ) : dp μ t = μ := by
  rw [dp, min_eq_left (by linarith : μ ≤ 1 - t), min_eq_right h1]

theorem dp_hi (hμ4 : μ < 1 / 4) {t : ℝ} (ht : 1 - μ ≤ t) : dp μ t = 1 - t := by
  rw [dp, min_eq_right (by linarith : 1 - t ≤ μ), min_eq_right (by linarith)]

theorem cl_of_le {t : ℝ} (h : t ≤ μ) : cl μ t = μ :=
  max_eq_left ((min_le_right _ _).trans h)

theorem cl_of_mem {t : ℝ} (h1 : μ ≤ t) (h2 : t ≤ 1 - μ) : cl μ t = t := by
  rw [cl, min_eq_right h2, max_eq_right h1]

theorem cl_of_ge (hμ4 : μ < 1 / 4) {t : ℝ} (h : 1 - μ ≤ t) : cl μ t = 1 - μ := by
  rw [cl, min_eq_left h, max_eq_right (by linarith)]

theorem cl_mem (hμ4 : μ < 1 / 4) (t : ℝ) : cl μ t ∈ Icc μ (1 - μ) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The sup norm is attained at a dominating coordinate. -/
theorem norm_eq_of_dom {v : Fin k → ℝ} {i : Fin k} (h : ∀ j, |v j| ≤ |v i|) : ‖v‖ = |v i| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]; exact h j) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i)

/-- Scaling the push: `λ · τfun μ' c₂ m₀ r = τfun (λ μ') (λ c₂) m₀ r`. -/
theorem τfun_mul {lam : ℝ} (hlam : 0 ≤ lam) (μ' c₂ : ℝ) (m₀ : Fin k → ℝ) (r : ℝ)
    (m : Fin k → ℝ) : lam * τfun μ' c₂ m₀ r m = τfun (lam * μ') (lam * c₂) m₀ r m := by
  rw [τfun, τfun, mul_min_of_nonneg _ _ hlam, mul_assoc]

/-- **The fixed push centre** `m₀ = Pi.single i₀ (1/4)` with plateau `2μ`, support radius
`r ∈ (0, 1/8]` and slope `4μ/r` (the instantiation's `τfun (T/2) (T/r_τ) m₀ r_τ`, `μ = T/4`),
scaled by the collar factor `λ > 1/2` (the crossing set is `{λ τ = dep}`). -/
def Prm.ofSingle (i₀ : Fin k) (hμ : 0 < μ) (hμ4 : μ < 1 / 4) (r : ℝ) (hr0 : 0 < r)
    (hr : r ≤ 1 / 8) (lam : ℝ) (hlam : 1 / 2 < lam) : Prm k μ where
  μ' := lam * (2 * μ)
  c₂ := lam * (4 * μ / r)
  r := r
  m₀ := Pi.single i₀ (1 / 4)
  i₀ := i₀
  hμ := hμ
  hμ4 := hμ4
  hμ' := by nlinarith
  hc₂ := mul_pos (by linarith) (div_pos (by linarith) hr0)
  hρ := by
    have : (lam * (4 * μ / r))⁻¹ * μ = r / (4 * lam) := by
      field_simp
    rw [this, div_lt_iff₀ (by linarith)]; nlinarith
  hr := by simp; linarith
  ha := by simp; norm_num
  hm₀ j hj := by
    have : (lam * (4 * μ / r))⁻¹ * μ = r / (4 * lam) := by field_simp
    rw [Pi.single_eq_of_ne hj, abs_zero, this]
    have : r / (4 * lam) < r := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith

namespace Prm

/-! ### The constants -/

theorem hc₂inv : 0 < P.c₂⁻¹ := inv_pos.2 P.hc₂

theorem hcμ : 0 < P.c₂⁻¹ * μ := mul_pos P.hc₂inv P.hμ

theorem hcc (x : ℝ) : P.c₂ * (P.c₂⁻¹ * x) = x := mul_inv_cancel_left₀ P.hc₂.ne' x

theorem hbw : 0 < P.bw := by have := P.hρ; unfold bw; linarith

theorem hbw2 : 2 * P.bw = P.r - P.c₂⁻¹ * μ := by unfold bw; ring

theorem hr0 : 0 < P.r := by have := P.hρ; have := P.hcμ; linarith

theorem ha0 : 0 < P.a := by have := P.hr; have := P.hr0; unfold a; linarith

theorem ha1 : 0 < 1 + 2 * P.a := by have := P.ha0; linarith

theorem hra : P.r < P.a := P.hr

theorem ha2 : P.a ≤ 1 / 2 := P.ha

theorem hm₀' {j : Fin k} (hj : j ≠ P.i₀) : |P.m₀ j| < P.bw := P.hm₀ j hj

/-! ### The U-curve -/

theorem inv_mul_dp_le (t : ℝ) : P.c₂⁻¹ * dp μ t ≤ P.c₂⁻¹ * μ :=
  mul_le_mul_of_nonneg_left (dp_le t) P.hc₂inv.le

theorem inv_mul_dp_nonneg (θ : ℝ) : 0 ≤ P.c₂⁻¹ * dp μ (Tc θ) :=
  mul_nonneg P.hc₂inv.le (dp_nonneg P.hμ.le (Tc_mem θ))

theorem yc_le (θ : ℝ) : P.yc θ ≤ -(2 * P.bw) := by
  have := P.inv_mul_dp_le (Tc θ)
  have h1 := le_max_left 0 (-θ)
  have h2 := le_max_left 0 (θ - 1)
  rw [yc, P.hbw2]; linarith

theorem yc_of_nonpos {θ : ℝ} (h : θ ≤ 0) : P.yc θ = -P.r + θ := by
  rw [yc, Tc_of_nonpos h, dp_zero P.hμ.le, mul_zero, max_eq_right (by linarith : (0 : ℝ) ≤ -θ),
    max_eq_left (by linarith : θ - 1 ≤ 0)]
  ring

theorem yc_of_one_le {θ : ℝ} (h : 1 ≤ θ) : P.yc θ = -P.r - (θ - 1) := by
  rw [yc, Tc_of_one_le h, dp_one P.hμ.le, mul_zero, max_eq_left (by linarith : -θ ≤ 0),
    max_eq_right (by linarith : (0 : ℝ) ≤ θ - 1)]
  ring

theorem yc_of_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    P.yc θ = -P.r + P.c₂⁻¹ * dp μ θ := by
  rw [yc, Tc_of_mem h0 h1, max_eq_left (by linarith : -θ ≤ 0),
    max_eq_left (by linarith : θ - 1 ≤ 0)]
  ring

theorem yc_gt {θ : ℝ} (h1 : -P.a < θ) (h2 : θ < 1 + P.a) : -P.r - P.a < P.yc θ := by
  rcases le_total θ 0 with h | h
  · rw [P.yc_of_nonpos h]; linarith
  rcases le_total θ 1 with h' | h'
  · have := P.inv_mul_dp_nonneg θ
    rw [P.yc_of_mem h h']
    rw [Tc_of_mem h h'] at this
    linarith [P.ha0]
  · rw [P.yc_of_one_le h']; linarith

theorem th_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : P.th s ∈ Icc (-P.a) (1 + P.a) := by
  have := P.ha0
  rw [th]; constructor <;> nlinarith [h.1, h.2]

theorem th_mem_Ioo {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : P.th s ∈ Ioo (-P.a) (1 + P.a) := by
  have := P.ha0
  rw [th]; constructor <;> nlinarith

theorem th_injective {s s' : ℝ} (h : P.th s = P.th s') : s = s' := by
  unfold th at h
  have := P.ha1
  have h' : (1 + 2 * P.a) * (s - s') = 0 := by linarith
  rcases mul_eq_zero.1 h' with h'' | h''
  · linarith
  · linarith

/-- **The push on the strip.** -/
theorem tauS_eq {m : Fin k → ℝ} (hdom : ∀ j, j ≠ P.i₀ → |m j - P.m₀ j| ≤ P.bw)
    (hy : m P.i₀ - P.a ≤ -P.bw) :
    P.tauS m = min P.μ' (P.c₂ * max 0 (m P.i₀ - P.a + P.r)) := by
  have hb := P.hbw
  have hi : (m - P.m₀ : Fin k → ℝ) P.i₀ = m P.i₀ - P.a := rfl
  have hn : ‖m - P.m₀‖ = P.a - m P.i₀ := by
    rw [norm_eq_of_dom (i := P.i₀), hi, abs_of_nonpos (by linarith)]
    · ring
    · intro j
      rw [hi, abs_of_nonpos (a := m P.i₀ - P.a) (by linarith)]
      by_cases hj : j = P.i₀
      · subst hj; rw [hi, abs_of_nonpos (by linarith)]
      · have h2 : (m - P.m₀ : Fin k → ℝ) j = m j - P.m₀ j := rfl
        rw [h2]; have := hdom j hj; linarith
  rw [tauS, τfun, hn]
  congr 3
  ring

theorem mc_self (u : Fin k → ℝ) : P.mc u P.i₀ = P.a + P.yc (P.th (u P.i₀)) := by
  simp [mc]

theorem mc_ne {j : Fin k} (hj : j ≠ P.i₀) (u : Fin k → ℝ) :
    P.mc u j = P.m₀ j + P.bw * (2 * u j - 1) := by
  simp [mc, hj]

theorem abs_bw_le {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : |P.bw * (2 * s - 1)| ≤ P.bw := by
  have := P.hbw
  rw [abs_le]; constructor <;> nlinarith [h.1, h.2]

theorem abs_bw_lt {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : |P.bw * (2 * s - 1)| < P.bw := by
  have := P.hbw
  rw [abs_lt]; constructor <;> nlinarith

theorem mc_dom {u : Fin k → ℝ} (hu : u ∈ Icc (0 : Fin k → ℝ) 1) :
    ∀ j, j ≠ P.i₀ → |P.mc u j - P.m₀ j| ≤ P.bw := fun j hj => by
  rw [P.mc_ne hj, add_sub_cancel_left]; exact P.abs_bw_le ⟨hu.1 j, hu.2 j⟩

/-- **The strip lies in the crossing level set.** -/
theorem cross {u : Fin k → ℝ} (hu : u ∈ Icc (0 : Fin k → ℝ) 1) :
    dp μ (Tc (P.th (u P.i₀))) = P.tauS (P.mc u) := by
  have hle := P.yc_le (P.th (u P.i₀))
  have hb := P.hbw
  have hμ' := P.hμ'
  have hμ := P.hμ
  rw [P.tauS_eq (P.mc_dom hu) (by rw [mc_self]; linarith), mc_self]
  set θ := P.th (u P.i₀)
  rcases le_total θ 0 with h | h
  · rw [Tc_of_nonpos h, dp_zero hμ.le, P.yc_of_nonpos h,
      max_eq_left (by linarith : P.a + (-P.r + θ) - P.a + P.r ≤ 0), mul_zero,
      min_eq_right (by linarith)]
  rcases le_total θ 1 with h' | h'
  · have hd := dp_le (μ := μ) θ
    have hd0 := dp_nonneg hμ.le ⟨h, h'⟩
    rw [Tc_of_mem h h', P.yc_of_mem h h']
    have : P.a + (-P.r + P.c₂⁻¹ * dp μ θ) - P.a + P.r = P.c₂⁻¹ * dp μ θ := by ring
    rw [this, max_eq_right (mul_nonneg P.hc₂inv.le hd0), P.hcc, min_eq_right (by linarith)]
  · rw [Tc_of_one_le h', dp_one hμ.le, P.yc_of_one_le h',
      max_eq_left (by linarith : P.a + (-P.r - (θ - 1)) - P.a + P.r ≤ 0), mul_zero,
      min_eq_right (by linarith)]

/-- **The level set near the strip is the U-curve.** -/
theorem cross_inv {t : ℝ} {m : Fin k → ℝ}
    (hdom : ∀ j, j ≠ P.i₀ → |m j - P.m₀ j| ≤ P.bw) (hm1 : -P.r ≤ m P.i₀)
    (hm2 : m P.i₀ ≤ P.a - P.bw) (hc : dp μ t = P.tauS m) :
    ∃ θ ∈ Icc (-P.a) (1 + P.a), Tc θ = t ∧ P.a + P.yc θ = m P.i₀ := by
  have hμ := P.hμ
  have hμ' := P.hμ'
  have hc₂ := P.hc₂
  rw [P.tauS_eq hdom (by linarith)] at hc
  have hτ0 : 0 ≤ min P.μ' (P.c₂ * max 0 (m P.i₀ - P.a + P.r)) :=
    le_min (by linarith) (mul_nonneg hc₂.le (le_max_left _ _))
  have ht0 : 0 ≤ t := by
    rcases lt_or_ge t 0 with h | h
    · rw [dp_of_neg hμ.le h] at hc; linarith
    · exact h
  have ht1 : t ≤ 1 := by
    rcases lt_or_ge 1 t with h | h
    · rw [dp_of_gt hμ.le h] at hc; linarith
    · exact h
  rcases le_total (m P.i₀ - P.a + P.r) 0 with hy | hy
  · rw [max_eq_left hy, mul_zero, min_eq_right (by linarith)] at hc
    have : t = 0 ∨ t = 1 := by
      unfold dp at hc
      rcases le_total t (min μ (1 - t)) with h | h
      · rw [min_eq_left h] at hc; exact Or.inl hc
      · rw [min_eq_right h] at hc
        rcases le_total μ (1 - t) with h' | h'
        · rw [min_eq_left h'] at hc; linarith
        · rw [min_eq_right h'] at hc; right; linarith
    rcases this with rfl | rfl
    · refine ⟨m P.i₀ - P.a + P.r, ⟨by linarith, by linarith [P.ha0]⟩, Tc_of_nonpos hy, ?_⟩
      rw [P.yc_of_nonpos hy]; ring
    · refine ⟨1 - (m P.i₀ - P.a + P.r), ⟨by linarith [P.ha0], by linarith⟩,
        Tc_of_one_le (by linarith), ?_⟩
      rw [P.yc_of_one_le (by linarith)]; ring
  · rw [max_eq_right hy] at hc
    have hdl := dp_le (μ := μ) t
    have hc' : dp μ t = P.c₂ * (m P.i₀ - P.a + P.r) := by
      rcases le_total P.μ' (P.c₂ * (m P.i₀ - P.a + P.r)) with h | h
      · rw [min_eq_left h] at hc; linarith
      · rw [min_eq_right h] at hc; exact hc
    refine ⟨t, ⟨by linarith [P.ha0], by linarith [P.ha0]⟩, Tc_of_mem ht0 ht1, ?_⟩
    rw [P.yc_of_mem ht0 ht1, hc', inv_mul_cancel_left₀ hc₂.ne']; ring

/-- **The clamped U-curve determines `θ`.** -/
theorem rc_cl (θ : ℝ) : P.rc (cl μ (Tc θ)) (P.yc θ) = θ := by
  have hμ := P.hμ
  have hμ4 := P.hμ4
  have hpos := P.hc₂inv
  have hcμ := P.hcμ
  rcases le_total θ 0 with h | h
  · rw [Tc_of_nonpos h, cl_of_le hμ.le, P.yc_of_nonpos h, rc, ite_t le_rfl,
      ite_t (by linarith)]
    ring
  rcases le_total θ μ with h1 | h1
  · rw [Tc_of_mem h (by linarith), cl_of_le h1, P.yc_of_mem h (by linarith), dp_lo hμ4 h1, rc,
      ite_t le_rfl]
    split_ifs with hy
    · have : P.c₂⁻¹ * θ ≤ 0 := by linarith
      have : θ ≤ 0 := by nlinarith
      obtain rfl : θ = 0 := by linarith
      ring
    · rw [show -P.r + P.c₂⁻¹ * θ + P.r = P.c₂⁻¹ * θ by ring, P.hcc]
  rcases le_total θ (1 - μ) with h2 | h2
  · rw [Tc_of_mem h (by linarith), cl_of_mem h1 h2, P.yc_of_mem h (by linarith), dp_mid h1 h2, rc]
    split_ifs with ha hb hc' hd
    · linarith
    · rw [show -P.r + P.c₂⁻¹ * μ + P.r = P.c₂⁻¹ * μ by ring, P.hcc]; linarith
    · linarith
    · rw [show -P.r + P.c₂⁻¹ * μ + P.r = P.c₂⁻¹ * μ by ring, P.hcc]; linarith
    · rfl
  rcases le_total θ 1 with h3 | h3
  · rw [Tc_of_mem h h3, cl_of_ge hμ4 h2, P.yc_of_mem h h3, dp_hi hμ4 h2, rc,
      ite_f (by linarith), ite_t le_rfl]
    split_ifs with hy
    · have : P.c₂⁻¹ * (1 - θ) ≤ 0 := by linarith
      have : 1 - θ ≤ 0 := by nlinarith
      obtain rfl : θ = 1 := by linarith
      ring
    · rw [show -P.r + P.c₂⁻¹ * (1 - θ) + P.r = P.c₂⁻¹ * (1 - θ) by ring, P.hcc]
      ring
  · rw [Tc_of_one_le h3, cl_of_ge hμ4 (by linarith), P.yc_of_one_le h3, rc,
      ite_f (by linarith), ite_t le_rfl, ite_t (by linarith)]
    ring

/-! ### The ends -/

theorem wX_self : P.wX P.i₀ = P.r / (1 + 2 * P.a) := by simp [wX]

theorem wY_self : P.wY P.i₀ = (1 + 2 * P.a - P.r) / (1 + 2 * P.a) := by simp [wY]

theorem near_wX :
    ∀ᶠ u in 𝓝 P.wX, Tc (P.th (u P.i₀)) = 0 ∧ P.mc u = diagL P.cX (u - P.wX) := by
  have h1 := P.ha1
  have hc : Tendsto (fun u : Fin k → ℝ => u P.i₀) (𝓝 P.wX) (𝓝 (P.r / (1 + 2 * P.a))) := by
    have := (continuous_apply P.i₀).tendsto P.wX
    rwa [P.wX_self] at this
  have hlt : P.r / (1 + 2 * P.a) < P.a / (1 + 2 * P.a) := div_lt_div_of_pos_right P.hra h1
  filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with u hu
  have hu' : u P.i₀ * (1 + 2 * P.a) < P.a := (lt_div_iff₀ h1).1 hu
  have hθ : P.th (u P.i₀) ≤ 0 := by unfold th; linarith
  refine ⟨Tc_of_nonpos hθ, funext fun j => ?_⟩
  rw [diagL_apply]
  by_cases hj : j = P.i₀
  · subst hj
    rw [mc_self, P.yc_of_nonpos hθ]
    simp only [cX, wX, Pi.sub_apply, ite_true, th]
    have e : (1 + 2 * P.a) * (P.r / (1 + 2 * P.a)) = P.r := mul_div_cancel₀ _ h1.ne'
    linear_combination e
  · rw [P.mc_ne hj]
    have hb := P.hbw.ne'
    simp only [cX, wX, Pi.sub_apply, hj, ite_false]
    field_simp
    ring

theorem near_wY :
    ∀ᶠ u in 𝓝 P.wY, Tc (P.th (u P.i₀)) = 1 ∧ P.mc u = diagL P.cY (u - P.wY) := by
  have h1 := P.ha1
  have hc : Tendsto (fun u : Fin k → ℝ => u P.i₀) (𝓝 P.wY)
      (𝓝 ((1 + 2 * P.a - P.r) / (1 + 2 * P.a))) := by
    have := (continuous_apply P.i₀).tendsto P.wY
    rwa [P.wY_self] at this
  have hlt : (1 + P.a) / (1 + 2 * P.a) < (1 + 2 * P.a - P.r) / (1 + 2 * P.a) :=
    div_lt_div_of_pos_right (by linarith [P.hra]) h1
  filter_upwards [hc.eventually (Ioi_mem_nhds hlt)] with u hu
  have hu' : 1 + P.a < u P.i₀ * (1 + 2 * P.a) := (div_lt_iff₀ h1).1 hu
  have hθ : 1 ≤ P.th (u P.i₀) := by unfold th; linarith
  refine ⟨Tc_of_one_le hθ, funext fun j => ?_⟩
  rw [diagL_apply]
  by_cases hj : j = P.i₀
  · subst hj
    rw [mc_self, P.yc_of_one_le hθ]
    simp only [cY, wY, Pi.sub_apply, ite_true, th]
    have e : (1 + 2 * P.a) * ((1 + 2 * P.a - P.r) / (1 + 2 * P.a)) = 1 + 2 * P.a - P.r :=
      mul_div_cancel₀ _ h1.ne'
    linear_combination -e
  · rw [P.mc_ne hj]
    have hb := P.hbw.ne'
    simp only [cY, wY, Pi.sub_apply, hj, ite_false]
    field_simp
    ring

theorem half_mem {j : Fin k} (hj : j ≠ P.i₀) :
    0 < (1 - P.m₀ j / P.bw) / 2 ∧ (1 - P.m₀ j / P.bw) / 2 < 1 := by
  have hb := P.hbw
  have h := abs_lt.1 (P.hm₀' hj)
  have h1 : P.m₀ j / P.bw < 1 := (div_lt_one hb).2 h.2
  have h2 : -1 < P.m₀ j / P.bw := by rw [lt_div_iff₀ hb]; linarith
  constructor <;> linarith

theorem wX_mem_interior : P.wX ∈ interior (unitCube k) := by
  refine mem_interior_unitCube.2 fun j => ?_
  by_cases hj : j = P.i₀
  · subst hj; rw [P.wX_self]
    have := P.ha1; have := P.hr0; have := P.hra
    exact ⟨div_pos P.hr0 P.ha1, (div_lt_one P.ha1).2 (by linarith)⟩
  · simp only [wX, hj, ite_false]; exact P.half_mem hj

theorem wY_mem_interior : P.wY ∈ interior (unitCube k) := by
  refine mem_interior_unitCube.2 fun j => ?_
  by_cases hj : j = P.i₀
  · subst hj; rw [P.wY_self]
    have := P.ha1; have := P.hr0; have := P.hra
    exact ⟨div_pos (by linarith) P.ha1, (div_lt_one P.ha1).2 (by linarith)⟩
  · simp only [wY, hj, ite_false]; exact P.half_mem hj

/-! ### Orientation at the ends (for `EndFrames.hflip`, `Par/IntOrPre.lean`) -/

theorem prod_cX_pos : 0 < ∏ j, P.cX j :=
  Finset.prod_pos fun j _ => by
    unfold cX; split_ifs
    · exact P.ha1
    · linarith [P.hbw]

theorem prod_cY : ∏ j, P.cY j = -∏ j, P.cX j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ P.i₀),
    ← Finset.mul_prod_erase _ P.cX (Finset.mem_univ P.i₀)]
  have : ∏ j ∈ Finset.univ.erase P.i₀, P.cY j = ∏ j ∈ Finset.univ.erase P.i₀, P.cX j :=
    Finset.prod_congr rfl fun j hj => by simp [cX, cY, Finset.ne_of_mem_erase hj]
  rw [this]
  simp only [cX, cY, ite_true]
  ring

end Prm

theorem det_diagL (c : Fin k → ℝ) : LinearMap.det (diagL c) = ∏ j, c j := by
  have : diagL c = Matrix.toLin' (Matrix.diagonal c) :=
    LinearMap.ext fun v => funext fun j => by
      rw [diagL_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [this, LinearMap.det_toLin', Matrix.det_diagonal]

/-! ### PL -/

theorem isPL_dp (μ : ℝ) : TauCeti.IsPiecewiseAffineOn (dp μ) univ :=
  (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).min
    ((TauCeti.isPiecewiseAffineOn_const μ _).min
      ((TauCeti.isPiecewiseAffineOn_const 1 _).sub
        (TauCeti.isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ)))

theorem Prm.isPL_φ : TauCeti.IsPiecewiseAffineOn P.φ univ := by
  have hu : TauCeti.IsPiecewiseAffineOn (fun u : Fin k → ℝ => u P.i₀) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) P.i₀).toContinuousAffineMap univ
  have hθ : TauCeti.IsPiecewiseAffineOn (fun u : Fin k → ℝ => P.th (u P.i₀)) univ :=
    (TauCeti.isPiecewiseAffineOn_const (-P.a) _).add (Box.pl_const_mul hu (1 + 2 * P.a))
  have hT : TauCeti.IsPiecewiseAffineOn (fun u : Fin k → ℝ => Tc (P.th (u P.i₀))) univ :=
    (TauCeti.isPiecewiseAffineOn_const 0 _).max ((TauCeti.isPiecewiseAffineOn_const 1 _).min hθ)
  have hy : TauCeti.IsPiecewiseAffineOn (fun u : Fin k → ℝ => P.yc (P.th (u P.i₀))) univ :=
    (((TauCeti.isPiecewiseAffineOn_const (-P.r) _).add
      (Box.pl_const_mul ((isPL_dp μ).comp hT (mapsTo_univ _ _)) P.c₂⁻¹)).sub
      ((TauCeti.isPiecewiseAffineOn_const 0 _).max (Box.pl_const_mul hθ (-1) |>.congr
        fun _ _ => by ring))).sub
      ((TauCeti.isPiecewiseAffineOn_const 0 _).max
        (hθ.sub (TauCeti.isPiecewiseAffineOn_const 1 _)))
  refine hT.prodMk (Box.pl_pi fun j => ?_)
  by_cases hj : j = P.i₀
  · subst hj
    exact ((TauCeti.isPiecewiseAffineOn_const P.a _).add hy).congr fun u _ => by
      simp [Prm.mc]
  · have hj' : TauCeti.IsPiecewiseAffineOn (fun u : Fin k → ℝ => u j) univ :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).toContinuousAffineMap univ
    exact ((TauCeti.isPiecewiseAffineOn_const (P.m₀ j) _).add
      (Box.pl_const_mul ((Box.pl_const_mul hj' 2).sub
        (TauCeti.isPiecewiseAffineOn_const 1 _)) P.bw)).congr fun u _ => by simp [Prm.mc, hj]

end S6

end SBox

end AdmissiblePrescribable
