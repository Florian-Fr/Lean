module

public import AdmissiblePrescribable.PLTop.PLKit.Polygon
public import AdmissiblePrescribable.PLTop.PLKit.StepFrame

@[expose] public section

/-!
# The box map of the Whitney move (C2♭)

Box coordinates `(t, y)`, `t ∈ [-T, 1 + T]`, `‖y‖ ≤ 1` (sup norm), `ψ t y = u_X + M (t, ε₁ y)`.
The new map on the box is one global formula `Q t y = base t ‖y‖ + yv t y`:

* `base t ρ`: the core curve. For `ρ ≥ 1/2` it is `α t = F (ψ t 0)`; on the band
  `1/4 ≤ ρ ≤ 1/2` it slides along `α` to `[μ, 1 - μ]`, runs through the cone from `c` over the
  polygons of `α` and `β̂`, and slides back along `β̂`; for `ρ ≤ 1/4` it is the pushed core
  `β (s t) + disp t (z₀, 0)`.
* `yv t y = F (ψ t (gy y)) - α t + disp t (0, ε₁ (y - gy y))`: the transverse part, the `F`-sheet
  at `‖y‖ = 1` and the frame displacement `disp t (0, ε₁ y)` for `‖y‖ ≤ 1/2`.

This file proves the algebra: the value of `base` on each region (`base_of_quarter`,
`base_mem_of_quarter_le`), `Q = F ∘ ψ` on the boundary of the box, and the collar form.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Box

/-- The clamp to `[0, 1]`. -/
def c01 (x : ℝ) : ℝ := max 0 (min x 1)

theorem c01_nonneg (x : ℝ) : 0 ≤ c01 x := le_max_left _ _

theorem c01_le_one (x : ℝ) : c01 x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem c01_of_nonpos {x : ℝ} (h : x ≤ 0) : c01 x = 0 :=
  max_eq_left (le_trans (min_le_left _ _) h)

theorem c01_of_one_le {x : ℝ} (h : 1 ≤ x) : c01 x = 1 := by
  rw [c01, min_eq_right h, max_eq_right zero_le_one]

theorem c01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : c01 x = x := by
  rw [c01, min_eq_left h1, max_eq_right h0]

theorem c01_pos {x : ℝ} (h : 0 < c01 x) : 0 < x := by
  by_contra hx
  rw [c01_of_nonpos (not_lt.1 hx)] at h
  exact lt_irrefl _ h

theorem cons_add_cons {n : ℕ} (a b : ℝ) (w w' : Fin n → ℝ) :
    (Fin.cons a w : Fin (n + 1) → ℝ) + Fin.cons b w' = Fin.cons (a + b) (w + w') := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem norm_cons_le {n : ℕ} {a : ℝ} {w : Fin n → ℝ} {r : ℝ} (ha : |a| ≤ r) (hw : ‖w‖ ≤ r) :
    ‖(Fin.cons a w : Fin (n + 1) → ℝ)‖ ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg a).trans ha
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using (norm_le_pi_norm w j).trans hw

theorem abs_cons_le {n : ℕ} {a : ℝ} {w : Fin n → ℝ} (ha : |a| ≤ 1) (hw : ‖w‖ ≤ 1) (i : Fin (n + 1)) :
    |(Fin.cons a w : Fin (n + 1) → ℝ) i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (norm_cons_le ha hw)

/-- The data of the box map. -/
structure Data (p' d : ℕ) where
  F : (Fin (p' + 1) → ℝ) → Fin d → ℝ
  uX : Fin (p' + 1) → ℝ
  M : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ
  ε₁ : ℝ
  T : ℝ
  μ : ℝ
  ε : ℝ
  S : Steps d (p' + 1)
  β : ℝ → Fin d → ℝ
  Na : ℕ
  ba : ℕ → ℝ
  Pa : ℕ → Fin d → ℝ
  Nb : ℕ
  bb : ℕ → ℝ
  Pb : ℕ → Fin d → ℝ
  c : Fin d → ℝ

namespace Data

variable {p' d : ℕ} (D : Data p' d)

/-- The box chart. -/
def ψ (t : ℝ) (y : Fin p' → ℝ) : Fin (p' + 1) → ℝ := D.uX + D.M *ᵥ Fin.cons t (D.ε₁ • y)

/-- The `F`-arc. -/
def α (t : ℝ) : Fin d → ℝ := D.F (D.ψ t 0)

/-- The path parameter. -/
def uP (t : ℝ) : ℝ := (t - D.μ) / (1 - 2 * D.μ)

def sP (t : ℝ) : ℝ := c01 (D.uP t)

/-- The frame displacement. -/
def disp (t : ℝ) (z : Fin (p' + 1) → ℝ) : Fin d → ℝ := D.S.disp (D.sP t) z

/-- The depth of the collar. -/
def dep (t : ℝ) : ℝ := min t (min D.μ (1 - t))

/-- The `G`-side curve, pushed to the side of the disk. -/
def βh (t : ℝ) : Fin d → ℝ := D.β (D.sP t) + D.disp t (Fin.cons (-D.dep t) 0)

/-- The polygons and their cones. -/
def αt (t : ℝ) : Fin d → ℝ := polygon D.Na D.ba D.Pa (D.uP t)

def βt (t : ℝ) : Fin d → ℝ := polygon D.Nb D.bb D.Pb (D.uP t)

def coneA (t r : ℝ) : Fin d → ℝ := coneRect D.Na D.ba D.Pa D.c (D.uP t, r)

def coneB (t r : ℝ) : Fin d → ℝ := coneRect D.Nb D.bb D.Pb D.c (D.uP t, r)

/-- The slide target `clamp t (lo t) (hi t)`. -/
def lo (t : ℝ) : ℝ := min D.μ (2 * t + D.T)

def hi (t : ℝ) : ℝ := max (1 - D.μ) (2 * t - 1 - D.T)

def τb (t : ℝ) : ℝ := max (D.lo t) (min t (D.hi t))

/-- The truncation of the cone near the ends of the box. -/
def kk (t : ℝ) : ℝ := c01 (1 + 4 * min t (1 - t) / D.T)

/-- The slide from `t` towards `τb t`, at progress `l`. -/
def slide (l t : ℝ) : ℝ := max (t - 2 * l) (min (D.τb t) (t + 2 * l))

/-- The band coordinate and the phases. -/
def σ (ρ : ℝ) : ℝ := c01 (4 * ρ - 1)

def lA (s : ℝ) : ℝ := c01 (4 * (1 - s))

def rA (t s : ℝ) : ℝ := min (D.kk t) (c01 (4 * (3 / 4 - s)))

def rB (t s : ℝ) : ℝ := min (D.kk t) (c01 (4 * (s - 1 / 4)))

def lB (s : ℝ) : ℝ := c01 (4 * s)

/-- The collar coordinate. -/
def z0 (t ρ : ℝ) : ℝ := max (D.ε - 4 * (D.ε + 1) * ρ) (-D.dep t)

/-- The core curve. -/
def base (t ρ : ℝ) : Fin d → ℝ :=
  D.α (D.slide (lA (σ ρ)) t) + (D.coneA t (D.rA t (σ ρ)) - D.αt t) +
    (D.coneB t (D.rB t (σ ρ)) - D.coneB t (D.kk t)) +
    (D.βh (D.slide (lB (σ ρ)) t) - D.βh (D.τb t)) +
    (D.disp t (Fin.cons (D.z0 t ρ) 0) - D.disp t (Fin.cons (-D.dep t) 0))

/-- The transverse collapse. -/
def gy (y : Fin p' → ℝ) : Fin p' → ℝ :=
  y - fun i => clampS (min 1 (2 * (1 - ‖y‖))) (y i)

/-- The transverse part. -/
def yv (t : ℝ) (y : Fin p' → ℝ) : Fin d → ℝ :=
  D.F (D.ψ t (gy y)) - D.α t + D.disp t (Fin.cons 0 (D.ε₁ • (y - gy y)))

/-- **The box map.** -/
def Q (t : ℝ) (y : Fin p' → ℝ) : Fin d → ℝ := D.base t ‖y‖ + D.yv t y

/-! ### Elementary facts -/

theorem gy_of_le_half {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1 / 2) : gy y = 0 := by
  ext i
  have h1 : min 1 (2 * (1 - ‖y‖)) = 1 := min_eq_left (by linarith)
  have hi : |y i| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm y i).trans (by linarith)
  simp [gy, h1, clampS_of_abs_le hi]

theorem gy_of_norm_eq_one {y : Fin p' → ℝ} (hy : ‖y‖ = 1) : gy y = y := by
  ext i
  simp [gy, hy, clampS_zero_left]

theorem abs_sub_gy_le {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) (i : Fin p') :
    |(y - gy y) i| ≤ |y i| := by
  simp only [gy, sub_sub_cancel]
  exact abs_clampS_le (le_min zero_le_one (by linarith))

theorem norm_sub_gy_le {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) : ‖y - gy y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact (abs_sub_gy_le hy i).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y i)

theorem norm_gy_le {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) : ‖gy y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have ha : 0 ≤ min 1 (2 * (1 - ‖y‖)) := le_min zero_le_one (by linarith)
  obtain ⟨m, hm, hmeq⟩ := exists_clampS_eq_mul (x := y i) ha
  simp only [gy, Pi.sub_apply, hmeq, Real.norm_eq_abs]
  rw [show y i - m * y i = (1 - m) * y i by ring, abs_mul, abs_of_nonneg (by linarith [hm.2])]
  calc (1 - m) * |y i| ≤ 1 * |y i| := mul_le_mul_of_nonneg_right (by linarith [hm.1])
        (abs_nonneg _)
    _ ≤ ‖y‖ := by rw [one_mul, ← Real.norm_eq_abs]; exact norm_le_pi_norm y i

theorem slide_zero (t : ℝ) : D.slide 0 t = t := by
  simp [slide]

theorem slide_one {t : ℝ} (h : |D.τb t - t| ≤ 2) : D.slide 1 t = D.τb t := by
  rw [abs_le] at h
  rw [slide, mul_one, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem slide_mem {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    D.slide l t ∈ uIcc t (D.τb t) := by
  rw [slide]
  rcases le_total t (D.τb t) with h | h
  · rw [uIcc_of_le h]
    exact ⟨le_max_of_le_right (le_min h (by linarith)),
      max_le (by linarith) (min_le_left _ _)⟩
  · rw [uIcc_of_ge h]
    exact ⟨le_max_of_le_right (le_min le_rfl (by linarith)),
      max_le (by linarith) ((min_le_left _ _).trans h)⟩

/-! ### Hypotheses -/

/-- The hypotheses on the data used in this file. -/
structure Good (X Y : Fin d → ℝ) : Prop where
  hT : 0 < D.T
  hT2 : D.T ≤ 1 / 2
  hμ : 0 < D.μ
  hμT : D.μ ≤ D.T / 2
  hε : 0 ≤ D.ε
  hεT : D.ε ≤ D.T
  hε₁ : 0 ≤ D.ε₁
  hε₁1 : D.ε₁ ≤ 1
  hab : ∀ k, 0 < D.S.a k ∧ D.S.a k < D.S.b k ∧ D.S.b k < 1
  hβ0 : D.β 0 = X
  hβ1 : D.β 1 = Y
  hLX : ∀ t ∈ Icc (-D.T) D.μ, ∀ y : Fin p' → ℝ, ‖y‖ ≤ 1 →
    D.F (D.ψ t y) = X + D.S.N₀ *ᵥ Fin.cons (-t) (D.ε₁ • y)
  hLY : ∀ t ∈ Icc (1 - D.μ) (1 + D.T), ∀ y : Fin p' → ℝ, ‖y‖ ≤ 1 →
    D.F (D.ψ t y) = Y + D.S.Nend *ᵥ Fin.cons (t - 1) (D.ε₁ • y)
  hNa : 0 < D.Na
  hba : ∀ i < D.Na, D.ba i < D.ba (i + 1)
  hba0 : D.ba 0 = 0
  hbaN : D.ba D.Na = 1
  hNb : 0 < D.Nb
  hbb : ∀ i < D.Nb, D.bb i < D.bb (i + 1)
  hbb0 : D.bb 0 = 0
  hbbN : D.bb D.Nb = 1
  hαt : ∀ t ∈ Icc D.μ (1 - D.μ), D.αt t = D.α t
  hβt : ∀ t ∈ Icc D.μ (1 - D.μ), D.βt t = D.βh t

variable {D} {X Y : Fin d → ℝ} (hD : D.Good X Y)
include hD

theorem one_sub_two_mu_pos : 0 < 1 - 2 * D.μ := by
  have := hD.hμT; have := hD.hT2; linarith

theorem uP_nonpos {t : ℝ} (ht : t ≤ D.μ) : D.uP t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (one_sub_two_mu_pos hD).le

theorem one_le_uP {t : ℝ} (ht : 1 - D.μ ≤ t) : 1 ≤ D.uP t := by
  rw [uP, le_div_iff₀ (one_sub_two_mu_pos hD)]; linarith

theorem uP_mem {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ)) : D.uP t ∈ Icc (0 : ℝ) 1 := by
  have h := one_sub_two_mu_pos hD
  constructor
  · exact div_nonneg (by linarith [ht.1]) h.le
  · rw [uP, div_le_one h]; linarith [ht.2]

theorem disp_of_le_mu {t : ℝ} (ht : t ≤ D.μ) (z : Fin (p' + 1) → ℝ) :
    D.disp t z = D.S.N₀ *ᵥ z := by
  rw [disp, sP, c01_of_nonpos (uP_nonpos hD ht)]
  exact D.S.disp_of_le (fun k => (hD.hab k).2.1) (fun k => (hD.hab k).1.le) z

theorem disp_of_ge_mu {t : ℝ} (ht : 1 - D.μ ≤ t) {z : Fin (p' + 1) → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    D.disp t z = D.S.Nend *ᵥ z := by
  rw [disp, sP, c01_of_one_le (one_le_uP hD ht)]
  exact D.S.disp_of_ge (fun k => (hD.hab k).2.1) (fun k => (hD.hab k).2.2.le) hz

theorem dep_of_le_mu {t : ℝ} (ht : t ≤ D.μ) : D.dep t = t := by
  have := hD.hμT; have := hD.hT2
  rw [dep, min_eq_left (le_min ht (by linarith))]

theorem dep_of_ge_mu {t : ℝ} (ht : 1 - D.μ ≤ t) : D.dep t = 1 - t := by
  have := hD.hμT; have := hD.hT2; have := hD.hμ
  rw [dep, min_eq_right (show 1 - t ≤ D.μ by linarith),
    min_eq_right (show 1 - t ≤ t by linarith)]

theorem α_of_le_mu {t : ℝ} (ht : t ∈ Icc (-D.T) D.μ) :
    D.α t = X + D.S.N₀ *ᵥ Fin.cons (-t) 0 := by
  rw [α, hD.hLX t ht 0 (by simp), smul_zero]

theorem α_of_ge_mu {t : ℝ} (ht : t ∈ Icc (1 - D.μ) (1 + D.T)) :
    D.α t = Y + D.S.Nend *ᵥ Fin.cons (t - 1) 0 := by
  rw [α, hD.hLY t ht 0 (by simp), smul_zero]

theorem βh_of_le_mu {t : ℝ} (ht : t ∈ Icc (-D.T) D.μ) : D.βh t = D.α t := by
  rw [α_of_le_mu hD ht, βh, sP, c01_of_nonpos (uP_nonpos hD ht.2), hD.hβ0,
    disp_of_le_mu hD ht.2, dep_of_le_mu hD ht.2]

theorem βh_of_ge_mu {t : ℝ} (ht : t ∈ Icc (1 - D.μ) (1 + D.T)) : D.βh t = D.α t := by
  have := hD.hT2; have := hD.hμT; have := hD.hμ
  have hb : |-D.dep t| ≤ 1 := by
    rw [dep_of_ge_mu hD ht.1, abs_le]; constructor <;> linarith [ht.1, ht.2]
  rw [α_of_ge_mu hD ht, βh, sP, c01_of_one_le (one_le_uP hD ht.1), hD.hβ1,
    disp_of_ge_mu hD ht.1 (abs_cons_le hb (by simp)), dep_of_ge_mu hD ht.1, neg_sub]

/-! ### The truncation and the slide target -/

omit hD in
theorem kk_nonneg (t : ℝ) : 0 ≤ D.kk t := c01_nonneg _

omit hD in
theorem kk_le_one (t : ℝ) : D.kk t ≤ 1 := c01_le_one _

theorem kk_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : D.kk t = 1 := by
  have := hD.hT
  refine c01_of_one_le ?_
  have : 0 ≤ 4 * min t (1 - t) / D.T :=
    div_nonneg (mul_nonneg (by norm_num) (le_min ht.1 (by linarith [ht.2]))) this.le
  linarith

theorem lt_of_kk_pos {t : ℝ} (h : 0 < D.kk t) : -D.T / 4 < t ∧ t < 1 + D.T / 4 := by
  have hT := hD.hT
  have h1 := c01_pos h
  have h2 : -(D.T / 4) < min t (1 - t) := by
    by_contra hc
    have : 4 * min t (1 - t) / D.T ≤ -1 := by
      rw [div_le_iff₀ hT]; linarith [not_lt.1 hc]
    linarith
  exact ⟨by linarith [min_le_left t (1 - t)], by linarith [min_le_right t (1 - t)]⟩

theorem τb_of_kk_pos {t : ℝ} (h : 0 < D.kk t) : D.τb t = max D.μ (min t (1 - D.μ)) := by
  obtain ⟨h1, h2⟩ := lt_of_kk_pos hD h
  have := hD.hμT
  have hlo : D.lo t = D.μ := min_eq_left (by linarith)
  have hhi : D.hi t = 1 - D.μ := max_eq_left (by linarith)
  rw [τb, hlo, hhi]

theorem τb_mem {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) : D.τb t ∈ Icc (-D.T) (1 + D.T) := by
  have := hD.hμT; have := hD.hT; have := hD.hμ; have := hD.hT2
  constructor
  · exact le_max_of_le_left (le_min (by linarith) (by linarith [ht.1]))
  · exact max_le ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans ht.2)

theorem uIcc_τb_subset {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) :
    uIcc t (D.τb t) ⊆ Icc (-D.T) (1 + D.T) :=
  uIcc_subset_Icc ht (τb_mem hD ht)

theorem abs_τb_sub_le {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) : |D.τb t - t| ≤ 2 := by
  have h := τb_mem hD ht
  have := hD.hT2
  rw [abs_le]; constructor <;> linarith [h.1, h.2, ht.1, ht.2]

/-- Where the truncation vanishes, the slide stays where `α = β̂`. -/
theorem uIcc_τb_subset_of_kk_zero {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) (hk : D.kk t = 0) :
    uIcc t (D.τb t) ⊆ Icc (-D.T) D.μ ∨ uIcc t (D.τb t) ⊆ Icc (1 - D.μ) (1 + D.T) := by
  have := hD.hμT; have hT := hD.hT; have := hD.hμ; have := hD.hT2
  have hlt : min t (1 - t) ≤ -(D.T / 4) := by
    by_contra hc
    have hpos : 0 < D.kk t := by
      refine lt_of_lt_of_le ?_ (le_max_right 0 _)
      refine lt_min ?_ one_pos
      have : -1 < 4 * min t (1 - t) / D.T := by
        rw [lt_div_iff₀ hT]; linarith [not_le.1 hc]
      linarith
    exact absurd hk hpos.ne'
  rcases min_le_iff.1 hlt with h | h
  · left
    have hthi : t ≤ D.hi t := le_max_of_le_left (by linarith)
    have hτ : D.τb t = max (D.lo t) t := by
      rw [τb, min_eq_left hthi]
    have hlo : D.lo t ≤ D.μ := min_le_left _ _
    rw [hτ, uIcc_of_le (le_max_right _ _)]
    exact Icc_subset_Icc ht.1 (max_le hlo (by linarith))
  · right
    have hlo : D.lo t ≤ min t (D.hi t) :=
      le_min ((min_le_left _ _).trans (by linarith))
        ((min_le_left _ _).trans (le_max_of_le_left (by linarith)))
    have hτ : D.τb t = min t (D.hi t) := by
      rw [τb, max_eq_right hlo]
    have hhi : 1 - D.μ ≤ D.hi t := le_max_left _ _
    rw [hτ, uIcc_of_ge (min_le_left _ _)]
    exact Icc_subset_Icc (le_min (by linarith) hhi) ht.2

theorem βh_eq_α_of_out {τ : ℝ} (h : τ ∈ Icc (-D.T) D.μ ∪ Icc (1 - D.μ) (1 + D.T)) :
    D.βh τ = D.α τ := by
  rcases h with h | h
  · exact βh_of_le_mu hD h
  · exact βh_of_ge_mu hD h

/-! ### The polygons -/

theorem αt_eq (t : ℝ) : D.αt t = D.α (max D.μ (min t (1 - D.μ))) := by
  have := hD.hμT; have := hD.hT2; have := hD.hμ
  have hμm : D.μ ∈ Icc D.μ (1 - D.μ) := ⟨le_rfl, by linarith⟩
  have h1m : 1 - D.μ ∈ Icc D.μ (1 - D.μ) := ⟨by linarith, le_rfl⟩
  rcases le_total t D.μ with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, ← hD.hαt _ hμm, αt, αt,
      polygon_of_le hD.hba _ (by rw [hD.hba0]; exact uP_nonpos hD h),
      polygon_of_le hD.hba _ (by rw [hD.hba0]; exact uP_nonpos hD le_rfl)]
  rcases le_total t (1 - D.μ) with h' | h'
  · rw [min_eq_left h', max_eq_right h, hD.hαt _ ⟨h, h'⟩]
  · rw [min_eq_right h', max_eq_right (by linarith), ← hD.hαt _ h1m, αt, αt,
      polygon_of_ge hD.hba _ (by rw [hD.hbaN]; exact one_le_uP hD h'),
      polygon_of_ge hD.hba _ (by rw [hD.hbaN]; exact one_le_uP hD le_rfl)]

theorem βt_eq (t : ℝ) : D.βt t = D.βh (max D.μ (min t (1 - D.μ))) := by
  have := hD.hμT; have := hD.hT2; have := hD.hμ
  have hμm : D.μ ∈ Icc D.μ (1 - D.μ) := ⟨le_rfl, by linarith⟩
  have h1m : 1 - D.μ ∈ Icc D.μ (1 - D.μ) := ⟨by linarith, le_rfl⟩
  rcases le_total t D.μ with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, ← hD.hβt _ hμm, βt, βt,
      polygon_of_le hD.hbb _ (by rw [hD.hbb0]; exact uP_nonpos hD h),
      polygon_of_le hD.hbb _ (by rw [hD.hbb0]; exact uP_nonpos hD le_rfl)]
  rcases le_total t (1 - D.μ) with h' | h'
  · rw [min_eq_left h', max_eq_right h, hD.hβt _ ⟨h, h'⟩]
  · rw [min_eq_right h', max_eq_right (by linarith), ← hD.hβt _ h1m, βt, βt,
      polygon_of_ge hD.hbb _ (by rw [hD.hbbN]; exact one_le_uP hD h'),
      polygon_of_ge hD.hbb _ (by rw [hD.hbbN]; exact one_le_uP hD le_rfl)]

theorem Pa0 : D.Pa 0 = D.Pb 0 := by
  have := hD.hμT; have := hD.hT2; have := hD.hμ
  have e1 := αt_eq hD D.μ
  have e2 := βt_eq hD D.μ
  rw [αt, polygon_of_le hD.hba _ (by rw [hD.hba0]; exact uP_nonpos hD le_rfl)] at e1
  rw [βt, polygon_of_le hD.hbb _ (by rw [hD.hbb0]; exact uP_nonpos hD le_rfl)] at e2
  rw [e1, e2, min_eq_left (by linarith : D.μ ≤ 1 - D.μ), max_eq_left le_rfl,
    βh_of_le_mu hD ⟨by linarith, le_rfl⟩]

theorem PaN : D.Pa D.Na = D.Pb D.Nb := by
  have := hD.hμT; have := hD.hT2; have := hD.hμ
  have e1 := αt_eq hD (1 - D.μ)
  have e2 := βt_eq hD (1 - D.μ)
  rw [αt, polygon_of_ge hD.hba _ (by rw [hD.hbaN]; exact one_le_uP hD le_rfl)] at e1
  rw [βt, polygon_of_ge hD.hbb _ (by rw [hD.hbbN]; exact one_le_uP hD le_rfl)] at e2
  rw [e1, e2, min_eq_left le_rfl, max_eq_right (by linarith),
    βh_of_ge_mu hD ⟨le_rfl, by linarith⟩]

/-- The two cones agree at the truncation level. -/
theorem coneA_kk (t : ℝ) : D.coneA t (D.kk t) = D.coneB t (D.kk t) := by
  have hk0 := kk_nonneg (D := D) t
  have hk1 := kk_le_one (D := D) t
  rcases le_total t D.μ with h | h
  · rw [coneA, coneB, coneRect_of_le hD.hba _ _ (by rw [hD.hba0]; exact uP_nonpos hD h) hk0,
      coneRect_of_le hD.hbb _ _ (by rw [hD.hbb0]; exact uP_nonpos hD h) hk0, Pa0 hD]
  rcases le_total (1 - D.μ) t with h' | h'
  · rw [coneA, coneB, coneRect_of_ge hD.hba _ _ (by rw [hD.hbaN]; exact one_le_uP hD h') hk1,
      coneRect_of_ge hD.hbb _ _ (by rw [hD.hbbN]; exact one_le_uP hD h') hk1, PaN hD]
  · have := hD.hμ
    rw [kk_of_mem hD ⟨by linarith, by linarith⟩, coneA, coneB, coneRect_one, coneRect_one]

/-- **The key identity**: at the end of the band the core curve is `β̂ t`. -/
theorem key {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) :
    D.α (D.τb t) - D.αt t + (D.coneA t (D.kk t) - D.coneB t (D.kk t)) + D.βt t -
      D.βh (D.τb t) = 0 := by
  rw [coneA_kk hD, sub_self, add_zero, αt_eq hD, βt_eq hD]
  rcases (kk_nonneg (D := D) t).lt_or_eq with hk | hk
  · rw [τb_of_kk_pos hD hk]; abel
  · have hτ : D.τb t ∈ Icc (-D.T) D.μ ∪ Icc (1 - D.μ) (1 + D.T) := by
      rcases uIcc_τb_subset_of_kk_zero hD ht hk.symm with h | h
      · exact .inl (h right_mem_uIcc)
      · exact .inr (h right_mem_uIcc)
    have hc : max D.μ (min t (1 - D.μ)) ∈ Icc (-D.T) D.μ ∪ Icc (1 - D.μ) (1 + D.T) := by
      have := hD.hμT; have := hD.hT2; have := hD.hμ
      rcases uIcc_τb_subset_of_kk_zero hD ht hk.symm with h | h
      · have := (h left_mem_uIcc).2
        left
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        exact ⟨by linarith, le_rfl⟩
      · have := (h left_mem_uIcc).1
        right
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        exact ⟨le_rfl, by linarith⟩
    rw [βh_eq_α_of_out hD hτ, βh_eq_α_of_out hD hc]
    abel

/-! ### The core curve on each region -/

theorem z0_of_quarter_le {t ρ : ℝ} (hρ : 1 / 4 ≤ ρ) : D.z0 t ρ = -D.dep t := by
  have := hD.hε; have := hD.hμT; have := hD.hT2
  have hdep : D.dep t ≤ D.μ := (min_le_right _ _).trans (min_le_left _ _)
  refine max_eq_right ?_
  nlinarith

theorem coneA_mem (t : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    D.coneA t r ∈ coneOver D.c (polygon D.Na D.ba D.Pa '' Icc 0 1 ∪
      polygon D.Nb D.bb D.Pb '' Icc 0 1) := by
  refine coneOver_mono _ subset_union_left ?_
  have := coneRect_mem_cone hD.hba hD.hNa D.Pa D.c (D.uP t) hr
  rwa [hD.hba0, hD.hbaN] at this

theorem coneB_mem (t : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    D.coneB t r ∈ coneOver D.c (polygon D.Na D.ba D.Pa '' Icc 0 1 ∪
      polygon D.Nb D.bb D.Pb '' Icc 0 1) := by
  refine coneOver_mono _ subset_union_right ?_
  have := coneRect_mem_cone hD.hbb hD.hNb D.Pb D.c (D.uP t) hr
  rwa [hD.hbb0, hD.hbbN] at this

omit hD in
theorem coneA_zero (t : ℝ) : D.coneA t 0 = D.αt t := coneRect_zero _ _ _ _ _

omit hD in
theorem coneB_zero (t : ℝ) : D.coneB t 0 = D.βt t := coneRect_zero _ _ _ _ _

theorem α_τb_of_kk_pos {t : ℝ} (hk : 0 < D.kk t) : D.α (D.τb t) = D.αt t := by
  rw [τb_of_kk_pos hD hk, αt_eq hD]

/-- **Outside the band**, the core curve is the `F`-arc. -/
theorem base_of_half_le {t ρ : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) (hρ : 1 / 2 ≤ ρ) :
    D.base t ρ = D.α t := by
  have hσ : σ ρ = 1 := c01_of_one_le (by linarith)
  have hlA : lA (σ ρ) = 0 := by rw [hσ, lA]; exact c01_of_nonpos (by norm_num)
  have hrA : D.rA t (σ ρ) = 0 := by
    rw [hσ, rA, c01_of_nonpos (by norm_num)]; exact min_eq_right (kk_nonneg t)
  have hrB : D.rB t (σ ρ) = D.kk t := by
    rw [hσ, rB, c01_of_one_le (by norm_num)]; exact min_eq_left (kk_le_one t)
  have hlB : lB (σ ρ) = 1 := by rw [hσ, lB]; exact c01_of_one_le (by norm_num)
  rw [base, hlA, hrA, hrB, hlB, D.slide_zero, D.slide_one (abs_τb_sub_le hD ht), coneA_zero,
    z0_of_quarter_le hD (by linarith)]
  abel

/-- **In the collar**, the core curve is the pushed `G`-curve. -/
theorem base_of_le_quarter {t ρ : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) (hρ : ρ ≤ 1 / 4) :
    D.base t ρ = D.β (D.sP t) + D.disp t (Fin.cons (D.z0 t ρ) 0) := by
  have hσ : σ ρ = 0 := c01_of_nonpos (by linarith)
  have hlA : lA (σ ρ) = 1 := by rw [hσ, lA]; exact c01_of_one_le (by norm_num)
  have hrA : D.rA t (σ ρ) = D.kk t := by
    rw [hσ, rA, c01_of_one_le (by norm_num)]; exact min_eq_left (kk_le_one t)
  have hrB : D.rB t (σ ρ) = 0 := by
    rw [hσ, rB, c01_of_nonpos (by norm_num)]; exact min_eq_right (kk_nonneg t)
  have hlB : lB (σ ρ) = 0 := by rw [hσ, lB]; exact c01_of_nonpos (by norm_num)
  have hk := key hD ht
  rw [base, hlA, hrA, hrB, hlB, D.slide_zero, D.slide_one (abs_τb_sub_le hD ht), coneB_zero, βh]
  rw [← sub_eq_zero, ← hk]
  abel

/-- **On the band**, the core curve lies on `α`, on `β̂`, or in the cone over the polygons. -/
theorem base_mem {t ρ : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) (hρ : 1 / 4 ≤ ρ) :
    D.base t ρ ∈ D.α '' uIcc t (D.τb t) ∪ D.βh '' uIcc t (D.τb t) ∪
      coneOver D.c (polygon D.Na D.ba D.Pa '' Icc 0 1 ∪ polygon D.Nb D.bb D.Pb '' Icc 0 1) := by
  have hs0 := c01_nonneg (4 * ρ - 1)
  have hs1 := c01_le_one (4 * ρ - 1)
  set s := σ ρ with hs
  have hz := z0_of_quarter_le hD (t := t) hρ
  have hk0 := kk_nonneg (D := D) t
  have hk1 := kk_le_one (D := D) t
  have hslide := abs_τb_sub_le hD ht
  have hτ : D.τb t ∈ uIcc t (D.τb t) := right_mem_uIcc
  have hdisp : D.disp t (Fin.cons (D.z0 t ρ) 0) - D.disp t (Fin.cons (-D.dep t) 0) = 0 := by
    rw [hz, sub_self]
  rcases le_total (3 / 4) s with h1 | h1
  · -- slide along `α`
    have hrA : D.rA t s = 0 := by
      rw [rA, c01_of_nonpos (by linarith)]; exact min_eq_right hk0
    have hrB : D.rB t s = D.kk t := by
      rw [rB, c01_of_one_le (by linarith)]; exact min_eq_left hk1
    have hlB : lB s = 1 := c01_of_one_le (by linarith)
    refine .inl (.inl ⟨D.slide (lA s) t, D.slide_mem (c01_nonneg _) t, ?_⟩)
    rw [base, ← hs, hdisp, hrA, hrB, hlB, D.slide_one hslide, coneA_zero]
    abel
  have hlA : lA s = 1 := c01_of_one_le (by linarith)
  rcases le_total (1 / 2) s with h2 | h2
  · -- the cone over `α`
    have hrB : D.rB t s = D.kk t := by
      rw [rB, c01_of_one_le (by linarith)]; exact min_eq_left hk1
    have hlB : lB s = 1 := c01_of_one_le (by linarith)
    have hrA : D.rA t s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hk0 (c01_nonneg _), (min_le_left _ _).trans hk1⟩
    have hb : D.base t ρ = D.α (D.τb t) + (D.coneA t (D.rA t s) - D.αt t) := by
      rw [base, ← hs, hdisp, hrB, hlB, hlA, D.slide_one hslide]
      abel
    rcases hk0.lt_or_eq with hk | hk
    · rw [hb, α_τb_of_kk_pos hD hk, add_sub_cancel]
      exact .inr (coneA_mem hD t hrA)
    · have : D.rA t s = 0 := by rw [rA, ← hk]; exact min_eq_left (c01_nonneg _)
      rw [hb, this, coneA_zero, sub_self, add_zero]
      exact .inl (.inl ⟨_, hτ, rfl⟩)
  have hrA : D.rA t s = D.kk t := by
    rw [rA, c01_of_one_le (by linarith)]; exact min_eq_left hk1
  rcases le_total (1 / 4) s with h3 | h3
  · -- the cone over `β̂`
    have hlB : lB s = 1 := c01_of_one_le (by linarith)
    have hrB : D.rB t s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min hk0 (c01_nonneg _), (min_le_left _ _).trans hk1⟩
    have hb : D.base t ρ = D.α (D.τb t) + (D.coneA t (D.kk t) - D.αt t) +
        (D.coneB t (D.rB t s) - D.coneB t (D.kk t)) := by
      rw [base, ← hs, hdisp, hrA, hlB, hlA, D.slide_one hslide]
      abel
    rcases hk0.lt_or_eq with hk | hk
    · rw [hb, α_τb_of_kk_pos hD hk, coneA_kk hD]
      rw [show D.αt t + (D.coneB t (D.kk t) - D.αt t) + (D.coneB t (D.rB t s) - D.coneB t (D.kk t))
        = D.coneB t (D.rB t s) by abel]
      exact .inr (coneB_mem hD t hrB)
    · have : D.rB t s = 0 := by rw [rB, ← hk]; exact min_eq_left (c01_nonneg _)
      rw [hb, this, ← hk, coneA_zero, coneB_zero]
      rw [show D.α (D.τb t) + (D.αt t - D.αt t) + (D.βt t - D.βt t) = D.α (D.τb t) by abel]
      exact .inl (.inl ⟨_, hτ, rfl⟩)
  · -- slide back along `β̂`
    have hrB : D.rB t s = 0 := by
      rw [rB, c01_of_nonpos (by linarith)]; exact min_eq_right hk0
    refine .inl (.inr ⟨D.slide (lB s) t, D.slide_mem (c01_nonneg _) t, ?_⟩)
    have hkey := key hD ht
    rw [base, ← hs, hdisp, add_zero, hrA, hrB, hlA, D.slide_one hslide, coneB_zero,
      ← sub_eq_zero, ← neg_eq_zero, ← hkey]
    abel

/-! ### The box map on the regions -/

omit hD in
theorem disp_zero (t : ℝ) : D.disp t 0 = 0 := by
  simp [disp, Steps.disp, clampS_zero_right (D.S.ramp_nonneg _ _)]

omit hD in
theorem disp_cons_add (t a : ℝ) (w : Fin p' → ℝ) :
    D.disp t (Fin.cons a w) = D.disp t (Fin.cons a 0) + D.disp t (Fin.cons 0 w) := by
  rw [disp, disp, disp, ← D.S.disp_add, cons_add_cons, add_zero, zero_add]
  intro i
  refine Fin.cases (.inr ?_) (fun j => .inl ?_) i <;> simp

omit hD in
theorem yv_of_le_half {t : ℝ} {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1 / 2) :
    D.yv t y = D.disp t (Fin.cons 0 (D.ε₁ • y)) := by
  rw [yv, gy_of_le_half hy, sub_zero, α, sub_self, zero_add]

/-- **The collar form.** -/
theorem Q_of_le_quarter {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) {y : Fin p' → ℝ}
    (hy : ‖y‖ ≤ 1 / 4) :
    D.Q t y = D.β (D.sP t) + D.disp t (Fin.cons (D.z0 t ‖y‖) (D.ε₁ • y)) := by
  rw [Q, base_of_le_quarter hD ht hy, yv_of_le_half (by linarith),
    disp_cons_add t (D.z0 t ‖y‖) (D.ε₁ • y), add_assoc]

theorem Q_of_norm_eq_one {t : ℝ} (ht : t ∈ Icc (-D.T) (1 + D.T)) {y : Fin p' → ℝ}
    (hy : ‖y‖ = 1) : D.Q t y = D.F (D.ψ t y) := by
  rw [Q, base_of_half_le hD ht (by rw [hy]; norm_num), yv, gy_of_norm_eq_one hy, sub_self,
    smul_zero, show (Fin.cons 0 0 : Fin (p' + 1) → ℝ) = 0 by ext i; refine Fin.cases ?_ ?_ i <;> simp,
    disp_zero]
  abel

theorem yv_of_le_mu {t : ℝ} (ht : t ∈ Icc (-D.T) D.μ) {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) :
    D.yv t y = D.S.N₀ *ᵥ Fin.cons 0 (D.ε₁ • y) := by
  rw [yv, hD.hLX t ht _ ((norm_gy_le hy).trans hy), α_of_le_mu hD ht, disp_of_le_mu hD ht.2,
    add_sub_add_left_eq_sub, ← mulVec_sub, ← mulVec_add]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.cons_succ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]
    ring

theorem yv_of_ge_mu {t : ℝ} (ht : t ∈ Icc (1 - D.μ) (1 + D.T)) {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) :
    D.yv t y = D.S.Nend *ᵥ Fin.cons 0 (D.ε₁ • y) := by
  have hz : ∀ i, |(Fin.cons 0 (D.ε₁ • (y - gy y)) : Fin (p' + 1) → ℝ) i| ≤ 1 := by
    refine abs_cons_le (by simp) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD.hε₁]
    calc D.ε₁ * ‖y - gy y‖ ≤ 1 * 1 :=
          mul_le_mul hD.hε₁1 ((norm_sub_gy_le hy).trans hy) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [yv, hD.hLY t ht _ ((norm_gy_le hy).trans hy), α_of_ge_mu hD ht, disp_of_ge_mu hD ht.1 hz,
    add_sub_add_left_eq_sub, ← mulVec_sub, ← mulVec_add]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.cons_succ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]
    ring

omit hD in
/-- At the ends of the box the core curve is `α`. -/
theorem base_of_end {t ρ : ℝ} (hk : D.kk t = 0) (hτ : D.τb t = t) (hz : D.z0 t ρ = -D.dep t) :
    D.base t ρ = D.α t := by
  have hs : ∀ l, 0 ≤ l → D.slide l t = t := fun l hl => by
    rw [slide, hτ, min_eq_left (by linarith), max_eq_right (by linarith)]
  have hrA : D.rA t (σ ρ) = 0 := by rw [rA, hk]; exact min_eq_left (c01_nonneg _)
  have hrB : D.rB t (σ ρ) = 0 := by rw [rB, hk]; exact min_eq_left (c01_nonneg _)
  rw [base, hs (lA (σ ρ)) (c01_nonneg _), hs (lB (σ ρ)) (c01_nonneg _), hrA, hrB, hk, hτ, hz,
    coneA_zero]
  abel

theorem Q_left {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) : D.Q (-D.T) y = D.F (D.ψ (-D.T) y) := by
  have hT := hD.hT; have := hD.hμ; have := hD.hμT; have := hD.hT2; have := hD.hεT
  have := hD.hε
  have hmem : -D.T ∈ Icc (-D.T) D.μ := ⟨le_rfl, by linarith⟩
  have hk : D.kk (-D.T) = 0 := by
    refine c01_of_nonpos ?_
    rw [min_eq_left (by linarith), show 4 * -D.T / D.T = -4 by field_simp]
    norm_num
  have hτ : D.τb (-D.T) = -D.T := by
    rw [τb, lo, hi, show 2 * -D.T + D.T = -D.T by ring, min_eq_right (by linarith),
      min_eq_left (le_max_of_le_left (by linarith)), max_self]
  have hz : D.z0 (-D.T) ‖y‖ = -D.dep (-D.T) := by
    rw [z0, dep_of_le_mu hD (by linarith)]
    exact max_eq_right (by nlinarith [norm_nonneg y])
  rw [Q, base_of_end hk hτ hz, yv_of_le_mu hD hmem hy, α_of_le_mu hD hmem, hD.hLX _ hmem y hy,
    add_assoc, ← mulVec_add, cons_add_cons, add_zero, zero_add]

theorem Q_right {y : Fin p' → ℝ} (hy : ‖y‖ ≤ 1) : D.Q (1 + D.T) y = D.F (D.ψ (1 + D.T) y) := by
  have hT := hD.hT; have := hD.hμ; have := hD.hμT; have := hD.hT2; have := hD.hεT
  have := hD.hε
  have hmem : 1 + D.T ∈ Icc (1 - D.μ) (1 + D.T) := ⟨by linarith, le_rfl⟩
  have hk : D.kk (1 + D.T) = 0 := by
    refine c01_of_nonpos ?_
    rw [min_eq_right (by linarith), show 4 * (1 - (1 + D.T)) / D.T = -4 by field_simp; ring]
    norm_num
  have hτ : D.τb (1 + D.T) = 1 + D.T := by
    have hhi : D.hi (1 + D.T) = 1 + D.T := by
      rw [hi, show 2 * (1 + D.T) - 1 - D.T = 1 + D.T by ring]
      exact max_eq_right (by linarith)
    have hlo : D.lo (1 + D.T) ≤ 1 + D.T := (min_le_left _ _).trans (by linarith)
    rw [τb, hhi, min_self, max_eq_right hlo]
  have hz : D.z0 (1 + D.T) ‖y‖ = -D.dep (1 + D.T) := by
    rw [z0, dep_of_ge_mu hD (by linarith)]
    exact max_eq_right (by nlinarith [norm_nonneg y])
  have h1 : (1 + D.T) - 1 = D.T := by ring
  rw [Q, base_of_end hk hτ hz, yv_of_ge_mu hD hmem hy, α_of_ge_mu hD hmem, hD.hLY _ hmem y hy,
    add_assoc, ← mulVec_add, cons_add_cons, add_zero, zero_add]

end Data

end Box

end AdmissiblePrescribable
