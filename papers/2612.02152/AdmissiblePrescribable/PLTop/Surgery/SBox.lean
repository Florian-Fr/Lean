module

public import AdmissiblePrescribable.PLTop.Whitney.BoxMap
public import AdmissiblePrescribable.PLTop.PLKit.Polygon

@[expose] public section

/-!
# The surgery box map (C1♭)

Box coordinates `(t, m, z)`: `t` along the core, `m = y_M ∈ ℝ^k` the `M`-directions, `z = y_N` the
fibre directions, `ρ = ‖z‖`. The new map on the box is one global formula

`Q t m z = core t m ℓ + collar t m ρ + yv t m z`, with `ℓ = min (1 - σ ρ) (D m)`.

* `core t m ℓ`: the core point, moved along a path in five phases (up cone A, along cone A at height
  `kk t`, the offset switch, along cone B, down cone B) up to progress `ℓ`. At `ℓ = 0` it is
  `α t m`, at `ℓ = 1` the pushed `G`-curve `βh t m` (`core_zero`, `core_one`), and for
  `t ∉ (μ, 1 - μ)` it is `α t m` for every `ℓ` (`core_of_kk`).
* `collar t m ρ`: the push `z₀ = τ m − dep t` near the core, tapered in `ρ` and at the box ends.
* `yv t m z`: the transverse part, the collapse `gy` of the Whitney box map
  (`PLTop/Whitney/BoxMap.lean`) scaled by the depth `D m`.

The fields are abstract here (`α t m = F(ψ(t, m, 0))`, `Fψ t m z = F(ψ(t, m, z))`,
`GW t m = G(W(t, m))`, `sW t m = π(W(t, m))`); `Good` lists what the algebra uses. This file
proves `Q = Fψ` on the box boundary and where `D = 0`, `Q = Fψ + collar` for `t ∉ (μ, 1 − μ)`, and
the saturated form `Q = GW + disp (z₀, z)` near the core where `D = 1`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace SBox

open Box (c01 c01_nonneg c01_le_one c01_of_nonpos c01_of_one_le c01_of_mem)

/-- The data of the surgery box map. -/
structure Data (k nN d : ℕ) where
  α : ℝ → (Fin k → ℝ) → Fin d → ℝ
  Fψ : ℝ → (Fin k → ℝ) → (Fin nN → ℝ) → Fin d → ℝ
  GW : ℝ → (Fin k → ℝ) → Fin d → ℝ
  sW : ℝ → (Fin k → ℝ) → ℝ
  /-- the shifted chart base `G (W₀ + b • v)` at `(t, m, ρ)` -/
  GWs : ℝ → (Fin k → ℝ) → ℝ → Fin d → ℝ
  sWs : ℝ → (Fin k → ℝ) → ℝ → ℝ
  S : Steps d (nN + 1)
  εc : ℝ
  ε₁ : ℝ
  μ : ℝ
  κ : ℝ
  κ' : ℝ
  a : ℝ
  cc : ℝ
  ρ₁ : ℝ
  /-- the collar factor `λ` (near `1`; an extra generic parameter for clause 3♭) -/
  lam : ℝ
  τ : (Fin k → ℝ) → ℝ
  D : (Fin k → ℝ) → ℝ
  Na : ℕ
  ba : ℕ → ℝ
  Pa : ℕ → Fin d → ℝ
  Nb : ℕ
  bb : ℕ → ℝ
  Pb : ℕ → Fin d → ℝ
  c : Fin d → ℝ

/-- The target of the cone-level slides: the nearer end of `[0, 1]`. -/
def tgt (u : ℝ) : ℝ := c01 (3 * u - 1)

/-- The cone-level slide from `u` (at `p = 0`) to `tgt u` (at `p = 1`). -/
def sl (u p : ℝ) : ℝ := max (min (tgt u) (max u p)) (min u (1 - p))

/-- The phase progresses. -/
def ph (j : ℕ) (ℓ : ℝ) : ℝ := c01 (5 * ℓ - j)

/-- Shrinking the `M`-coordinates. -/
def shrink {k : ℕ} (l : ℝ) (m : Fin k → ℝ) : Fin k → ℝ := fun i => clampS (1 - l) (m i)

/-- The transverse collapse of the Whitney box map (`PLTop/Whitney/BoxMap.lean`), scaled by
`l`. -/
def gy {n : ℕ} (l : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  z - fun i => clampS (min l (min 1 (2 * (1 - ‖z‖)))) (z i)

/-- The band coordinate of the Whitney box map. -/
def σ (ρ : ℝ) : ℝ := c01 (4 * ρ - 1)

variable {k nN d : ℕ} (D : Data k nN d)

namespace Data

/-- The chart displacement, scaled by `εc`. -/
def disp (t : ℝ) (m : Fin k → ℝ) (z : Fin (nN + 1) → ℝ) : Fin d → ℝ := D.εc • D.S.disp (D.sW t m) z

/-- The chart displacement at the shifted base. -/
def dispS (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) (z : Fin (nN + 1) → ℝ) : Fin d → ℝ :=
  D.εc • D.S.disp (D.sWs t m ρ) z

/-- The depth of the collar. -/
def dep (t : ℝ) : ℝ := min t (min D.μ (1 - t))

/-- The pushed `G`-curve. -/
def βh (t : ℝ) (m : Fin k → ℝ) : Fin d → ℝ := D.GW t m + D.disp t m (Fin.cons (-D.dep t / D.εc) 0)

/-- The polygon parameter. -/
def uP (t : ℝ) : ℝ := (t - D.μ) / (1 - 2 * D.μ)

/-- The two cones. -/
def cA (u r : ℝ) : Fin d → ℝ := coneRect D.Na D.ba D.Pa D.c (u, r)

def cB (u r : ℝ) : Fin d → ℝ := coneRect D.Nb D.bb D.Pb D.c (u, r)

/-- The cone height: `0` outside `(μ, 1 - μ)`, `1` away from the ends. -/
def kk (t : ℝ) : ℝ := min (c01 ((t - D.μ) / D.κ)) (c01 ((1 - D.μ - t) / D.κ))

/-- The `M`-offsets of the two sheets. -/
def oA (t : ℝ) (m : Fin k → ℝ) : Fin d → ℝ := D.α t m - D.α t 0

def oB (t : ℝ) (m : Fin k → ℝ) : Fin d → ℝ := D.βh t m - D.βh t 0

/-- **The core point at progress `ℓ`.** -/
def core (t : ℝ) (m : Fin k → ℝ) (ℓ : ℝ) : Fin d → ℝ :=
  D.α t m
  + (D.cA (D.uP t) (min (D.kk t) (ph 0 ℓ)) - D.cA (D.uP t) 0)
  + (D.cA (sl (D.uP t) (ph 1 ℓ)) (D.kk t) - D.cA (D.uP t) (D.kk t))
  + (D.oA t (shrink (ph 2 ℓ) m) - D.oA t m + (D.oB t m - D.oB t (shrink (ph 2 ℓ) m)))
  + (D.cB (sl (D.uP t) (1 - ph 3 ℓ)) (D.kk t) - D.cB (tgt (D.uP t)) (D.kk t))
  + (D.cB (D.uP t) (min (D.kk t) (1 - ph 4 ℓ)) - D.cB (D.uP t) (D.kk t))

/-- The collar coordinate. -/
def z0 (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : ℝ :=
  -D.dep t + D.lam * max 0 (min (D.τ m - D.cc * max 0 (ρ - D.ρ₁))
    (min (D.κ' * max 0 (t + 2 * D.a)) (D.κ' * max 0 (1 + 2 * D.a - t))))

/-- The collar push. -/
def collar (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : Fin d → ℝ :=
  (D.GWs t m ρ + D.dispS t m ρ (Fin.cons (D.z0 t m ρ / D.εc) 0)) - D.βh t m

/-- The transverse part. -/
def yv (t : ℝ) (m : Fin k → ℝ) (z : Fin nN → ℝ) : Fin d → ℝ :=
  D.Fψ t m (gy (D.D m) z) - D.α t m +
    D.dispS t m ‖z‖ (Fin.cons 0 ((D.ε₁ / D.εc) • (z - gy (D.D m) z)))

/-- The progress. -/
def ell (m : Fin k → ℝ) (ρ : ℝ) : ℝ := min (1 - σ ρ) (D.D m)

/-- **The surgery box map.** -/
def Q (t : ℝ) (m : Fin k → ℝ) (z : Fin nN → ℝ) : Fin d → ℝ :=
  D.core t m (D.ell m ‖z‖) + D.collar t m ‖z‖ + D.yv t m z

end Data

/-! ### Elementary facts -/

theorem tgt_nonneg (u : ℝ) : 0 ≤ tgt u := c01_nonneg _

theorem tgt_le_one (u : ℝ) : tgt u ≤ 1 := c01_le_one _

theorem sl_one (u : ℝ) : sl u 1 = tgt u := by
  have h1 : min (tgt u) (max u 1) = tgt u := min_eq_left ((tgt_le_one u).trans (le_max_right _ _))
  have h2 : min u (1 - 1) ≤ tgt u := (min_le_right _ _).trans (by simp [tgt_nonneg])
  rw [sl, h1, max_eq_left h2]

theorem sl_zero {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : sl u 0 = u := by
  have : min (tgt u) (max u 0) ≤ u := (min_le_right _ _).trans (by rw [max_eq_left h0])
  rw [sl, sub_zero, min_eq_left h1, max_eq_right this]

theorem sl_of_nonpos {u p : ℝ} (hu : u ≤ 0) (hp : 0 ≤ p) : sl u p = 0 := by
  have ht : tgt u = 0 := c01_of_nonpos (by linarith)
  rw [sl, ht]
  have h1 : min (0 : ℝ) (max u p) = 0 := min_eq_left (le_max_of_le_right hp)
  rw [h1, max_eq_left ((min_le_left _ _).trans hu)]

theorem sl_of_one_le {u p : ℝ} (hu : 1 ≤ u) (hp0 : 0 ≤ p) : sl u p = 1 := by
  have ht : tgt u = 1 := c01_of_one_le (by linarith)
  rw [sl, ht, min_eq_left (le_max_of_le_left hu)]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem ph_zero (j : ℕ) : ph j 0 = 0 := c01_of_nonpos (by simp)

theorem ph_one_of_le {j : ℕ} (hj : j ≤ 4) : ph j 1 = 1 :=
  c01_of_one_le (by have : (j : ℝ) ≤ 4 := by exact_mod_cast hj
                    linarith)

theorem ph_nonneg (j : ℕ) (ℓ : ℝ) : 0 ≤ ph j ℓ := c01_nonneg _

theorem ph_le_one (j : ℕ) (ℓ : ℝ) : ph j ℓ ≤ 1 := c01_le_one _

theorem shrink_zero {k : ℕ} {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) : shrink 0 m = m := by
  ext i
  simp only [shrink, sub_zero]
  exact clampS_of_abs_le ((Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm m i).trans hm)

theorem shrink_one {k : ℕ} (m : Fin k → ℝ) : shrink 1 m = 0 := by
  ext i
  simp [shrink, clampS_zero_left]

theorem norm_shrink_le {k : ℕ} {l : ℝ} (hl : l ≤ 1) (m : Fin k → ℝ) : ‖shrink l m‖ ≤ ‖m‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg m)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact (abs_clampS_le (by linarith)).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm m i)

theorem σ_of_le {ρ : ℝ} (h : ρ ≤ 1 / 4) : σ ρ = 0 := c01_of_nonpos (by linarith)

theorem σ_of_ge {ρ : ℝ} (h : 1 / 2 ≤ ρ) : σ ρ = 1 := c01_of_one_le (by linarith)

theorem gy_zero {n : ℕ} {z : Fin n → ℝ} (hz : ‖z‖ ≤ 1) : gy 0 z = z := by
  have h : min (0 : ℝ) (min 1 (2 * (1 - ‖z‖))) = 0 := min_eq_left (le_min zero_le_one (by linarith))
  ext i
  simp [gy, h, clampS_zero_left]

theorem gy_of_norm_eq_one {n : ℕ} {l : ℝ} (hl : 0 ≤ l) {z : Fin n → ℝ} (hz : ‖z‖ = 1) :
    gy l z = z := by
  have h : min l (min 1 (2 * (1 - ‖z‖))) = 0 := by rw [hz]; simp [hl]
  ext i
  simp [gy, h, clampS_zero_left]

theorem norm_gy_le {n : ℕ} {l : ℝ} (hl : 0 ≤ l) {z : Fin n → ℝ} (hz : ‖z‖ ≤ 1) :
    ‖gy l z‖ ≤ ‖z‖ := by
  have hlam : 0 ≤ min l (min 1 (2 * (1 - ‖z‖))) := le_min hl (le_min zero_le_one (by linarith))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => ?_
  have hi := norm_le_pi_norm z i
  rw [Real.norm_eq_abs] at hi ⊢
  simp only [gy, Pi.sub_apply]
  unfold clampS
  rcases le_total (z i) 0 with h | h
  · rw [abs_of_nonpos h] at hi
    rw [abs_le]; constructor <;>
      cases max_cases (-min l (min 1 (2 * (1 - ‖z‖)))) (min (z i) (min l (min 1 (2 * (1 - ‖z‖))))) <;>
      cases min_cases (z i) (min l (min 1 (2 * (1 - ‖z‖)))) <;> linarith
  · rw [abs_of_nonneg h] at hi
    rw [abs_le]; constructor <;>
      cases max_cases (-min l (min 1 (2 * (1 - ‖z‖)))) (min (z i) (min l (min 1 (2 * (1 - ‖z‖))))) <;>
      cases min_cases (z i) (min l (min 1 (2 * (1 - ‖z‖)))) <;> linarith

theorem norm_sub_gy_le {n : ℕ} {l : ℝ} (hl : 0 ≤ l) {z : Fin n → ℝ} (hz : ‖z‖ ≤ 1) :
    ‖z - gy l z‖ ≤ ‖z‖ := by
  have hlam : 0 ≤ min l (min 1 (2 * (1 - ‖z‖))) := le_min hl (le_min zero_le_one (by linarith))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => ?_
  have hi := norm_le_pi_norm z i
  rw [Real.norm_eq_abs] at hi ⊢
  simp only [gy, Pi.sub_apply, sub_sub_cancel]
  exact (abs_clampS_le hlam).trans hi

theorem gy_of_le_half {n : ℕ} {z : Fin n → ℝ} (hz : ‖z‖ ≤ 1 / 2) : gy 1 z = 0 := by
  have h : min (1 : ℝ) (2 * (1 - ‖z‖)) = 1 := min_eq_left (by linarith)
  ext i
  have hi : |z i| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm z i).trans (by linarith)
  simp [gy, h, clampS_of_abs_le hi]

/-! ### The algebra of the box map -/

/-- What the algebra of the box map uses. -/
structure Good (tlo thi : ℝ) : Prop where
  hμ : 0 < D.μ
  hμ4 : D.μ < 1 / 4
  hκ : 0 < D.κ
  hκμ : D.κ ≤ (1 - 2 * D.μ) / 3
  hcc : 0 ≤ D.cc
  hεc : 0 < D.εc
  hε₁ : 0 ≤ D.ε₁
  hε₁c : D.ε₁ ≤ D.εc
  hD01 : ∀ m, D.D m ∈ Icc (0 : ℝ) 1
  hba : ∀ i < D.Na, D.ba i < D.ba (i + 1)
  hba0 : D.ba 0 = 0
  hbaN : D.ba D.Na = 1
  hbb : ∀ i < D.Nb, D.bb i < D.bb (i + 1)
  hbb0 : D.bb 0 = 0
  hbbN : D.bb D.Nb = 1
  hNa : 0 < D.Na
  hNb : 0 < D.Nb
  hP0 : D.Pa 0 = D.Pb 0
  hPN : D.Pa D.Na = D.Pb D.Nb
  hαt : ∀ t ∈ Icc D.μ (1 - D.μ), polygon D.Na D.ba D.Pa (D.uP t) = D.α t 0
  hβt : ∀ t ∈ Icc D.μ (1 - D.μ), polygon D.Nb D.bb D.Pb (D.uP t) = D.βh t 0
  /-- outside `(μ, 1 − μ)`, the two sheets of the lens agree -/
  hαβ : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
    D.α t m = D.βh t m
  /-- on the core, `Fψ` is `α` -/
  hFψ0 : ∀ t m, D.Fψ t m 0 = D.α t m
  /-- outside `(μ, 1 − μ)`, `F` is affine in the fibre directions, and so is the chart -/
  hFψlin : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
    ∀ w : Fin nN → ℝ, ‖w‖ ≤ 1 → D.Fψ t m w = D.α t m + D.disp t m (Fin.cons 0 ((D.ε₁ / D.εc) • w))
  hdispLin : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
    ∀ w w' : Fin nN → ℝ, ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ‖w + w'‖ ≤ 1 →
    D.disp t m (Fin.cons 0 (w + w')) = D.disp t m (Fin.cons 0 w) + D.disp t m (Fin.cons 0 w')
  /-- the shift vanishes where the push does -/
  hshift0 : ∀ t m ρ, D.z0 t m ρ = -D.dep t → D.GWs t m ρ = D.GW t m ∧ D.sWs t m ρ = D.sW t m
  /-- on the legs, the shifted chart uses the same (linear) fibre frame -/
  hlegS : ∀ t ∈ Icc tlo thi, (t ≤ D.μ ∨ 1 - D.μ ≤ t) → ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ ρ,
    ∀ w : Fin nN → ℝ, ‖w‖ ≤ 1 → D.dispS t m ρ (Fin.cons 0 w) = D.disp t m (Fin.cons 0 w)

variable {D} {tlo thi : ℝ}

theorem Good.one_sub_two_mu_pos (hD : Good D tlo thi) : 0 < 1 - 2 * D.μ := by
  have := hD.hμ4; linarith

namespace Data

theorem uP_nonpos (hD : Good D tlo thi) {t : ℝ} (ht : t ≤ D.μ) : D.uP t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) hD.one_sub_two_mu_pos.le

theorem one_le_uP (hD : Good D tlo thi) {t : ℝ} (ht : 1 - D.μ ≤ t) : 1 ≤ D.uP t := by
  rw [uP, le_div_iff₀ hD.one_sub_two_mu_pos]; linarith

theorem uP_mem (hD : Good D tlo thi) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ)) : D.uP t ∈ Icc (0 : ℝ) 1 := by
  have h := hD.one_sub_two_mu_pos
  refine ⟨div_nonneg (by linarith [ht.1]) h.le, ?_⟩
  rw [uP, div_le_one h]; linarith [ht.2]

theorem kk_nonneg (t : ℝ) : 0 ≤ D.kk t := le_min (c01_nonneg _) (c01_nonneg _)

theorem kk_le_one (t : ℝ) : D.kk t ≤ 1 := (min_le_left _ _).trans (c01_le_one _)

theorem kk_of_out (hD : Good D tlo thi) {t : ℝ} (ht : t ≤ D.μ ∨ 1 - D.μ ≤ t) : D.kk t = 0 := by
  rcases ht with ht | ht
  · rw [kk, c01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.hκ.le)]
    exact min_eq_left (c01_nonneg _)
  · rw [kk, c01_of_nonpos (x := ((1 - D.μ - t) / D.κ))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.hκ.le)]
    exact min_eq_right (c01_nonneg _)

/-- Away from the ends, the cones reach the apex. -/
theorem kk_of_mid (hD : Good D tlo thi) {t : ℝ} (ht : D.uP t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : D.kk t = 1 := by
  have h := hD.one_sub_two_mu_pos
  have h1 : 1 / 3 * (1 - 2 * D.μ) ≤ t - D.μ := by
    have := ht.1; rw [uP, le_div_iff₀ h] at this; linarith
  have h2 : t - D.μ ≤ 2 / 3 * (1 - 2 * D.μ) := by
    have := ht.2; rw [uP, div_le_iff₀ h] at this; linarith
  have hκ := hD.hκμ
  rw [kk, c01_of_one_le, c01_of_one_le, min_self]
  · rw [le_div_iff₀ hD.hκ]; linarith
  · rw [le_div_iff₀ hD.hκ]; linarith

/-- The two cones agree over the common end points. -/
theorem cA_eq_cB_of_tgt (hD : Good D tlo thi) {u r : ℝ} (hu : u ≤ 1 / 3 ∨ 2 / 3 ≤ u) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : D.cA (tgt u) r = D.cB (tgt u) r := by
  rcases hu with hu | hu
  · have ht : tgt u = 0 := c01_of_nonpos (by linarith)
    rw [ht, cA, cB, coneRect_of_le hD.hba _ _ (by rw [hD.hba0]) hr0,
      coneRect_of_le hD.hbb _ _ (by rw [hD.hbb0]) hr0, hD.hP0]
  · have ht : tgt u = 1 := c01_of_one_le (by linarith)
    rw [ht, cA, cB, coneRect_of_ge hD.hba _ _ (by rw [hD.hbaN]) hr1,
      coneRect_of_ge hD.hbb _ _ (by rw [hD.hbbN]) hr1, hD.hPN]

theorem cA_tgt_eq_cB (hD : Good D tlo thi) (t : ℝ) :
    D.cA (tgt (D.uP t)) (D.kk t) = D.cB (tgt (D.uP t)) (D.kk t) := by
  by_cases hm : D.uP t ∈ Icc (1 / 3 : ℝ) (2 / 3)
  · rw [kk_of_mid hD hm, cA, cB, coneRect_one, coneRect_one]
  · refine cA_eq_cB_of_tgt hD ?_ (kk_nonneg t) (kk_le_one t)
    by_contra h
    simp only [not_or, not_le] at h
    exact hm ⟨h.1.le, h.2.le⟩

/-- At height `0` outside `(μ, 1 − μ)`, the cone is the end point of the polygon. -/
theorem cA_out (hD : Good D tlo thi) {u u' : ℝ} (h : (u ≤ 0 ∧ u' ≤ 0) ∨ (1 ≤ u ∧ 1 ≤ u')) :
    D.cA u 0 = D.cA u' 0 := by
  simp only [cA, coneRect_zero]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [polygon_of_le hD.hba _ (by rw [hD.hba0]; exact h),
      polygon_of_le hD.hba _ (by rw [hD.hba0]; exact h')]
  · rw [polygon_of_ge hD.hba _ (by rw [hD.hbaN]; exact h),
      polygon_of_ge hD.hba _ (by rw [hD.hbaN]; exact h')]

theorem cB_out (hD : Good D tlo thi) {u u' : ℝ} (h : (u ≤ 0 ∧ u' ≤ 0) ∨ (1 ≤ u ∧ 1 ≤ u')) :
    D.cB u 0 = D.cB u' 0 := by
  simp only [cB, coneRect_zero]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [polygon_of_le hD.hbb _ (by rw [hD.hbb0]; exact h),
      polygon_of_le hD.hbb _ (by rw [hD.hbb0]; exact h')]
  · rw [polygon_of_ge hD.hbb _ (by rw [hD.hbbN]; exact h),
      polygon_of_ge hD.hbb _ (by rw [hD.hbbN]; exact h')]

theorem oA_zero (t : ℝ) : D.oA t 0 = 0 := sub_self _

theorem oB_zero (t : ℝ) : D.oB t 0 = 0 := sub_self _

/-- The slide stays on the same side outside `(0, 1)`. -/
theorem sl_out {u p : ℝ} (hp0 : 0 ≤ p) (h : u ≤ 0 ∨ 1 ≤ u) :
    (u ≤ 0 ∧ sl u p ≤ 0) ∨ (1 ≤ u ∧ 1 ≤ sl u p) := by
  rcases h with h | h
  · exact Or.inl ⟨h, (sl_of_nonpos h hp0).le⟩
  · exact Or.inr ⟨h, (sl_of_one_le h hp0).ge⟩

theorem tgt_out {u : ℝ} (h : u ≤ 0 ∨ 1 ≤ u) :
    (u ≤ 0 ∧ tgt u ≤ 0) ∨ (1 ≤ u ∧ 1 ≤ tgt u) := by
  rcases h with h | h
  · exact Or.inl ⟨h, (c01_of_nonpos (by linarith)).le⟩
  · exact Or.inr ⟨h, (c01_of_one_le (by linarith)).ge⟩

/-- **No move outside `(μ, 1 − μ)`.** -/
theorem core_of_out (hD : Good D tlo thi) {t : ℝ} (htI : t ∈ Icc tlo thi)
    (ht : t ≤ D.μ ∨ 1 - D.μ ≤ t) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) (ℓ : ℝ) :
    D.core t m ℓ = D.α t m := by
  have hkk := kk_of_out hD ht
  have hu : D.uP t ≤ 0 ∨ 1 ≤ D.uP t := ht.imp (uP_nonpos hD) (one_le_uP hD)
  have hoAB : ∀ m' : Fin k → ℝ, ‖m'‖ ≤ 1 → D.oA t m' = D.oB t m' := fun m' hm' => by
    simp only [oA, oB, hD.hαβ t htI ht m' hm', hD.hαβ t htI ht 0 (by simp)]
  have hsh : ‖shrink (ph 2 ℓ) m‖ ≤ 1 := (norm_shrink_le (ph_le_one 2 ℓ) m).trans hm
  have h1 : min (0 : ℝ) (ph 0 ℓ) = 0 := min_eq_left (ph_nonneg _ _)
  have h5 : min (0 : ℝ) (1 - ph 4 ℓ) = 0 := min_eq_left (by linarith [ph_le_one 4 ℓ])
  have h2 : D.cA (sl (D.uP t) (ph 1 ℓ)) 0 = D.cA (D.uP t) 0 := by
    rcases sl_out (ph_nonneg 1 ℓ) hu with ⟨a, b⟩ | ⟨a, b⟩
    · exact cA_out hD (Or.inl ⟨b, a⟩)
    · exact cA_out hD (Or.inr ⟨b, a⟩)
  have h4 : D.cB (sl (D.uP t) (1 - ph 3 ℓ)) 0 = D.cB (tgt (D.uP t)) 0 := by
    have hp : 0 ≤ 1 - ph 3 ℓ := by linarith [ph_le_one 3 ℓ]
    rcases sl_out hp hu with ⟨a, b⟩ | ⟨a, b⟩
    · rcases tgt_out hu with ⟨-, c⟩ | ⟨a', -⟩
      · exact cB_out hD (Or.inl ⟨b, c⟩)
      · linarith
    · rcases tgt_out hu with ⟨a', -⟩ | ⟨-, c⟩
      · linarith
      · exact cB_out hD (Or.inr ⟨b, c⟩)
  simp only [core, h1, hkk, h2, h4, h5, hoAB _ hm, hoAB _ hsh]
  abel

/-- **At progress `0` the core is `α`.** -/
theorem core_zero (hD : Good D tlo thi) {t : ℝ} (htI : t ∈ Icc tlo thi) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) : D.core t m 0 = D.α t m := by
  by_cases ht : t ≤ D.μ ∨ 1 - D.μ ≤ t
  · exact core_of_out hD htI ht hm 0
  simp only [not_or, not_le] at ht
  have hu := uP_mem hD ⟨ht.1.le, ht.2.le⟩
  simp only [core, ph_zero, min_eq_right (kk_nonneg t), sl_zero hu.1 hu.2, sub_zero, sl_one,
    shrink_zero hm, min_eq_left (kk_le_one t)]
  abel

/-- **At progress `1` the core is the pushed `G`-curve.** -/
theorem core_one (hD : Good D tlo thi) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ)) (m : Fin k → ℝ) :
    D.core t m 1 = D.βh t m := by
  have hu := uP_mem hD ht
  have hA : D.cA (D.uP t) 0 = D.α t 0 := by rw [cA, coneRect_zero, hD.hαt t ht]
  have hB : D.cB (D.uP t) 0 = D.βh t 0 := by rw [cB, coneRect_zero, hD.hβt t ht]
  simp only [core, ph_one_of_le (by norm_num : (0 : ℕ) ≤ 4), ph_one_of_le (by norm_num : 1 ≤ 4),
    ph_one_of_le (by norm_num : 2 ≤ 4), ph_one_of_le (by norm_num : 3 ≤ 4),
    ph_one_of_le (by norm_num : 4 ≤ 4), min_eq_left (kk_le_one t), sl_one, shrink_one, oA_zero,
    oB_zero, sub_self, sl_zero hu.1 hu.2, min_eq_right (kk_nonneg t), hA, hB,
    cA_tgt_eq_cB hD t]
  simp only [oA, oB]
  abel

theorem z0_of_far {t : ℝ} {m : Fin k → ℝ} {ρ : ℝ} (h : D.τ m - D.cc * max 0 (ρ - D.ρ₁) ≤ 0) :
    D.z0 t m ρ = -D.dep t := by
  rw [z0, max_eq_left ((min_le_left _ _).trans h), mul_zero, add_zero]

theorem collar_of_z0 (hD : Good D tlo thi) {t : ℝ} {m : Fin k → ℝ} {ρ : ℝ}
    (h : D.z0 t m ρ = -D.dep t) : D.collar t m ρ = 0 := by
  obtain ⟨h1, h2⟩ := hD.hshift0 t m ρ h
  rw [collar, h, βh, h1, dispS, disp, h2, sub_self]

theorem disp_zero (t : ℝ) (m : Fin k → ℝ) : D.disp t m 0 = 0 := by
  simp [disp, Steps.disp, clampS_zero_right (Steps.ramp_nonneg _ _ _)]

theorem dispS_zero (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : D.dispS t m ρ 0 = 0 := by
  simp [dispS, Steps.disp, clampS_zero_right (Steps.ramp_nonneg _ _ _)]

theorem dispS_cons_add (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) (a : ℝ) (w : Fin nN → ℝ) :
    D.dispS t m ρ (Fin.cons a 0) + D.dispS t m ρ (Fin.cons 0 w) = D.dispS t m ρ (Fin.cons a w) := by
  have h : (Fin.cons a 0 : Fin (nN + 1) → ℝ) + Fin.cons 0 w = Fin.cons a w := by
    rw [Box.cons_add_cons]; simp
  rw [dispS, dispS, dispS, ← smul_add, ← D.S.disp_add, h]
  intro i
  refine Fin.cases (Or.inr rfl) (fun j => Or.inl rfl) i

theorem disp_cons_add (t : ℝ) (m : Fin k → ℝ) (a : ℝ) (w : Fin nN → ℝ) :
    D.disp t m (Fin.cons a 0) + D.disp t m (Fin.cons 0 w) = D.disp t m (Fin.cons a w) := by
  have h : (Fin.cons a 0 : Fin (nN + 1) → ℝ) + Fin.cons 0 w = Fin.cons a w := by
    rw [Box.cons_add_cons]; simp
  rw [disp, disp, disp, ← smul_add, ← D.S.disp_add, h]
  intro i
  refine Fin.cases (Or.inr rfl) (fun j => Or.inl rfl) i

theorem yv_of_gy_eq {t : ℝ} {m : Fin k → ℝ} {z : Fin nN → ℝ} (h : gy (D.D m) z = z) :
    D.yv t m z = D.Fψ t m z - D.α t m := by
  have h0 : (Fin.cons 0 ((D.ε₁ / D.εc) • (z - gy (D.D m) z)) : Fin (nN + 1) → ℝ) = 0 := by
    rw [h, sub_self, smul_zero]
    ext i; refine Fin.cases rfl (fun j => rfl) i
  rw [yv, h0, dispS_zero, add_zero, h]

theorem ell_of_norm_ge {m : Fin k → ℝ} {ρ : ℝ} (hD0 : 0 ≤ D.D m) (hρ : 1 / 2 ≤ ρ) :
    D.ell m ρ = 0 := by
  rw [ell, σ_of_ge hρ, sub_self, min_eq_left hD0]

theorem ell_of_D_zero {m : Fin k → ℝ} (hDm : D.D m = 0) (ρ : ℝ) : D.ell m ρ = 0 := by
  have : σ ρ ≤ 1 := c01_le_one _
  rw [ell, hDm, min_eq_right (by linarith : (0 : ℝ) ≤ 1 - σ ρ)]

theorem ell_of_sat {m : Fin k → ℝ} {ρ : ℝ} (hDm : D.D m = 1) (hρ : ρ ≤ 1 / 4) : D.ell m ρ = 1 := by
  rw [ell, σ_of_le hρ, hDm, sub_zero, min_self]

/-- **On the fibre faces of the box, `Q = F`.** -/
theorem Q_of_norm_one (hD : Good D tlo thi) {t : ℝ} (htI : t ∈ Icc tlo thi) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) (hD0 : 0 ≤ D.D m)
    {z : Fin nN → ℝ} (hz : ‖z‖ = 1) (hτ : D.τ m - D.cc * max 0 (1 - D.ρ₁) ≤ 0) :
    D.Q t m z = D.Fψ t m z := by
  rw [Q, ell_of_norm_ge hD0 (by rw [hz]; norm_num), core_zero hD htI hm,
    collar_of_z0 hD (z0_of_far (by rw [hz]; exact hτ)), yv_of_gy_eq (gy_of_norm_eq_one hD0 hz)]
  abel

/-- **Where the depth is `0`, `Q = F`.** -/
theorem Q_of_D_zero (hD : Good D tlo thi) {t : ℝ} (htI : t ∈ Icc tlo thi) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) (hDm : D.D m = 0)
    (hτ : D.τ m ≤ 0) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1) : D.Q t m z = D.Fψ t m z := by
  have hτ' : D.τ m - D.cc * max 0 (‖z‖ - D.ρ₁) ≤ 0 := by
    have := mul_nonneg hD.hcc (le_max_left 0 (‖z‖ - D.ρ₁)); linarith
  have hg : gy (D.D m) z = z := by rw [hDm]; exact gy_zero hz
  rw [Q, ell_of_D_zero hDm, core_zero hD htI hm, collar_of_z0 hD (z0_of_far hτ'), yv_of_gy_eq hg]
  abel

/-- **Outside `(μ, 1 − μ)`: the chart form, everywhere** (at the shifted base). -/
theorem Q_of_out (hD : Good D tlo thi) {t : ℝ} (htI : t ∈ Icc tlo thi)
    (ht : t ≤ D.μ ∨ 1 - D.μ ≤ t) {m : Fin k → ℝ} (hm : ‖m‖ ≤ 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1) :
    D.Q t m z = D.GWs t m ‖z‖ +
      D.dispS t m ‖z‖ (Fin.cons (D.z0 t m ‖z‖ / D.εc) ((D.ε₁ / D.εc) • z)) := by
  have hl := (hD.hD01 m).1
  have hsc : ∀ w : Fin nN → ℝ, ‖w‖ ≤ 1 → ‖(D.ε₁ / D.εc) • w‖ ≤ 1 := fun w hw => by
    have h0 : 0 ≤ D.ε₁ / D.εc := div_nonneg hD.hε₁ hD.hεc.le
    have h1 : D.ε₁ / D.εc ≤ 1 := (div_le_one hD.hεc).2 hD.hε₁c
    rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg w]
  have hg1 := (norm_gy_le hl hz).trans hz
  have hg2 := (norm_sub_gy_le hl hz).trans hz
  set s := D.ε₁ / D.εc
  have hsum : s • gy (D.D m) z + s • (z - gy (D.D m) z) = s • z := by
    rw [← smul_add, add_sub_cancel]
  have hyv : D.yv t m z = D.dispS t m ‖z‖ (Fin.cons 0 (s • z)) := by
    rw [yv, hD.hFψlin t htI ht m hm _ hg1, add_sub_cancel_left,
      hD.hlegS t htI ht m hm ‖z‖ _ (hsc _ hg2), hD.hlegS t htI ht m hm ‖z‖ _ (hsc _ hz),
      ← hsum, hD.hdispLin t htI ht m hm _ _ (hsc _ hg1) (hsc _ hg2) (by rw [hsum]; exact hsc _ hz)]
  rw [Q, core_of_out hD htI ht hm, hyv, collar, hD.hαβ t htI ht m hm,
    ← dispS_cons_add t m ‖z‖ (D.z0 t m ‖z‖ / D.εc) (s • z)]
  abel

/-- **Near the core where the depth is `1`: the chart form** (at the shifted base). -/
theorem Q_sat (hD : Good D tlo thi) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ)) {m : Fin k → ℝ}
    (hDm : D.D m = 1) {z : Fin nN → ℝ} (hz : ‖z‖ ≤ 1 / 4) :
    D.Q t m z = D.GWs t m ‖z‖ +
      D.dispS t m ‖z‖ (Fin.cons (D.z0 t m ‖z‖ / D.εc) ((D.ε₁ / D.εc) • z)) := by
  have hg : gy (D.D m) z = 0 := by rw [hDm]; exact gy_of_le_half (by linarith)
  have hyv : D.yv t m z = D.dispS t m ‖z‖ (Fin.cons 0 ((D.ε₁ / D.εc) • z)) := by
    rw [yv, hg, hD.hFψ0, sub_self, zero_add, sub_zero]
  rw [Q, ell_of_sat hDm hz, core_one hD ht, hyv, collar,
    ← dispS_cons_add t m ‖z‖ (D.z0 t m ‖z‖ / D.εc) ((D.ε₁ / D.εc) • z)]
  abel

/-- The cone of the body: from the apex over both polygons. -/
def coneSet : Set (Fin d → ℝ) :=
  coneOver D.c (polygon D.Na D.ba D.Pa '' Icc 0 1 ∪ polygon D.Nb D.bb D.Pb '' Icc 0 1)

theorem cA_mem (hD : Good D tlo thi) (u : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : D.cA u r ∈ D.coneSet := by
  have := coneRect_mem_cone hD.hba hD.hNa D.Pa D.c u hr
  rw [hD.hba0, hD.hbaN] at this
  exact coneOver_mono _ subset_union_left this

theorem cB_mem (hD : Good D tlo thi) (u : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : D.cB u r ∈ D.coneSet := by
  have := coneRect_mem_cone hD.hbb hD.hNb D.Pb D.c u hr
  rw [hD.hbb0, hD.hbbN] at this
  exact coneOver_mono _ subset_union_right this

theorem ph_of_le {j : ℕ} {ℓ : ℝ} (h : 5 * ℓ ≤ j) : ph j ℓ = 0 := c01_of_nonpos (by linarith)

theorem ph_of_ge {j : ℕ} {ℓ : ℝ} (h : (j : ℝ) + 1 ≤ 5 * ℓ) : ph j ℓ = 1 := c01_of_one_le (by linarith)

/-- **Every core point is a cone point plus small `M`-offsets** (in `(μ, 1 − μ)`). -/
theorem core_mem (hD : Good D tlo thi) {t : ℝ} (ht : t ∈ Icc D.μ (1 - D.μ)) {m : Fin k → ℝ}
    (hm : ‖m‖ ≤ 1) (ℓ : ℝ) :
    ∃ y ∈ D.coneSet, ∃ m₁ m₂ m₃ : Fin k → ℝ, ‖m₁‖ ≤ 1 ∧ ‖m₂‖ ≤ 1 ∧ ‖m₃‖ ≤ 1 ∧
      D.core t m ℓ = y + (D.oA t m₁ + D.oB t m₂ - D.oB t m₃) := by
  have hu := uP_mem hD ht
  have hκ : (D.kk t) ∈ Icc (0 : ℝ) 1 := ⟨kk_nonneg t, kk_le_one t⟩
  have hA0 : D.cA (D.uP t) 0 = D.α t 0 := by rw [cA, coneRect_zero, hD.hαt t ht]
  have h0 : ‖(0 : Fin k → ℝ)‖ ≤ 1 := by simp
  have hsh : ∀ l, l ≤ 1 → ‖shrink l m‖ ≤ 1 := fun l hl =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]
      have hmi : |m i| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm m i).trans hm
      exact (abs_clampS_le (by linarith)).trans hmi
  -- the phases
  rcases le_or_gt (5 * ℓ) 1 with h1 | h1
  · -- phase 1
    refine ⟨D.cA (D.uP t) (min (D.kk t) (ph 0 ℓ)), cA_mem hD (D.uP t) ⟨le_min hκ.1 (ph_nonneg _ _),
      (min_le_left _ _).trans hκ.2⟩, m, 0, 0, hm, h0, h0, ?_⟩
    simp only [core, ph_of_le (j := 1) (by exact_mod_cast h1), ph_of_le (j := 2) (by push_cast; linarith),
      ph_of_le (j := 3) (by push_cast; linarith), ph_of_le (j := 4) (by push_cast; linarith),
      sl_zero hu.1 hu.2, shrink_zero hm, sub_zero, sl_one, min_eq_left hκ.2, oB_zero]
    simp only [oA, hA0]
    abel
  rcases le_or_gt (5 * ℓ) 2 with h2 | h2
  · -- phase 2
    refine ⟨D.cA (sl (D.uP t) (ph 1 ℓ)) (D.kk t), cA_mem hD _ hκ, m, 0, 0, hm, h0, h0, ?_⟩
    simp only [core, ph_of_ge (j := 0) (by push_cast; linarith),
      ph_of_le (j := 2) (by exact_mod_cast h2), ph_of_le (j := 3) (by push_cast; linarith),
      ph_of_le (j := 4) (by push_cast; linarith), min_eq_left hκ.2, shrink_zero hm, sub_zero,
      sl_one, oB_zero]
    simp only [oA, hA0]
    abel
  rcases le_or_gt (5 * ℓ) 3 with h3 | h3
  · -- phase 3: the offset switch
    refine ⟨D.cA (tgt (D.uP t)) (D.kk t), cA_mem hD _ hκ, shrink (ph 2 ℓ) m, m, shrink (ph 2 ℓ) m,
      hsh _ (ph_le_one _ _), hm, hsh _ (ph_le_one _ _), ?_⟩
    simp only [core, ph_of_ge (j := 0) (by push_cast; linarith),
      ph_of_ge (j := 1) (by push_cast; linarith), ph_of_le (j := 3) (by exact_mod_cast h3),
      ph_of_le (j := 4) (by push_cast; linarith), min_eq_left hκ.2, sl_one, sub_zero]
    simp only [oA, hA0]
    abel
  rcases le_or_gt (5 * ℓ) 4 with h4 | h4
  · -- phase 4
    refine ⟨D.cB (sl (D.uP t) (1 - ph 3 ℓ)) (D.kk t), cB_mem hD _ hκ, 0, m, 0, h0, hm, h0, ?_⟩
    simp only [core, ph_of_ge (j := 0) (by push_cast; linarith),
      ph_of_ge (j := 1) (by push_cast; linarith), ph_of_ge (j := 2) (by push_cast; linarith),
      ph_of_le (j := 4) (by exact_mod_cast h4), min_eq_left hκ.2, sl_one, shrink_one, sub_zero,
      oA_zero, oB_zero, cA_tgt_eq_cB hD t]
    simp only [oA, hA0]
    abel
  · -- phase 5
    refine ⟨D.cB (D.uP t) (min (D.kk t) (1 - ph 4 ℓ)), cB_mem hD _ ⟨le_min hκ.1 (by linarith [ph_le_one 4 ℓ]),
      (min_le_left _ _).trans hκ.2⟩, 0, m, 0, h0, hm, h0, ?_⟩
    simp only [core, ph_of_ge (j := 0) (by push_cast; linarith),
      ph_of_ge (j := 1) (by push_cast; linarith), ph_of_ge (j := 2) (by push_cast; linarith),
      ph_of_ge (j := 3) (by push_cast; linarith), min_eq_left hκ.2, sl_one, shrink_one,
      sub_self, sl_zero hu.1 hu.2, oA_zero, oB_zero, cA_tgt_eq_cB hD t]
    simp only [oA, hA0]
    abel

end Data

end SBox

end AdmissiblePrescribable
