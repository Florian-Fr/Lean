module

public import AdmissiblePrescribable.PLTop.Margin

@[expose] public section

/-!
# Barycentres, tents and clamps

Elementary pieces of the finger homotopy in step 4 of the finger-crossing proof of
[paper, Lemma 5.1] (the steps are listed in `PLTop/Finger.lean`).

* `clamp01 x = max 0 (min 1 x)` gives the time profiles of the phases.
* `bary s` is the barycentre of the face `s`; it lies in the open face. Its coordinates on `s` are
  at least `1/(N+1)`, so a point of `Δ_N` closer than that to `bary s` (in the sup metric) has
  support containing `s` (`mem_upCone_of_dist_bary_lt`). A point vanishing on `s` is at distance
  at least `1/(N+1)` from `bary s` (`le_dist_bary`).
* `tent y ρ` is `1` on the closed ball of radius `ρ/2` about `y` and `0` outside the open ball of
  radius `ρ`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {N : ℕ}

/-! ### Clamping to `[0, 1]` -/

/-- `x` clamped to `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp01_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  rw [min_eq_left hx, max_eq_right zero_le_one]

theorem clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

theorem clamp01_mono : Monotone clamp01 := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp01_pos {x : ℝ} (hx : 0 < clamp01 x) : 0 < x := by
  by_contra h
  rw [clamp01_of_nonpos (not_lt.1 h)] at hx
  exact lt_irrefl 0 hx

theorem clamp01_lt_one {x : ℝ} (hx : clamp01 x < 1) : x < 1 := by
  by_contra h
  rw [clamp01_of_one_le (not_lt.1 h)] at hx
  exact lt_irrefl 1 hx

/-! ### Barycentres -/

/-- The barycentre of the face `s`. -/
def bary (s : Finset (Fin (N + 1))) : Fin (N + 1) → ℝ :=
  fun v => if v ∈ s then ((#s : ℕ) : ℝ)⁻¹ else 0

theorem bary_of_mem {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hv : v ∈ s) :
    bary s v = ((#s : ℕ) : ℝ)⁻¹ := ite_eq_left hv

theorem bary_of_notMem {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hv : v ∉ s) :
    bary s v = 0 := ite_eq_right hv

theorem supp_bary (s : Finset (Fin (N + 1))) : supp (bary s) = s := by
  ext v
  rw [mem_supp]
  by_cases hv : v ∈ s
  · rw [bary_of_mem hv]
    have : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 ⟨v, hv⟩)
    simp only [hv, iff_true]
    exact (inv_pos.2 this).ne'
  · simp [bary_of_notMem hv, hv]

theorem bary_mem_simplex {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : bary s ∈ Simplex N := by
  refine ⟨fun v => ?_, ?_⟩
  · unfold bary
    split_ifs
    · positivity
    · exact le_rfl
  · unfold bary
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 hs)
    field_simp

theorem bary_mem_openFace {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : bary s ∈ openFace s :=
  ⟨bary_mem_simplex hs, supp_bary s⟩

theorem bary_mem_face {s : Finset (Fin (N + 1))} (hs : s.Nonempty) : bary s ∈ face s :=
  ⟨bary_mem_simplex hs, (supp_bary s).subset⟩

/-- The coordinates of `bary s` on `s` are at least `1/(N+1)`. -/
theorem inv_le_bary {s : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hv : v ∈ s) :
    ((N : ℝ) + 1)⁻¹ ≤ bary s v := by
  rw [bary_of_mem hv]
  have h1 : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 ⟨v, hv⟩)
  have h2 : (#s : ℝ) ≤ N + 1 := by
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  exact inv_anti₀ h1 h2

/-- A point of `Δ_N` closer than `1/(N+1)` to `bary s` has support containing `s`. -/
theorem mem_upCone_of_dist_bary_lt {s : Finset (Fin (N + 1))} {p : Fin (N + 1) → ℝ}
    (hp : p ∈ Simplex N) (h : dist p (bary s) < ((N : ℝ) + 1)⁻¹) : p ∈ upCone s := by
  refine ⟨hp, fun v hv => mem_supp.2 fun hpv => ?_⟩
  have h1 := inv_le_bary hv
  have h2 : dist (p v) (bary s v) ≤ dist p (bary s) := dist_le_pi_dist p (bary s) v
  rw [hpv, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ((inv_pos.2 (by positivity)).le.trans
    h1)] at h2
  linarith

/-- A point vanishing on `s` is at distance at least `1/(N+1)` from `bary s`. -/
theorem le_dist_bary {s : Finset (Fin (N + 1))} {p : Fin (N + 1) → ℝ} {v : Fin (N + 1)}
    (hv : v ∈ s) (hp : p v = 0) : ((N : ℝ) + 1)⁻¹ ≤ dist p (bary s) := by
  have h1 := inv_le_bary hv
  have h2 : dist (p v) (bary s v) ≤ dist p (bary s) := dist_le_pi_dist p (bary s) v
  rw [hp, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ((inv_pos.2 (by positivity)).le.trans
    h1)] at h2
  linarith

/-- Points of disjoint faces: `x ∈ face t` is at distance at least `1/(N+1)` from `bary s` if
`s` is nonempty and disjoint from `t`. -/
theorem le_dist_bary_of_mem_face {s t : Finset (Fin (N + 1))} (hs : s.Nonempty)
    (hst : Disjoint s t) {x : Fin (N + 1) → ℝ} (hx : x ∈ face t) :
    ((N : ℝ) + 1)⁻¹ ≤ dist x (bary s) := by
  obtain ⟨v, hv⟩ := hs
  refine le_dist_bary hv (notMem_supp.1 fun h => ?_)
  exact Finset.disjoint_left.1 hst hv (hx.2 h)

/-! ### Tents -/

/-- The tent of radius `ρ` about `y`: `1` on the closed ball of radius `ρ/2`, `0` off the open
ball of radius `ρ`. -/
def tent (y : Fin (N + 1) → ℝ) (ρ : ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  clamp01 (2 - 2 * dist p y / ρ)

theorem tent_nonneg (y : Fin (N + 1) → ℝ) (ρ : ℝ) (p : Fin (N + 1) → ℝ) : 0 ≤ tent y ρ p :=
  clamp01_nonneg _

theorem tent_le_one (y : Fin (N + 1) → ℝ) (ρ : ℝ) (p : Fin (N + 1) → ℝ) : tent y ρ p ≤ 1 :=
  clamp01_le_one _

theorem continuous_tent (y : Fin (N + 1) → ℝ) (ρ : ℝ) : Continuous (tent y ρ) :=
  continuous_clamp01.comp (continuous_const.sub
    ((continuous_const.mul (continuous_id.dist continuous_const)).div_const ρ))

theorem tent_eq_one {y p : Fin (N + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : dist p y ≤ ρ / 2) :
    tent y ρ p = 1 := by
  refine clamp01_of_one_le ?_
  have : 2 * dist p y / ρ ≤ 1 := by
    rw [div_le_one hρ]
    linarith
  linarith

theorem tent_eq_zero {y p : Fin (N + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ dist p y) :
    tent y ρ p = 0 := by
  refine clamp01_of_nonpos ?_
  have : 2 ≤ 2 * dist p y / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  linarith

theorem dist_lt_of_tent_pos {y p : Fin (N + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : 0 < tent y ρ p) : dist p y < ρ := by
  by_contra h'
  rw [tent_eq_zero hρ (not_lt.1 h')] at h
  exact lt_irrefl 0 h

end AdmissiblePrescribable

end
