module

public import AdmissiblePrescribable.PLTop.PLKit.PLOps

@[expose] public section

/-!
# Frames with clamped one-column steps (C2♭)

A `Steps d p` is a start frame `N₀ : ℝ^p → ℝ^d` and `n` steps; step `k` adds the vector `w k` to
column `col k`, over the parameter interval `[a k, b k]`. The *displacement*

`disp s z = N₀ z + Σ_k clampS (ramp k s) (z (col k)) • w k`

is PL in `(s, z)` (no products: the ramp enters through a clamp), additive over coordinates with
disjoint supports, and equal to `M z` for a mixture `M = N₀ + Σ_k μ_k [w k in column col k]` with
`μ_k ∈ [0, 1]`, `μ_k = 1` once step `k` is over and `μ_k = 0` before it starts (`disp_mem`),
provided `|z i| ≤ 1`.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

/-- The matrix with column `j` equal to `v` and all other columns zero. -/
def colMat {d p : ℕ} (j : Fin p) (v : Fin d → ℝ) : Matrix (Fin d) (Fin p) ℝ :=
  Matrix.of fun r c => if c = j then v r else 0

theorem colMat_mulVec {d p : ℕ} (j : Fin p) (v : Fin d → ℝ) (z : Fin p → ℝ) :
    colMat j v *ᵥ z = z j • v := by
  ext r
  simp [colMat, mulVec, dotProduct, mul_comm]

/-- Frames with one-column steps. -/
structure Steps (d p : ℕ) where
  n : ℕ
  N₀ : Matrix (Fin d) (Fin p) ℝ
  col : Fin n → Fin p
  w : Fin n → Fin d → ℝ
  a : Fin n → ℝ
  b : Fin n → ℝ

namespace Steps

variable {d p : ℕ} (S : Steps d p)

/-- The ramp of step `k`: `0` before `a k`, `1` after `b k`, affine in between. -/
def ramp (k : Fin S.n) (s : ℝ) : ℝ := max 0 (min 1 ((s - S.a k) / (S.b k - S.a k)))

theorem ramp_nonneg (k : Fin S.n) (s : ℝ) : 0 ≤ S.ramp k s := le_max_left _ _

theorem ramp_of_le (k : Fin S.n) {s : ℝ} (hab : S.a k < S.b k) (hs : s ≤ S.a k) :
    S.ramp k s = 0 := by
  have : (s - S.a k) / (S.b k - S.a k) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)
  simp [ramp, min_le_of_right_le this]

theorem ramp_of_ge (k : Fin S.n) {s : ℝ} (hab : S.a k < S.b k) (hs : S.b k ≤ s) :
    S.ramp k s = 1 := by
  have : 1 ≤ (s - S.a k) / (S.b k - S.a k) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  simp [ramp, min_eq_left this]

/-- The displacement. -/
def disp (s : ℝ) (z : Fin p → ℝ) : Fin d → ℝ :=
  S.N₀ *ᵥ z + ∑ k, clampS (S.ramp k s) (z (S.col k)) • S.w k

/-- The mixture frame with weights `μ`. -/
def mix (μ : Fin S.n → ℝ) : Matrix (Fin d) (Fin p) ℝ :=
  S.N₀ + ∑ k, μ k • colMat (S.col k) (S.w k)

theorem mix_mulVec (μ : Fin S.n → ℝ) (z : Fin p → ℝ) :
    S.mix μ *ᵥ z = S.N₀ *ᵥ z + ∑ k, (μ k * z (S.col k)) • S.w k := by
  simp only [mix, add_mulVec, sum_mulVec, smul_mulVec, colMat_mulVec, smul_smul]

/-- The frames that the displacement can use at `s`. -/
def frames (s : ℝ) : Set (Matrix (Fin d) (Fin p) ℝ) :=
  {M | ∃ μ : Fin S.n → ℝ, (∀ k, μ k ∈ Icc (0 : ℝ) 1) ∧ (∀ k, S.b k ≤ s → μ k = 1) ∧
    (∀ k, s ≤ S.a k → μ k = 0) ∧ M = S.mix μ}

/-- **The displacement is a frame of `frames s` applied to `z`.** -/
theorem disp_mem (hab : ∀ k, S.a k < S.b k) (s : ℝ) {z : Fin p → ℝ}
    (hz : ∀ i, |z i| ≤ 1) : ∃ M ∈ S.frames s, S.disp s z = M *ᵥ z := by
  classical
  have hμ : ∀ k, ∃ μ ∈ Icc (0 : ℝ) 1, (S.b k ≤ s → μ = 1) ∧ (s ≤ S.a k → μ = 0) ∧
      clampS (S.ramp k s) (z (S.col k)) = μ * z (S.col k) := by
    intro k
    by_cases hb : S.b k ≤ s
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ => rfl, fun ha => absurd (ha.trans_lt (hab k))
        (not_lt.2 hb), ?_⟩
      rw [S.ramp_of_ge k (hab k) hb, clampS_of_abs_le (hz _), one_mul]
    by_cases ha : s ≤ S.a k
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd h hb, fun _ => rfl, ?_⟩
      rw [S.ramp_of_le k (hab k) ha, clampS_zero_left, zero_mul]
    obtain ⟨μ, hμ, h⟩ := exists_clampS_eq_mul (x := z (S.col k)) (S.ramp_nonneg k s)
    exact ⟨μ, hμ, fun h' => absurd h' hb, fun h' => absurd h' ha, h⟩
  choose μ hμ hb ha heq using hμ
  refine ⟨S.mix μ, ⟨μ, hμ, hb, ha, rfl⟩, ?_⟩
  rw [mix_mulVec, disp]
  simp only [heq]

theorem disp_add {s : ℝ} {z z' : Fin p → ℝ} (h : ∀ i, z i = 0 ∨ z' i = 0) :
    S.disp s (z + z') = S.disp s z + S.disp s z' := by
  simp only [disp, mulVec_add, Pi.add_apply, clampS_add_of_or (S.ramp_nonneg _ _) (h _),
    add_smul, Finset.sum_add_distrib]
  abel

theorem disp_of_le (hab : ∀ k, S.a k < S.b k) {s : ℝ} (hs : ∀ k, s ≤ S.a k) (z : Fin p → ℝ) :
    S.disp s z = S.N₀ *ᵥ z := by
  simp [disp, S.ramp_of_le _ (hab _) (hs _), clampS_zero_left]

/-- The final frame. -/
def Nend : Matrix (Fin d) (Fin p) ℝ := S.mix fun _ => 1

theorem disp_of_ge (hab : ∀ k, S.a k < S.b k) {s : ℝ} (hs : ∀ k, S.b k ≤ s) {z : Fin p → ℝ}
    (hz : ∀ i, |z i| ≤ 1) : S.disp s z = S.Nend *ᵥ z := by
  simp [disp, Nend, mix_mulVec, S.ramp_of_ge _ (hab _) (hs _), clampS_of_abs_le (hz _)]

theorem isPL : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p → ℝ) => S.disp x.1 x.2) univ := by
  have hs : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p → ℝ) => x.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)).toContinuousAffineMap univ
  have hz : ∀ i, TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p → ℝ) => x.2 i) univ :=
    fun i => TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))).toContinuousAffineMap univ
  have hN : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p → ℝ) => S.N₀ *ᵥ x.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin S.N₀)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))).toContinuousAffineMap univ
  have hramp : ∀ k, TauCeti.IsPiecewiseAffineOn
      (fun x : ℝ × (Fin p → ℝ) => S.ramp k x.1) univ := by
    intro k
    have h1 : TauCeti.IsPiecewiseAffineOn
        (fun x : ℝ × (Fin p → ℝ) => (x.1 - S.a k) / (S.b k - S.a k)) univ := by
      have := (hs.sub (TauCeti.isPiecewiseAffineOn_const (S.a k) _)).clm_comp
        ((S.b k - S.a k)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      refine this.congr fun x _ => ?_
      simp [div_eq_inv_mul]
    exact (TauCeti.isPiecewiseAffineOn_const 0 _).max
      ((TauCeti.isPiecewiseAffineOn_const 1 _).min h1)
  exact hN.vadd (TauCeti.IsPiecewiseAffineOn.finset_sum _ fun k _ =>
    ((hramp k).clampS (hz (S.col k))).smul_const (S.w k))

/-- A bound for the mixtures, hence for the displacement. -/
theorem exists_bound : ∃ C, 0 ≤ C ∧ ∀ μ : Fin S.n → ℝ, (∀ k, μ k ∈ Icc (0 : ℝ) 1) →
    ∀ z, ‖S.mix μ *ᵥ z‖ ≤ C * ‖z‖ := by
  set A := LinearMap.toContinuousLinearMap (Matrix.mulVecLin S.N₀)
  refine ⟨‖A‖ + ∑ k, ‖S.w k‖, by positivity, fun μ hμ z => ?_⟩
  rw [mix_mulVec, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (A.le_opNorm z) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ k).1]
  calc μ k * |z (S.col k)| ≤ 1 * |z (S.col k)| :=
        mul_le_mul_of_nonneg_right (hμ k).2 (abs_nonneg _)
    _ ≤ ‖z‖ := by rw [one_mul]; exact norm_le_pi_norm z (S.col k)

end Steps

end AdmissiblePrescribable
