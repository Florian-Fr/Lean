module

public import TopComb.PLTop.Whitney.ProofAux
public import TopComb.PLTop.PLKit.FrameChain
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# The end frames of the injective Whitney move

The box of `F` (`exists_fbox`, `PLTop/Whitney/FBox.lean`) has the frame `[d₁ | Q]` at `u_X`
(`d₁ = 2 (c - u_X)` for an apex `c` near the midpoint of `[u_X, u_Y]`) and `L [d₁ | Q]` at `u_Y`,
`L` the linear part of the bend (`det L = 1`). For the box to continue the slab of the push-off
along `G` (`exists_pushoff_margin`, `PLTop/Surgery/ChartPush.lean`), the frames
`AFX [d₁ | Q] R` and `AFY L [d₁ | Q]` (`R` the reflection of the first coordinate) must have
positive block determinants against the sheets of `G`. `exists_end_frame` chooses `Q` so that this
holds for all `d₁` near `u_Y - u_X`; the opposite 2-intersection signs enter through
`exists_box_frame` (`PLTop/Whitney/ProofAux.lean`).
-/

noncomputable section

open Set Matrix Metric

namespace TopComb

/-- The square matrix with first column `v`, followed by the columns of `Q`. -/
def consCols {p' : ℕ} (v : Fin (p' + 1) → ℝ) (Q : Matrix (Fin (p' + 1)) (Fin p') ℝ) :
    Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ :=
  Matrix.of fun i j => (Fin.cons (v i) (fun k => Q i k) : Fin (p' + 1) → ℝ) j

theorem consCols_mulVec {p' : ℕ} (v : Fin (p' + 1) → ℝ) (Q : Matrix (Fin (p' + 1)) (Fin p') ℝ)
    (t : ℝ) (y : Fin p' → ℝ) : consCols v Q *ᵥ Fin.cons t y = t • v + Q *ᵥ y := by
  ext i
  simp [consCols, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem continuous_consCols {p' : ℕ} (Q : Matrix (Fin (p' + 1)) (Fin p') ℝ) :
    Continuous fun v : Fin (p' + 1) → ℝ => consCols v Q := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [consCols] using continuous_apply i
  · simpa [consCols] using continuous_const

/-- The block determinant only sees the determinant of a right factor. -/
theorem det_blk_mul_right {p q d : ℕ} (h : p + q = d) (N : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    (blk h (N * X) L).det = (blk h N L).det * X.det := by
  have := det_blk_mul_add h N L X 0
  rwa [Matrix.mul_zero, add_zero] at this

/-- **The end frames.** For transverse corners with opposite 2-intersection signs and `e ≠ 0`,
there is a `(p - 1)`-frame `Q` such that for all `v` near `e` the frame `[v | Q]` is invertible,
`det [AFX [v | Q] R | AGX] > 0`, and `det [AFY L [v | Q] | AGY] > 0` for every `L` with
`det L = 1`. -/
theorem exists_end_frame {p' q d : ℕ} (h : p' + 1 + q = d) (hp : 1 ≤ p')
    {AFX AFY : (Fin (p' + 1) → ℝ) →ₗ[ℝ] Fin d → ℝ} {AGX AGY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ}
    (hX : LinearMap.range AFX ⊔ LinearMap.range AGX = ⊤)
    (hY : LinearMap.range AFY ⊔ LinearMap.range AGY = ⊤)
    (hs : sign₂ AFX AGX = -sign₂ AFY AGY) {e : Fin (p' + 1) → ℝ} (he : e ≠ 0) :
    ∃ Q : Matrix (Fin (p' + 1)) (Fin p') ℝ, ∃ κ > 0, ∀ v, dist v e < κ →
      (consCols v Q).det ≠ 0 ∧
      0 < (blk h (LinearMap.toMatrix' AFX * consCols v Q * reflM _ 0)
        (LinearMap.toMatrix' AGX)).det ∧
      ∀ L : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ, L.det = 1 →
        0 < (blk h (LinearMap.toMatrix' AFY * (L * consCols v Q))
          (LinearMap.toMatrix' AGY)).det := by
  obtain ⟨M, hM, hMe, hP₀, hP₁⟩ := exists_box_frame h hp hX hY hs he
  set Q : Matrix (Fin (p' + 1)) (Fin p') ℝ := fun i k => M i k.succ with hQdef
  have hMQ : consCols e Q = M := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · have := congrFun (hMe 1) i
      simp only [one_smul] at this
      have h0 : consCols e Q i 0 = e i := by simp [consCols]
      rw [h0, ← this]
      simp [mulVec, dotProduct, Fin.sum_univ_succ]
    · simp [consCols, hQdef]
  -- the three quantities are continuous in `v`
  have hc := continuous_consCols Q
  have hf₁ : Continuous fun v => (consCols v Q).det := hc.matrix_det
  have hblk : ∀ {N : (Fin (p' + 1) → ℝ) → Matrix (Fin d) (Fin (p' + 1)) ℝ}
      (L : Matrix (Fin d) (Fin q) ℝ), Continuous N → Continuous fun v => (blk h (N v) L).det := by
    intro N L hN
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [blk, Matrix.submatrix_apply, id]
    generalize blkEquiv h j = x
    cases x with
    | inl k =>
      simp only [Matrix.fromCols, Matrix.of_apply, Sum.elim_inl]
      exact (continuous_apply k).comp ((continuous_apply i).comp hN)
    | inr k => simpa [Matrix.fromCols] using continuous_const
  have hf₂ : Continuous fun v => (blk h (LinearMap.toMatrix' AFX * consCols v Q * reflM _ 0)
      (LinearMap.toMatrix' AGX)).det :=
    hblk _ ((continuous_const.matrix_mul hc).matrix_mul continuous_const)
  have hf₃ : Continuous fun v => (blk h (LinearMap.toMatrix' AFY * consCols v Q)
      (LinearMap.toMatrix' AGY)).det :=
    hblk _ (continuous_const.matrix_mul hc)
  set O : Set (Fin (p' + 1) → ℝ) := {v | (consCols v Q).det ≠ 0} ∩
    {v | 0 < (blk h (LinearMap.toMatrix' AFX * consCols v Q * reflM _ 0)
      (LinearMap.toMatrix' AGX)).det} ∩
    {v | 0 < (blk h (LinearMap.toMatrix' AFY * consCols v Q) (LinearMap.toMatrix' AGY)).det}
    with hOdef
  have hO : IsOpen O :=
    ((isOpen_ne_fun hf₁ continuous_const).inter (isOpen_lt continuous_const hf₂)).inter
      (isOpen_lt continuous_const hf₃)
  have heO : e ∈ O := by
    simp only [hOdef, mem_inter_iff, mem_ofPred_eq, hMQ]
    exact ⟨⟨hM, hP₀⟩, hP₁⟩
  obtain ⟨κ, hκ, hball⟩ := Metric.isOpen_iff.1 hO e heO
  refine ⟨Q, κ, hκ, fun v hv => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball (mem_ball.2 hv)
  refine ⟨h1, h2, fun L hL => ?_⟩
  rw [det_blk_mul_right, Matrix.det_mul, hL, one_mul, ← det_blk_mul_right]
  exact h3

end TopComb
