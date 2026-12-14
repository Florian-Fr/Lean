module

public import TopComb.PLTop.Whitney.Frame
public import TopComb.PLTop.PLKit.BlockDet
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Auxiliary lemmas for the assembly of C2♭

* `exists_col_zero`: a nonzero vector is the first column of an invertible matrix.
* `det_blk_ne_zero_of_sup`: transverse sheets of complementary dimensions have a nonzero block
  determinant.
* `exists_box_frame`: the box frame `M` (first column `e`) with positive block determinants at
  both ends: `[A_X M R | L_X]` and `[A_Y M | L_Y]` (`R` reflects the first coordinate). This is
  where the opposite 2-intersection signs enter.
* `exists_local_sheet`: for `G` continuous and injective on a compact `K`, points of `G(K)` close
  to `G v₀` come from points of `K` close to `v₀`.
* `exists_mulVec_bound`.
-/

noncomputable section

open Set Matrix Metric

namespace TopComb

/-- A nonzero vector is the first column of an invertible matrix. -/
theorem exists_col_zero {n : ℕ} {e : Fin (n + 1) → ℝ} (he : e ≠ 0) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, M.det ≠ 0 ∧
      ∀ t : ℝ, M *ᵥ (Fin.cons t 0 : Fin (n + 1) → ℝ) = t • e := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact he (funext h)
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (1 : Matrix _ _ ℝ).updateCol j e
  have hA : A.det = e j := by
    rw [← cramer_apply, cramer_one]; rfl
  set σ := Equiv.swap (0 : Fin (n + 1)) j
  refine ⟨A.submatrix id σ, ?_, fun t => ?_⟩
  · rw [det_permute', hA]
    exact mul_ne_zero (by simp [Units.ne_zero]) hj
  · rw [show A.submatrix id σ = A.submatrix id ⇑σ from rfl, submatrix_mulVec_equiv]
    have : (Fin.cons t 0 : Fin (n + 1) → ℝ) ∘ σ.symm = Pi.single j t := by
      ext i
      have hc : (Fin.cons t 0 : Fin (n + 1) → ℝ) = Pi.single 0 t := by
        ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
      rw [hc]
      simp only [Function.comp_apply, Pi.single_apply, σ, Equiv.symm_swap,
        Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rw [this]
    ext r
    simp [A, mulVec_single]

variable {d : ℕ}

/-- Transverse sheets of complementary dimensions: nonzero block determinant. -/
theorem det_blk_ne_zero_of_sup {p q : ℕ} (h : p + q = d) {A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ}
    {B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ} (hAB : LinearMap.range A ⊔ LinearMap.range B = ⊤) :
    (blk h (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  intro v
  have hv : v ∈ LinearMap.range A ⊔ LinearMap.range B := hAB ▸ Submodule.mem_top
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  exact ⟨_, by rw [blk_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]⟩

/-- An invertible change of frame keeps the block determinant nonzero. -/
theorem det_blk_mul_ne_zero {p q : ℕ} (h : p + q = d) {N : Matrix (Fin d) (Fin p) ℝ}
    {L : Matrix (Fin d) (Fin q) ℝ} (hN : (blk h N L).det ≠ 0) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.det ≠ 0) : (blk h (N * P) L).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro v v' hvv'
  rw [← sub_eq_zero] at hvv' ⊢
  rw [← mulVec_sub] at hvv'
  set u := v - v'
  have hu : u = Sum.elim (fun i => u ((blkEquiv h).symm (.inl i)))
      (fun i => u ((blkEquiv h).symm (.inr i))) ∘ blkEquiv h := by
    ext k
    simp only [Function.comp_apply]
    rcases hk : blkEquiv h k with i | i
    · simp only [Sum.elim_inl]; rw [(Equiv.symm_apply_eq _).2 hk.symm]
    · simp only [Sum.elim_inr]; rw [(Equiv.symm_apply_eq _).2 hk.symm]
  rw [hu, blk_mulVec, ← mulVec_mulVec] at hvv'
  obtain ⟨h1, h2⟩ := eq_zero_of_det_blk_ne_zero h hN hvv'
  have hPinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hP))
  have h1' := hPinj (h1.trans (mulVec_zero P).symm)
  rw [hu, h1', h2]
  ext k
  simp only [Function.comp_apply, Pi.zero_apply]
  rcases blkEquiv h k with i | i <;> rfl

theorem pos_of_coe_sign {x : ℝ} (h : ((SignType.sign x : SignType) : ℤ) = 1) : 0 < x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sign_neg hx] at h; norm_num at h
  · rw [hx, sign_zero] at h; norm_num at h
  · exact hx

theorem coe_sign_of_neg {x : ℝ} (h : x < 0) : ((SignType.sign x : SignType) : ℤ) = -1 := by
  rw [sign_neg h]; rfl

/-- The reflection of the first coordinate, as a matrix. -/
def reflM (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (Function.update (1 : Fin n → ℝ) i (-1))

theorem reflM_mulVec {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    reflM n i *ᵥ v = Function.update v i (-v i) := by
  have := reflectCoord_apply i v
  rwa [reflectCoord, Matrix.toLin'_apply] at this

theorem det_reflM {n : ℕ} (i : Fin n) : (reflM n i).det = -1 := by
  rw [reflM, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

theorem toLin'_reflM {n : ℕ} (i : Fin n) : Matrix.toLin' (reflM n i) = reflectCoord i := rfl

/-- **The box frame.** For the two transverse corners with opposite 2-intersection signs and a
nonzero `e`, some invertible `M` with first column `e` has positive block determinants
`[A_X M R | L_X]` and `[A_Y M | L_Y]`, `R` the reflection of the first coordinate. -/
theorem exists_box_frame {p' q : ℕ} (h : p' + 1 + q = d) (hp : 1 ≤ p')
    {AFX AFY : (Fin (p' + 1) → ℝ) →ₗ[ℝ] Fin d → ℝ} {AGX AGY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ}
    (hX : LinearMap.range AFX ⊔ LinearMap.range AGX = ⊤)
    (hY : LinearMap.range AFY ⊔ LinearMap.range AGY = ⊤)
    (hs : sign₂ AFX AGX = -sign₂ AFY AGY) {e : Fin (p' + 1) → ℝ} (he : e ≠ 0) :
    ∃ M : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ, M.det ≠ 0 ∧
      (∀ t : ℝ, M *ᵥ (Fin.cons t 0 : Fin (p' + 1) → ℝ) = t • e) ∧
      0 < (blk h (LinearMap.toMatrix' AFX * M * reflM _ 0) (LinearMap.toMatrix' AGX)).det ∧
      0 < (blk h (LinearMap.toMatrix' AFY * M) (LinearMap.toMatrix' AGY)).det := by
  classical
  obtain ⟨M₀, hM₀, hcol⟩ := exists_col_zero he
  have hX0 := det_blk_ne_zero_of_sup h hX
  have hY0 := det_blk_ne_zero_of_sup h hY
  -- the signs for a frame `M`
  have key : ∀ M : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ,
      ((SignType.sign (blk h (LinearMap.toMatrix' AFX * M * reflM _ 0)
        (LinearMap.toMatrix' AGX)).det : SignType) : ℤ) =
      ((SignType.sign (blk h (LinearMap.toMatrix' AFY * M) (LinearMap.toMatrix' AGY)).det :
        SignType) : ℤ) := by
    intro M
    have e1 := sign₂_pushoff_ends_eq hs (Matrix.toLin' M) 0
    rw [sign₂_eq_sign_det h, sign₂_eq_sign_det h, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, ← toLin'_reflM,
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', ← Matrix.mul_assoc] at e1
    exact e1
  have hne : ∀ M : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ, M.det ≠ 0 →
      (blk h (LinearMap.toMatrix' AFY * M) (LinearMap.toMatrix' AGY)).det ≠ 0 :=
    fun M hM => det_blk_mul_ne_zero h hY0 hM
  -- positivity from the sign at `Y`
  have pos_of : ∀ M : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ, M.det ≠ 0 →
      0 < (blk h (LinearMap.toMatrix' AFY * M) (LinearMap.toMatrix' AGY)).det →
      0 < (blk h (LinearMap.toMatrix' AFX * M * reflM _ 0) (LinearMap.toMatrix' AGX)).det := by
    intro M hM hpos
    refine pos_of_coe_sign ?_
    rw [key M, sign_pos hpos]
    rfl
  have hsY : ∀ M : Matrix (Fin (p' + 1)) (Fin (p' + 1)) ℝ,
      ((SignType.sign (blk h (LinearMap.toMatrix' AFY * M) (LinearMap.toMatrix' AGY)).det :
        SignType) : ℤ) = sign₂ (AFY ∘ₗ Matrix.toLin' M) AGY := fun M => by
    rw [sign₂_eq_sign_det h, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  rcases (hne M₀ hM₀).lt_or_gt with hneg | hpos
  · -- flip the second column
    set i₁ : Fin (p' + 1) := ⟨1, by omega⟩
    set M := M₀ * reflM _ i₁
    have hM : M.det ≠ 0 := by rw [det_mul, det_reflM]; simpa using hM₀
    have hsd : sdet (reflectCoord i₁) = -1 := by
      have := sdet_comp_reflectCoord (LinearMap.id) i₁
      rw [LinearMap.id_comp] at this
      rw [this]
      simp [sdet]
    have hpos : 0 < (blk h (LinearMap.toMatrix' AFY * M) (LinearMap.toMatrix' AGY)).det := by
      refine pos_of_coe_sign ?_
      rw [hsY, show Matrix.toLin' M = Matrix.toLin' M₀ ∘ₗ reflectCoord i₁ by
          rw [Matrix.toLin'_mul]; rfl, ← LinearMap.comp_assoc, sign₂_comp_left, ← hsY,
        coe_sign_of_neg hneg, hsd]
      norm_num
    refine ⟨M, hM, fun t => ?_, pos_of M hM hpos, hpos⟩
    rw [← mulVec_mulVec, reflM_mulVec, ← hcol t]
    congr 1
    refine Function.update_eq_self_iff.2 ?_
    have h1 : i₁ = Fin.succ ⟨0, by omega⟩ := rfl
    rw [h1, Fin.cons_succ]
    simp
  · exact ⟨M₀, hM₀, hcol, pos_of M₀ hM₀ hpos, hpos⟩

/-- A matrix is a bounded operator. -/
theorem exists_mulVec_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖A *ᵥ z‖ ≤ C * ‖z‖ :=
  ⟨‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖, norm_nonneg _, fun z =>
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).le_opNorm z⟩

/-- **Local sheets.** For `G` continuous and injective on a compact `K` and `v₀ ∈ K`, points of
`G(K)` close to `G v₀` come from points of `K` close to `v₀`. -/
theorem exists_local_sheet {E F : Type*} [MetricSpace E] [MetricSpace F] {G : E → F} {K : Set E}
    (hK : IsCompact K) (hG : ContinuousOn G K) (hinj : InjOn G K) {v₀ : E} (hv₀ : v₀ ∈ K)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ η > 0, ∀ v ∈ K, dist (G v) (G v₀) < η → v ∈ ball v₀ ρ := by
  set K' := K \ ball v₀ ρ
  have hK' : IsCompact K' := hK.diff isOpen_ball
  rcases K'.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun v hv _ => ?_⟩
    by_contra hc
    have : v ∈ K' := ⟨hv, hc⟩
    rw [hE] at this
    exact this
  have hcont : ContinuousOn (fun v => dist (G v) (G v₀)) K' :=
    continuous_dist.comp_continuousOn ((hG.mono sdiff_subset).prodMk continuousOn_const)
  obtain ⟨w, hw, hmin⟩ := hK'.exists_isMinOn hne hcont
  have hpos : 0 < dist (G w) (G v₀) := by
    refine dist_pos.2 fun heq => ?_
    have := hinj hw.1 hv₀ heq
    exact hw.2 (this ▸ mem_ball_self hρ)
  refine ⟨_, hpos, fun v hv hlt => ?_⟩
  by_contra hc
  exact absurd (hmin ⟨hv, hc⟩) (not_le.2 hlt)

end TopComb
