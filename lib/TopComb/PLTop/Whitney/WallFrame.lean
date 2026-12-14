module

public import TopComb.PLTop.PLKit.FrameChain
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Frames at a wall (C2♭)

At a wall crossing, `G` has two linear parts `L₁` and `L₂ = L₁ + δ ℓᵀ` (they agree on the wall).
`G` does not fold there: every `L_λ = L₁ + λ δ ℓᵀ`, `λ ∈ [0, 1]`, is injective.

* `exists_frame_det_pos`: an injective `L` has a frame `Q` with `det [Q | L] > 0`.
* `det_blk_mix_pos`: if `det [Q | L₁] > 0` and `det [Q | L₂] > 0` then `det [Q | L_λ] > 0` on
  `[0, 1]` (the determinant is affine in `λ`: matrix determinant lemma).
* `exists_wall_frame`: without folding, some `Q` has `det [Q | L₁] > 0` and `det [Q | L₂] > 0`.
  Start from `Q₀` with `det [Q₀ | L₁] > 0`. Moving column `j` of `Q₀` along `δ` changes both
  determinants at the same rate `Δ_j = det [Q₀ with column j := δ | L₁]`. If some `Δ_j ≠ 0`,
  move far enough. If all `Δ_j = 0`, Cramer's rule puts `δ = L₁ y` in the range of `L₁`, so
  `L₂ = L₁ (1 + y ℓᵀ)` and `det [Q₀ | L₂] = (1 + ℓ ⬝ y) det [Q₀ | L₁]`, with `1 + ℓ ⬝ y > 0`
  because `L_λ` stays injective.
-/

noncomputable section

open Matrix Set

namespace TopComb

variable {p q d : ℕ}

/-- `ℓ` placed on the `L`-columns of `blk`. -/
def lhat (h : p + q = d) (ℓ : Fin q → ℝ) : Fin d → ℝ := fun c => Sum.elim 0 ℓ (blkEquiv h c)

theorem blk_add_vecMulVec (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (δ : Fin d → ℝ) (ℓ : Fin q → ℝ) :
    blk h Q (L + vecMulVec δ ℓ) = blk h Q L + vecMulVec δ (lhat h ℓ) := by
  ext a c
  simp only [blk, submatrix_apply, id_eq, Matrix.add_apply, vecMulVec_apply, lhat]
  rcases (blkEquiv h) c with j | j <;> simp [fromCols, vecMulVec_apply]

/-- For invertible `A`, `det (A + μ u vᵀ)` is `det A (1 + μ c)`. -/
theorem exists_det_add_smul_vecMulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.det ≠ 0) (u v : m → ℝ) :
    ∃ c : ℝ, ∀ μ : ℝ, (A + μ • vecMulVec u v).det = A.det * (1 + μ * c) := by
  refine ⟨(replicateRow (Fin 1) v * A⁻¹ * replicateCol (Fin 1) u) 0 0, fun μ => ?_⟩
  have e : μ • vecMulVec u v = replicateCol (Fin 1) (μ • u) * replicateRow (Fin 1) v := by
    ext a b
    simp [vecMulVec_apply, replicateCol, replicateRow, Matrix.mul_apply, mul_assoc]
  rw [e, det_add_mul _ _ (isUnit_iff_ne_zero.2 hA), det_fin_one]
  congr 1
  simp [Matrix.mul_apply, replicateCol, replicateRow, Finset.mul_sum, mul_comm, mul_left_comm,
    mul_assoc]

/-- Positivity at `λ = 0` and `λ = 1` persists on `[0, 1]`. -/
theorem det_blk_mix_pos (h : p + q = d) {Q : Matrix (Fin d) (Fin p) ℝ}
    {L : Matrix (Fin d) (Fin q) ℝ} {δ : Fin d → ℝ} {ℓ : Fin q → ℝ}
    (h₁ : 0 < (blk h Q L).det) (h₂ : 0 < (blk h Q (L + vecMulVec δ ℓ)).det) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : 0 < (blk h Q (L + l • vecMulVec δ ℓ)).det := by
  obtain ⟨c, hc⟩ := exists_det_add_smul_vecMulVec h₁.ne' δ (lhat h ℓ)
  have e : ∀ μ : ℝ,
      blk h Q (L + μ • vecMulVec δ ℓ) = blk h Q L + μ • vecMulVec δ (lhat h ℓ) := by
    intro μ
    ext a c
    simp only [blk, submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, lhat, smul_eq_mul]
    rcases (blkEquiv h) c with j | j <;> simp [fromCols, vecMulVec_apply]
  have h1 := hc 1
  rw [← e, one_smul] at h1
  rw [h1] at h₂
  rw [e, hc]
  rw [one_mul] at h₂
  have hc1 : 0 < 1 + c := pos_of_mul_pos_right h₂ h₁.le
  have : 0 < 1 + l * c := by
    have e2 : 1 + l * c = (1 - l) + l * (1 + c) := by ring
    rcases eq_or_lt_of_le hl1 with rfl | hlt
    · linarith
    · rw [e2]
      have := mul_nonneg hl0 hc1.le
      linarith
  positivity

theorem blk_mul_right (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ) (L : Matrix (Fin d) (Fin q) ℝ)
    (Z : Matrix (Fin q) (Fin q) ℝ) :
    (blk h Q (L * Z)).det = (blk h Q L).det * Z.det := by
  have : blk h Q (L * Z) = blk h Q L * (fromBlocks 1 0 0 Z).submatrix (blkEquiv h) (blkEquiv h) := by
    rw [blk, blk, submatrix_mul_equiv _ _ _ (blkEquiv h), fromCols_mul_fromBlocks]
    simp
  rw [this, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem vecMulVec_eq_replicate {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    vecMulVec u v = replicateCol (Fin 1) u * replicateRow (Fin 1) v := by
  ext a b
  simp [vecMulVec_apply, replicateCol, replicateRow, Matrix.mul_apply]

theorem det_one_add_vecMulVec {m : Type*} [Fintype m] [DecidableEq m] (u v : m → ℝ) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq_replicate, det_one_add_mul_comm, det_fin_one]
  simp [replicateCol, replicateRow, Matrix.mul_apply, dotProduct, mul_comm]

/-- An injective `L` has a complementary frame of positive orientation. -/
theorem exists_frame_det_pos (h : p + q = d) (hp : 0 < p) {L : Matrix (Fin d) (Fin q) ℝ}
    (hL : Function.Injective L.mulVec) : ∃ Q : Matrix (Fin d) (Fin p) ℝ, 0 < (blk h Q L).det := by
  classical
  set col : Fin q → Fin d → ℝ := fun j a => L a j
  have hcol : LinearIndependent ℝ col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : L *ᵥ g = L *ᵥ 0 := by
      rw [mulVec_zero, ← hg]
      ext a
      simp [col, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    exact congrFun (hL this)
  have hext : ∀ j ≤ p, ∃ f : Fin (q + j) → (Fin d → ℝ), LinearIndependent ℝ f ∧
      ∀ i, f (Fin.castAdd j i) = col i := by
    intro j
    induction j with
    | zero => intro _; exact ⟨col, hcol, fun i => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hf, hf0⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hf (by simp; omega)
      refine ⟨Fin.snoc f z, hz, fun i => ?_⟩
      rw [← hf0 i]
      exact Fin.snoc_castSucc (α := fun _ => Fin d → ℝ) z f (Fin.castAdd j i)
  obtain ⟨f, hf, hf0⟩ := hext p le_rfl
  set Q : Matrix (Fin d) (Fin p) ℝ := Matrix.of fun a i => f (Fin.natAdd q i) a
  have hdet : (blk h Q L).det ≠ 0 := by
    have hinj : Function.Injective (blk h Q L).mulVec := by
      intro x y hxy
      have h0 : blk h Q L *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
      set z := x - y
      have hz : z = Sum.elim (fun i => z ((blkEquiv h).symm (Sum.inl i)))
          (fun i => z ((blkEquiv h).symm (Sum.inr i))) ∘ blkEquiv h := by
        ext c
        simp only [Function.comp_apply]
        rcases hc : (blkEquiv h) c with i | i <;>
        · simp only [Sum.elim_inl, Sum.elim_inr]
          rw [← hc, Equiv.symm_apply_apply]
      rw [hz, blk_mulVec] at h0
      have hsum := (Fintype.linearIndependent_iff.1 hf)
        (Fin.addCases (fun i => z ((blkEquiv h).symm (Sum.inr i)))
          (fun i => z ((blkEquiv h).symm (Sum.inl i)))) (by
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, hf0]
          rw [← h0, add_comm]
          ext a
          simp [Q, col, mulVec, dotProduct, Finset.sum_apply, mul_comm])
      have : z = 0 := by
        ext c
        rcases hc : (blkEquiv h) c with i | i
        · have := hsum (Fin.natAdd q i)
          simp only [Fin.addCases_right] at this
          simpa [← hc] using this
        · have := hsum (Fin.castAdd p i)
          simp only [Fin.addCases_left] at this
          simpa [← hc] using this
      exact sub_eq_zero.1 this
    exact (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1
      (mulVec_injective_iff_isUnit.1 hinj)))
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · set D : Matrix (Fin p) (Fin p) ℝ := diagonal (Function.update 1 (⟨0, hp⟩ : Fin p) (-1))
    refine ⟨Q * D, ?_⟩
    have := det_blk_mul_add h Q L D 0
    rw [Matrix.mul_zero, add_zero] at this
    rw [this, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
    linarith
  · exact ⟨Q, hpos⟩

theorem blk_updateCol (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (j : Fin p) (v : Fin d → ℝ) :
    blk h (Q.updateCol j v) L = (blk h Q L).updateCol ((blkEquiv h).symm (Sum.inl j)) v := by
  ext a c
  by_cases hcj : c = (blkEquiv h).symm (Sum.inl j)
  · subst hcj
    simp [blk]
  · rw [updateCol_ne hcj]
    simp only [blk, submatrix_apply, id_eq]
    rcases hc : (blkEquiv h) c with i | i
    · have hij : i ≠ j := by
        rintro rfl
        exact hcj (by rw [← hc, Equiv.symm_apply_apply])
      simp [updateCol_ne hij]
    · simp

/-- Moving column `j` along `v` changes the block determinant affinely. -/
theorem det_blk_updateCol_add_smul (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (j : Fin p) (v : Fin d → ℝ) (θ : ℝ) :
    (blk h (Q.updateCol j ((fun a => Q a j) + θ • v)) L).det =
      (blk h Q L).det + θ * (blk h (Q.updateCol j v) L).det := by
  have hQ : Q.updateCol j (fun a => Q a j) = Q := by
    ext a b
    by_cases hb : b = j
    · subst hb; simp
    · simp [updateCol_ne hb]
  rw [blk_updateCol, det_updateCol_add, det_updateCol_smul, ← blk_updateCol, ← blk_updateCol,
    hQ]

/-- With `δ` already a column of the frame, adding `δ ℓᵀ` to `L` does not change the block
determinant. -/
theorem det_blk_updateCol_add_vecMulVec (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (j : Fin p) (δ : Fin d → ℝ) (ℓ : Fin q → ℝ) :
    (blk h (Q.updateCol j δ) (L + vecMulVec δ ℓ)).det = (blk h (Q.updateCol j δ) L).det := by
  set B := blk h (Q.updateCol j δ) L
  set c₀ := (blkEquiv h).symm (Sum.inl j)
  have hB : B *ᵥ Pi.single c₀ 1 = δ := by
    ext a
    simp [B, c₀, blk, mulVec_single]
  have e : B + vecMulVec δ (lhat h ℓ) = B * (1 + vecMulVec (Pi.single c₀ 1) (lhat h ℓ)) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext a b
    rw [← hB]
    simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, mul_comm]
  rw [blk_add_vecMulVec, e, det_mul, det_one_add_vecMulVec]
  have : lhat h ℓ ⬝ᵥ Pi.single c₀ 1 = 0 := by
    simp [dotProduct_single, lhat, c₀]
  rw [this, add_zero, mul_one]

/-- **A frame at a wall without folding.** -/
theorem exists_wall_frame (h : p + q = d) (hp : 0 < p) {L : Matrix (Fin d) (Fin q) ℝ}
    {δ : Fin d → ℝ} {ℓ : Fin q → ℝ}
    (hinj : ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective (L + l • vecMulVec δ ℓ).mulVec) :
    ∃ Q : Matrix (Fin d) (Fin p) ℝ, 0 < (blk h Q L).det ∧
      0 < (blk h Q (L + vecMulVec δ ℓ)).det := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_frame_det_pos h hp (by simpa using hinj 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hΔ : ∃ j, (blk h (Q₀.updateCol j δ) L).det ≠ 0
  · obtain ⟨j, hj⟩ := hΔ
    set Δ := (blk h (Q₀.updateCol j δ) L).det
    set D₁ := (blk h Q₀ L).det
    set D₂ := (blk h Q₀ (L + vecMulVec δ ℓ)).det
    set θ : ℝ := (|D₁| + |D₂| + 1) / Δ
    refine ⟨Q₀.updateCol j ((fun a => Q₀ a j) + θ • δ), ?_, ?_⟩
    · rw [det_blk_updateCol_add_smul]
      have : θ * Δ = |D₁| + |D₂| + 1 := div_mul_cancel₀ _ hj
      rw [this]
      linarith [neg_abs_le D₁, abs_nonneg D₂]
    · rw [det_blk_updateCol_add_smul, det_blk_updateCol_add_vecMulVec]
      have : θ * Δ = |D₁| + |D₂| + 1 := div_mul_cancel₀ _ hj
      rw [this]
      linarith [neg_abs_le D₂, abs_nonneg D₁]
  · simp only [not_exists, not_not] at hΔ
    -- Cramer: `δ` is in the range of `L`
    set B := blk h Q₀ L
    have hB : B.det ≠ 0 := hQ₀.ne'
    set x := cramer B δ with hxdef
    have hx : ∀ j, x ((blkEquiv h).symm (Sum.inl j)) = 0 := by
      intro j
      rw [hxdef, cramer_apply, ← blk_updateCol]
      exact hΔ j
    set y : Fin q → ℝ := fun i => (B.det)⁻¹ * x ((blkEquiv h).symm (Sum.inr i))
    have hδ : δ = L *ᵥ y := by
      have hc : B *ᵥ x = B.det • δ := mulVec_cramer B δ
      have hxs : x = Sum.elim (0 : Fin p → ℝ) (fun i => x ((blkEquiv h).symm (Sum.inr i))) ∘ blkEquiv h := by
        ext c
        rcases hc' : (blkEquiv h) c with i | i
        · simp only [Function.comp_apply, hc', Sum.elim_inl, Pi.zero_apply]
          rw [← hx i, ← hc', Equiv.symm_apply_apply]
        · simp only [Function.comp_apply, hc', Sum.elim_inr]
          rw [← hc', Equiv.symm_apply_apply]
      rw [hxs, blk_mulVec, mulVec_zero, zero_add] at hc
      have : δ = (B.det)⁻¹ • (B.det • δ) := by rw [smul_smul, inv_mul_cancel₀ hB, one_smul]
      rw [this, ← hc, ← mulVec_smul]
      rfl
    -- `L_λ = L (1 + λ y ℓᵀ)`
    have hLl : ∀ l : ℝ, L + l • vecMulVec δ ℓ = L * (1 + l • vecMulVec y ℓ) := by
      intro l
      rw [hδ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      congr 2
      ext a b
      simp [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    set c₀ := ℓ ⬝ᵥ y
    have hdetl : ∀ l : ℝ, (1 + l • vecMulVec y ℓ).det = 1 + l * c₀ := by
      intro l
      have : l • vecMulVec y ℓ = vecMulVec (l • y) ℓ := by
        ext a b; simp [vecMulVec_apply, mul_assoc]
      rw [this, det_one_add_vecMulVec, dotProduct_smul, smul_eq_mul]
    have hc₀ : 0 < 1 + c₀ := by
      by_contra hneg
      rw [not_lt] at hneg
      have hc0 : c₀ < 0 := by linarith
      set l : ℝ := -1 / c₀
      have hl0 : 0 ≤ l := div_nonneg_of_nonpos (by norm_num) hc0.le
      have hl1 : l ≤ 1 := by
        rw [div_le_one_of_neg hc0]
        linarith
      have hZ : Function.Injective (1 + l • vecMulVec y ℓ).mulVec := by
        intro w w' hww
        apply hinj l ⟨hl0, hl1⟩
        rw [hLl, ← mulVec_mulVec, ← mulVec_mulVec, hww]
      have hdet := (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1
        (mulVec_injective_iff_isUnit.1 hZ)))
      apply hdet
      rw [hdetl]
      have : l * c₀ = -1 := div_mul_cancel₀ _ hc0.ne
      linarith
    refine ⟨Q₀, hQ₀, ?_⟩
    have := hLl 1
    rw [one_smul] at this
    rw [this, blk_mul_right, hdetl, one_mul]
    positivity

end TopComb
