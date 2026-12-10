module

public import AdmissiblePrescribable.PLTop.Surgery.ShearBox

@[expose] public section

/-!
# Completing a frame to a positive box frame (C1♭)

The box frames of C1♭ have the shape `[B | R | e]`: the `M`-directions `B` (`k` columns), a free
complement `R` (`r ≥ 1` columns), and the core direction `e`. In box coordinates this is
`blk hn (catC hkr B R) (colOf e)`.

* `exists_compl_det_pos`: if the columns of `B` and `e` are independent, some `R` makes the
  determinant positive.
* `det_negR`, `det_negB`: negating the first column of `R` (resp. of `B`) negates the
  determinant. These are the orientation flips that make the end frames positive
  (`exists_flipped_frames`, `MFrames.lean`).
-/

noncomputable section

open Set Matrix Module

namespace AdmissiblePrescribable

variable {m k r n q : ℕ}

/-- Columns `B`, then `R`. -/
def catC (hkr : k + r = n) (B : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (fromCols B R).submatrix id (blkEquiv hkr)

theorem catC_mulVec (hkr : k + r = n) (B : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin m) (Fin r) ℝ)
    (z : Fin k → ℝ) (w : Fin r → ℝ) :
    catC hkr B R *ᵥ (Sum.elim z w ∘ blkEquiv hkr) = B *ᵥ z + R *ᵥ w := by
  rw [catC, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Every vector of `Fin n → ℝ` is `Sum.elim z w ∘ blkEquiv`. -/
theorem eq_elim_blkEquiv {k r n : ℕ} (hkr : k + r = n) (x : Fin n → ℝ) :
    x = Sum.elim (fun i => x ((blkEquiv hkr).symm (Sum.inl i)))
      (fun i => x ((blkEquiv hkr).symm (Sum.inr i))) ∘ blkEquiv hkr := by
  ext c
  simp only [Function.comp_apply]
  rcases hc : (blkEquiv hkr) c with i | i <;>
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hc, Equiv.symm_apply_apply]

/-- Right multiplication of the first block. -/
theorem det_blk_mul_left (hn : n + 1 = q) (Q : Matrix (Fin q) (Fin n) ℝ) (e : Fin q → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (blk hn (Q * X) (colOf e)).det = (blk hn Q (colOf e)).det * X.det := by
  have := det_blk_mul_add hn Q (colOf e) X 0
  rwa [Matrix.mul_zero, add_zero] at this

/-- Negating one column. -/
def negCol {a : ℕ} (i : Fin a) : Matrix (Fin a) (Fin a) ℝ := diagonal (Function.update 1 i (-1))

theorem det_negCol {a : ℕ} (i : Fin a) : (negCol i).det = -1 := by
  classical
  rw [negCol, det_diagonal, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp

/-- The block lift of `negCol` in the `R` block. -/
theorem catC_negR (hkr : k + r = n) (B : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin m) (Fin r) ℝ)
    (i : Fin r) :
    catC hkr B (R * negCol i) = catC hkr B R * negCol ((blkEquiv hkr).symm (Sum.inr i)) := by
  ext a c
  obtain ⟨c, rfl⟩ := (blkEquiv hkr).symm.surjective c
  simp only [catC, negCol, submatrix_apply, id_eq, Equiv.apply_symm_apply, mul_diagonal]
  rcases c with c | c
  · simp [fromCols]
  · by_cases hc : c = i
    · subst hc; simp [fromCols]
    · simp [fromCols, hc]

theorem catC_negB (hkr : k + r = n) (B : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin m) (Fin r) ℝ)
    (i : Fin k) :
    catC hkr (B * negCol i) R = catC hkr B R * negCol ((blkEquiv hkr).symm (Sum.inl i)) := by
  ext a c
  obtain ⟨c, rfl⟩ := (blkEquiv hkr).symm.surjective c
  simp only [catC, negCol, submatrix_apply, id_eq, Equiv.apply_symm_apply, mul_diagonal]
  rcases c with c | c
  · by_cases hc : c = i
    · subst hc; simp [fromCols]
    · simp [fromCols, hc]
  · simp [fromCols]

theorem det_negR (hkr : k + r = n) (hn : n + 1 = q) (B : Matrix (Fin q) (Fin k) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) (e : Fin q → ℝ) (i : Fin r) :
    (blk hn (catC hkr B (R * negCol i)) (colOf e)).det = -(blk hn (catC hkr B R) (colOf e)).det := by
  rw [catC_negR, det_blk_mul_left, det_negCol, mul_neg_one]

theorem det_negB (hkr : k + r = n) (hn : n + 1 = q) (B : Matrix (Fin q) (Fin k) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) (e : Fin q → ℝ) (i : Fin k) :
    (blk hn (catC hkr (B * negCol i) R) (colOf e)).det = -(blk hn (catC hkr B R) (colOf e)).det := by
  rw [catC_negB, det_blk_mul_left, det_negCol, mul_neg_one]

/-- `blk (catC B R) e` applied to box coordinates. -/
theorem blk_catC_mulVec (hkr : k + r = n) (hn : n + 1 = q) (B : Matrix (Fin q) (Fin k) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) (e : Fin q → ℝ) (z : Fin k → ℝ) (w : Fin r → ℝ) (t : ℝ) :
    blk hn (catC hkr B R) (colOf e) *ᵥ Shear.ι hn t (Sum.elim z w ∘ blkEquiv hkr) =
      B *ᵥ z + R *ᵥ w + t • e := by
  rw [Shear.blk_mulVec_ι, catC_mulVec]

/-- **Completion.** If the columns of `B` and `e` are independent and `r > 0`, some `R` gives a
positive determinant. -/
theorem exists_compl_det_pos (hkr : k + r = n) (hn : n + 1 = q) (hr : 0 < r)
    {B : Matrix (Fin q) (Fin k) ℝ} {e : Fin q → ℝ}
    (hind : ∀ (z : Fin k → ℝ) (c : ℝ), B *ᵥ z + c • e = 0 → z = 0 ∧ c = 0) :
    ∃ R : Matrix (Fin q) (Fin r) ℝ, 0 < (blk hn (catC hkr B R) (colOf e)).det := by
  classical
  -- the columns of `B` and `e`
  set col : Fin (k + 1) → Fin q → ℝ := Fin.snoc (fun j a => B a j) e
  have hcol : LinearIndependent ℝ col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : B *ᵥ (fun j => g (Fin.castSucc j)) + g (Fin.last k) • e = 0 := by
      rw [← hg, Fin.sum_univ_castSucc]
      ext a
      simp [col, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    obtain ⟨h1, h2⟩ := hind _ _ h0
    intro i
    refine Fin.lastCases h2 (fun j => ?_) i
    exact congrFun h1 j
  have hext : ∀ j ≤ r, ∃ f : Fin (k + 1 + j) → (Fin q → ℝ), LinearIndependent ℝ f ∧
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
      exact Fin.snoc_castSucc (α := fun _ => Fin q → ℝ) z f (Fin.castAdd j i)
  obtain ⟨f, hf, hf0⟩ := hext r le_rfl
  set R : Matrix (Fin q) (Fin r) ℝ := Matrix.of fun a i => f (Fin.natAdd (k + 1) i) a
  have hdet : (blk hn (catC hkr B R) (colOf e)).det ≠ 0 := by
    have hinj : Function.Injective (blk hn (catC hkr B R) (colOf e)).mulVec := by
      intro x y hxy
      have h0 : blk hn (catC hkr B R) (colOf e) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
      set v := x - y
      have hv : v = Shear.ι hn (v (Shear.i₀ hn)) (fun i => v ((blkEquiv hn).symm (Sum.inl i))) := by
        ext c
        obtain ⟨c, rfl⟩ := (blkEquiv hn).symm.surjective c
        rcases c with c | c
        · simp [Shear.ι]
        · simp [Shear.ι, Shear.i₀, Fin.fin_one_eq_zero c]
      set u := fun i => v ((blkEquiv hn).symm (Sum.inl i))
      rw [hv, eq_elim_blkEquiv hkr u, blk_catC_mulVec] at h0
      set z := fun i => u ((blkEquiv hkr).symm (Sum.inl i))
      set w := fun i => u ((blkEquiv hkr).symm (Sum.inr i))
      set c := v (Shear.i₀ hn)
      -- the combination of `f`
      have hsum : ∑ i, (Fin.append (Fin.snoc z c) w : Fin (k + 1 + r) → ℝ) i • f i = 0 := by
        rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
        simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last, hf0]
        rw [← h0]
        ext a
        simp [col, R, mulVec, dotProduct, Finset.sum_apply, mul_comm]
        ring
      have hzero := (Fintype.linearIndependent_iff.1 hf) _ hsum
      have hz : z = 0 := funext fun i => by
        simpa using hzero (Fin.castAdd r (Fin.castSucc i))
      have hc : c = 0 := by simpa using hzero (Fin.castAdd r (Fin.last k))
      have hw : w = 0 := funext fun i => by simpa using hzero (Fin.natAdd (k + 1) i)
      have hu : u = 0 := by
        ext i
        obtain ⟨i, rfl⟩ := (blkEquiv hkr).symm.surjective i
        rcases i with j | j
        · exact congrFun hz j
        · exact congrFun hw j
      have : v = 0 := by
        rw [hv]
        ext i
        obtain ⟨i, rfl⟩ := (blkEquiv hn).symm.surjective i
        rcases i with i | i
        · simpa [Shear.ι] using congrFun hu i
        · simpa [Shear.ι, Fin.fin_one_eq_zero i] using hc
      exact sub_eq_zero.1 this
    have hu : IsUnit (blk hn (catC hkr B R) (colOf e)) := mulVec_injective_iff_isUnit.1 hinj
    exact (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 hu))
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · refine ⟨R * negCol ⟨0, hr⟩, ?_⟩
    rw [det_negR]
    linarith
  · exact ⟨R, hpos⟩

end AdmissiblePrescribable
