module

public import AdmissiblePrescribable.PLTop.Surgery.FrameCompl
public import AdmissiblePrescribable.PLTop.Whitney.WallFrame
public import AdmissiblePrescribable.PLTop.PLKit.FrameChain

@[expose] public section

/-!
# Frames with a prescribed first column (C1♭ for `q = d − 2`, the push)

The fibre frames of the straight-path push-off have their first column prescribed (the push
direction). A frame is `consCol t W = [t | W]`. Its complementarity to a sheet `L` is that of `W` to
the augmented sheet `consCol t L = [t | L]`, up to a sign fixed by the dimensions
(`det_blk_consCol`). After normalising that sign by a diagonal `D` (`exists_sign_fix`), the frame
lemmas of `PLTop/Whitney/` apply to `W`:
* `exists_wall_frame_col`: a frame `[t | W]` complementary to both pieces of a wall, when the
  augmented interpolations `[t | L₁ + l δ ℓ]` are injective;
* `exists_frameChain_col`: a one-column chain from `[t | W]` to `[t | W']` complementary to `L`,
  with first column `t` throughout.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Push

variable {d : ℕ}

/-- The frame `[t | W]`. -/
def consCol {n : ℕ} (t : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin (n + 1)) ℝ :=
  Matrix.of fun a j => (Fin.cons (t a) (fun i => W a i) : Fin (n + 1) → ℝ) j

@[simp] theorem consCol_zero {n : ℕ} (t : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ) (a : Fin d) :
    consCol t W a 0 = t a := by simp [consCol]

@[simp] theorem consCol_succ {n : ℕ} (t : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ) (a : Fin d)
    (i : Fin n) : consCol t W a i.succ = W a i := by simp [consCol]

theorem consCol_mulVec {n : ℕ} (t : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ) (x : ℝ)
    (z : Fin n → ℝ) : consCol t W *ᵥ (Fin.cons x z : Fin (n + 1) → ℝ) = x • t + W *ᵥ z := by
  ext a
  simp [consCol, mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]

theorem consCol_add_vecMulVec {n : ℕ} (t δ : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (l : ℝ) :
    consCol t (W + l • vecMulVec δ ℓ) = consCol t W + l • vecMulVec δ (Fin.cons 0 ℓ) := by
  ext a j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [consCol, vecMulVec]

theorem eqOffCol_consCol_succ {n : ℕ} {t : Fin d → ℝ} {W W' : Matrix (Fin d) (Fin n) ℝ} {j : Fin n}
    (h : EqOffCol W W' j) : EqOffCol (consCol t W) (consCol t W') j.succ := by
  intro a b hb
  cases b using Fin.cases with
  | zero => simp
  | succ i => simpa using h a i (fun hij => hb (by rw [hij]))

theorem eqOffCol_consCol_zero {n : ℕ} (t t' : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ) :
    EqOffCol (consCol t W) (consCol t' W) 0 := by
  intro a b hb
  cases b using Fin.cases with
  | zero => exact absurd rfl hb
  | succ i => simp

theorem eqOffCol_mul_diagonal {m n : ℕ} {W W' : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (h : EqOffCol W W' j) (v : Fin n → ℝ) : EqOffCol (W * diagonal v) (W' * diagonal v) j := by
  intro a b hb
  simp [mul_diagonal, h a b hb]

/-- Moving the first column of the frame to the front of the sheet. -/
def swapEquiv (n q : ℕ) : Fin (n + 1) ⊕ Fin q ≃ Fin n ⊕ Fin (q + 1) where
  toFun := Sum.elim (Fin.cases (Sum.inr 0) Sum.inl) (fun k => Sum.inr k.succ)
  invFun := Sum.elim (fun i => Sum.inl i.succ) (Fin.cases (Sum.inl 0) Sum.inr)
  left_inv := by
    rintro (j | k)
    · cases j using Fin.cases <;> simp
    · simp
  right_inv := by
    rintro (i | k)
    · simp
    · cases k using Fin.cases <;> simp

/-- `det [t | W | L] = ± det [W | t | L]`, the sign fixed by the dimensions. -/
theorem det_blk_consCol {n q : ℕ} (h : n + 1 + q = d) (h' : n + (q + 1) = d) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ (t : Fin d → ℝ) (W : Matrix (Fin d) (Fin n) ℝ)
      (L : Matrix (Fin d) (Fin q) ℝ),
      (blk h (consCol t W) L).det = σ * (blk h' W (consCol t L)).det := by
  set π : Equiv.Perm (Fin d) := (blkEquiv h).trans ((swapEquiv n q).trans (blkEquiv h').symm)
  refine ⟨((Equiv.Perm.sign π : ℤ) : ℝ), ?_, fun t W L => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  have key : blk h (consCol t W) L = (blk h' W (consCol t L)).submatrix id π := by
    ext a j
    simp only [blk, submatrix_apply, id, π, Equiv.trans_apply, Equiv.apply_symm_apply]
    generalize blkEquiv h j = x
    rcases x with j' | k
    · cases j' using Fin.cases <;> simp [swapEquiv]
    · simp [swapEquiv]
  rw [key, det_permute']

/-- **Sign normalisation**: a diagonal involution `D` with `det [t | W D | L] = det [W | t | L]`. -/
theorem exists_sign_fix {n q : ℕ} (hn : 0 < n) (h : n + 1 + q = d) (h' : n + (q + 1) = d) :
    ∃ v : Fin n → ℝ, diagonal v * diagonal v = 1 ∧ ∀ (t : Fin d → ℝ)
      (W : Matrix (Fin d) (Fin n) ℝ) (L : Matrix (Fin d) (Fin q) ℝ),
      (blk h (consCol t (W * diagonal v)) L).det = (blk h' W (consCol t L)).det := by
  obtain ⟨σ, hσ, hdet⟩ := det_blk_consCol h h'
  rcases hσ with rfl | rfl
  · exact ⟨1, by simp, fun t W L => by
      rw [show (diagonal (1 : Fin n → ℝ)) = 1 from diagonal_one, Matrix.mul_one, hdet, one_mul]⟩
  · refine ⟨Function.update 1 ⟨0, hn⟩ (-1), ?_, fun t W L => ?_⟩
    · rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext j
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    · have e := det_blk_mul_add h' W (consCol t L) (diagonal (Function.update 1 ⟨0, hn⟩ (-1))) 0
      rw [Matrix.mul_zero, add_zero] at e
      have hD : (diagonal (Function.update (1 : Fin n → ℝ) ⟨0, hn⟩ (-1))).det = -1 :=
        det_negCol ⟨0, hn⟩
      rw [hdet, e, hD]
      ring

/-- **A wall frame with prescribed first column.** -/
theorem exists_wall_frame_col {n q : ℕ} (hn : 0 < n) (h : n + 1 + q = d) (h' : n + (q + 1) = d)
    {t δ : Fin d → ℝ} {L : Matrix (Fin d) (Fin q) ℝ} {ℓ : Fin q → ℝ}
    (hinj : ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective (consCol t (L + l • vecMulVec δ ℓ)).mulVec) :
    ∃ W : Matrix (Fin d) (Fin n) ℝ, 0 < (blk h (consCol t W) L).det ∧
      0 < (blk h (consCol t W) (L + vecMulVec δ ℓ)).det := by
  obtain ⟨v, -, hv⟩ := exists_sign_fix hn h h'
  obtain ⟨Q, h1, h2⟩ := exists_wall_frame h' hn (L := consCol t L) (δ := δ)
    (ℓ := Fin.cons 0 ℓ) fun l hl => by rw [← consCol_add_vecMulVec]; exact hinj l hl
  refine ⟨Q * diagonal v, by rw [hv]; exact h1, ?_⟩
  rw [hv, show L + vecMulVec δ ℓ = L + (1 : ℝ) • vecMulVec δ ℓ by rw [one_smul],
    consCol_add_vecMulVec, one_smul]
  exact h2

/-- **A frame chain with fixed first column.** -/
theorem exists_frameChain_col {n q : ℕ} (hn : 0 < n) (h : n + 1 + q = d) (h' : n + (q + 1) = d)
    {t : Fin d → ℝ} {L : Matrix (Fin d) (Fin q) ℝ} {Wa Wb : Matrix (Fin d) (Fin n) ℝ}
    (ha : 0 < (blk h (consCol t Wa) L).det) (hb : 0 < (blk h (consCol t Wb) L).det) :
    ∃ r M, M 0 = consCol t Wa ∧ M r = consCol t Wb ∧ IsChain h L M r ∧
      ∀ i a, M i a 0 = t a := by
  obtain ⟨v, hvv, hv⟩ := exists_sign_fix hn h h'
  have hinv : ∀ W : Matrix (Fin d) (Fin n) ℝ, W * diagonal v * diagonal v = W := fun W => by
    rw [Matrix.mul_assoc, hvv, Matrix.mul_one]
  have ha' : 0 < (blk h' (Wa * diagonal v) (consCol t L)).det := by rw [← hv, hinv]; exact ha
  have hb' : 0 < (blk h' (Wb * diagonal v) (consCol t L)).det := by rw [← hv, hinv]; exact hb
  obtain ⟨r, M', h0, hr, hst, hdet⟩ := exists_frameChain h' ha' hb'
  refine ⟨r, fun i => consCol t (M' i * diagonal v), by simp only [h0, hinv],
    by simp only [hr, hinv],
    ⟨fun i hi => ?_, fun i hi => ?_⟩, fun i a => by simp⟩
  · obtain ⟨j, hj⟩ := hst i hi
    exact ⟨j.succ, eqOffCol_consCol_succ (eqOffCol_mul_diagonal hj v)⟩
  · rw [hv]; exact hdet i hi

end Push

end AdmissiblePrescribable
