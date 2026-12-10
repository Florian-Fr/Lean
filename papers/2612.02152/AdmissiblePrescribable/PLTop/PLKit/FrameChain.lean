module

public import AdmissiblePrescribable.PLTop.PLKit.BlockDet
public import AdmissiblePrescribable.PLTop.PLKit.GLChain

@[expose] public section

/-!
# Chains of frames complementary to one sheet (C2♭)

Two frames `Q`, `Q'` with `det [Q | L] > 0` and `det [Q' | L] > 0` are joined by a chain of
frames, consecutive ones differing in one column, all with `det [· | L] > 0` (`exists_chain`).
Write `Q' = Q X + L Y`; then `det [Q' | L] = det [Q | L] det X`. First walk from `Q` to `Q X`
through `Q E₁ ⋯ E_i` (`X = E₁ ⋯ E_m` with one-column factors, `GLChain`), then add the columns
of `L Y` one at a time.
-/

noncomputable section

open Matrix

namespace AdmissiblePrescribable

variable {p q d : ℕ}

/-- `M` and `M'` differ at most in column `j`. -/
def EqOffCol {m n : Type*} (M M' : Matrix m n ℝ) (j : n) : Prop :=
  ∀ a b, b ≠ j → M a b = M' a b

/-- A chain of `r` one-column steps from `M 0` to `M r`, all complementary to `L`. -/
def IsChain (h : p + q = d) (L : Matrix (Fin d) (Fin q) ℝ) (M : ℕ → Matrix (Fin d) (Fin p) ℝ)
    (r : ℕ) : Prop :=
  (∀ i < r, ∃ j, EqOffCol (M i) (M (i + 1)) j) ∧ ∀ i ≤ r, 0 < (blk h (M i) L).det

theorem blk_mul_add (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ) (L : Matrix (Fin d) (Fin q) ℝ)
    (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin q) (Fin p) ℝ) :
    blk h (Q * X + L * Y) L =
      blk h Q L * (fromBlocks X 0 Y 1).submatrix (blkEquiv h) (blkEquiv h) := by
  rw [blk, blk, submatrix_mul_equiv _ _ _ (blkEquiv h), fromCols_mul_fromBlocks]
  simp

theorem det_blk_mul_add (h : p + q = d) (Q : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) (Fin q) ℝ) (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin q) (Fin p) ℝ) :
    (blk h (Q * X + L * Y) L).det = (blk h Q L).det * X.det := by
  rw [blk_mul_add, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- Every frame is `Q X + L Y` when `[Q | L]` is invertible. -/
theorem exists_eq_mul_add (h : p + q = d) {Q : Matrix (Fin d) (Fin p) ℝ}
    {L : Matrix (Fin d) (Fin q) ℝ} (hQ : (blk h Q L).det ≠ 0) (Q' : Matrix (Fin d) (Fin p) ℝ) :
    ∃ (X : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin q) (Fin p) ℝ), Q' = Q * X + L * Y := by
  set A := blk h Q L
  have hA : IsUnit A := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ)
  set C : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
    (A⁻¹ * blk h Q' L).submatrix (blkEquiv h).symm ((blkEquiv h).symm ∘ Sum.inl) with hC
  refine ⟨C.toRows₁, C.toRows₂, ?_⟩
  rw [← fromCols_mul_fromRows, fromRows_toRows]
  have hmul : A * (A⁻¹ * blk h Q' L) = blk h Q' L := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA), one_mul]
  have hfc : fromCols Q L = A.submatrix id (blkEquiv h).symm := by
    ext a c; simp [A, blk]
  rw [hfc, hC, submatrix_mul_equiv, hmul]
  ext a j
  simp [blk]

theorem eqOffCol_mul_oneCol {m : Type*} {A : Matrix m (Fin p) ℝ} {E : Matrix (Fin p) (Fin p) ℝ}
    {j : Fin p} (hE : ∀ a b, b ≠ j → E a b = (1 : Matrix (Fin p) (Fin p) ℝ) a b) :
    EqOffCol A (A * E) j := by
  intro a b hb
  simp [Matrix.mul_apply, hE _ b hb, Matrix.one_apply]

/-- `Y` with the columns `≥ i` set to zero. -/
def colTrunc {m : Type*} (Y : Matrix m (Fin p) ℝ) (i : ℕ) : Matrix m (Fin p) ℝ :=
  Matrix.of fun a b => if b.val < i then Y a b else 0

theorem eqOffCol_colTrunc {m : Type*} [Fintype m] (Z : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin d) m ℝ) (Y : Matrix m (Fin p) ℝ) {i : ℕ} (hi : i < p) :
    EqOffCol (Z + L * colTrunc Y i) (Z + L * colTrunc Y (i + 1)) ⟨i, hi⟩ := by
  intro a b hb
  have : ∀ c, colTrunc Y i c b = colTrunc Y (i + 1) c b := by
    intro c
    have hb' : b.val ≠ i := fun h => hb (Fin.ext h)
    simp only [colTrunc, of_apply]
    by_cases h1 : b.val < i
    · simp [h1, show b.val < i + 1 by omega]
    · simp [h1, show ¬ b.val < i + 1 by omega]
  simp [Matrix.mul_apply, this]

theorem det_blk_mul_pos (h : p + q = d) {Q : Matrix (Fin d) (Fin p) ℝ}
    {L : Matrix (Fin d) (Fin q) ℝ} (hQ : 0 < (blk h Q L).det) {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : 0 < P.det) : 0 < (blk h (Q * P) L).det := by
  have := det_blk_mul_add h Q L P 0
  rw [Matrix.mul_zero, add_zero] at this
  rw [this]
  positivity

/-- **Frames complementary to one sheet are joined by one-column chains.** -/
theorem exists_frameChain (h : p + q = d) {L : Matrix (Fin d) (Fin q) ℝ}
    {Q Q' : Matrix (Fin d) (Fin p) ℝ} (hQ : 0 < (blk h Q L).det) (hQ' : 0 < (blk h Q' L).det) :
    ∃ r M, M 0 = Q ∧ M r = Q' ∧ IsChain h L M r := by
  classical
  obtain ⟨X, Y, rfl⟩ := exists_eq_mul_add h hQ.ne' Q'
  have hX : 0 < X.det := by
    rw [det_blk_mul_add] at hQ'
    exact pos_of_mul_pos_right hQ' hQ.le
  obtain ⟨Es, hEs, hprod⟩ := GLChain.exists_list_oneCol_of_det_pos hX
  set m := Es.length
  let P : ℕ → Matrix (Fin p) (Fin p) ℝ := fun i => (Es.take i).prod
  let M : ℕ → Matrix (Fin d) (Fin p) ℝ := fun i =>
    if i ≤ m then Q * P i else Q * X + L * colTrunc Y (i - m)
  have hlist : ∀ l : List (Matrix (Fin p) (Fin p) ℝ), (∀ E ∈ l, E ∈ GLChain.OneCol) →
      0 < l.prod.det := by
    intro l
    induction l with
    | nil => simp
    | cons E l ih =>
      intro hl
      rw [List.prod_cons, det_mul]
      exact mul_pos (GLChain.det_pos_of_mem_oneCol (hl E List.mem_cons_self))
        (ih fun E' hE' => hl E' (List.mem_cons_of_mem _ hE'))
  have hPdet : ∀ i, 0 < (P i).det := fun i =>
    hlist _ fun E hE => hEs E (List.mem_of_mem_take hE)
  have hPm : P m = X := by simp [P, m, hprod]
  have hY0 : colTrunc Y 0 = 0 := by ext a b; simp [colTrunc]
  have hYp : colTrunc Y p = Y := by ext a b; simp [colTrunc]
  have hMm : M m = Q * X + L * colTrunc Y (m - m) := by
    simp [M, hPm, hY0]
  refine ⟨m + p, M, by simp [M, P], ?_, ?_, ?_⟩
  · rw [← hYp]
    by_cases hp : p = 0
    · have e : m + p = m := by omega
      rw [e, hMm]
      congr 3
      omega
    · simp only [M, show ¬ m + p ≤ m by omega, ite_false, Nat.add_sub_cancel_left]
  · intro i hi
    by_cases him : i < m
    · obtain ⟨j, hj, -⟩ := hEs (Es[i]) (List.getElem_mem him)
      refine ⟨j, ?_⟩
      have e1 : M i = Q * P i := by simp [M, him.le]
      have e2 : M (i + 1) = Q * P i * Es[i] := by
        simp only [M, show i + 1 ≤ m by omega, ite_true, P]
        rw [List.take_succ_eq_append_getElem him, List.prod_append, List.prod_singleton,
          Matrix.mul_assoc]
      rw [e1, e2]
      exact eqOffCol_mul_oneCol hj
    · have hk : i - m < p := by omega
      refine ⟨⟨i - m, hk⟩, ?_⟩
      have e1 : M i = Q * X + L * colTrunc Y (i - m) := by
        rcases eq_or_lt_of_le (not_lt.1 him) with heq | hlt
        · rw [← heq]; exact hMm
        · simp [M, show ¬ i ≤ m by omega]
      have e2 : M (i + 1) = Q * X + L * colTrunc Y (i - m + 1) := by
        simp only [M, show ¬ i + 1 ≤ m by omega, ite_false]
        congr 3
        omega
      rw [e1, e2]
      exact eqOffCol_colTrunc _ _ _ hk
  · intro i _
    simp only [M]
    split_ifs
    · exact det_blk_mul_pos h hQ (hPdet i)
    · rw [det_blk_mul_add]
      positivity

end AdmissiblePrescribable
