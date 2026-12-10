module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Positive-determinant matrices as products of one-column matrices (C2♭)

A *one-column* matrix agrees with `1` off one column `j` and has a positive entry at `(j, j)`.
Right multiplication by it changes one column of a frame, so along the straight segment between
the two frames the determinant is affine in the parameter; if it is positive at both ends, it is
positive throughout. This is what simplexwise-affine interpolation of frames needs: the push-off
frames of the Whitney move change one column at a time.

Main result: `mem_closure_oneCol_of_det_pos`: every real square matrix with positive determinant
is a product of one-column matrices. The proof uses Mathlib's transvection decomposition
`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`; a diagonal matrix with an even
number of negative entries is handled by `-1` on two coordinates, the square of a rotation by a
right angle, a product of three transvections.
-/

noncomputable section

open Matrix

namespace AdmissiblePrescribable

namespace GLChain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One-column matrices: equal to `1` off column `j`, with a positive entry at `(j, j)`. -/
def OneCol : Set (Matrix n n ℝ) :=
  {E | ∃ j, (∀ a b, b ≠ j → E a b = (1 : Matrix n n ℝ) a b) ∧ 0 < E j j}

/-- The products of one-column matrices. -/
abbrev OneColMonoid : Submonoid (Matrix n n ℝ) := Submonoid.closure OneCol

omit [Fintype n] in
theorem transvection_mem_oneCol {i j : n} (hij : i ≠ j) (c : ℝ) :
    transvection i j c ∈ (OneCol : Set (Matrix n n ℝ)) := by
  refine ⟨j, fun a b hb => ?_, ?_⟩
  · simp [transvection, hb.symm]
  · simp [transvection, hij]

theorem transvection_mem {i j : n} (hij : i ≠ j) (c : ℝ) :
    transvection i j c ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) :=
  Submonoid.subset_closure (transvection_mem_oneCol hij c)

theorem transvectionStruct_mem (t : TransvectionStruct n ℝ) :
    t.toMatrix ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) :=
  transvection_mem t.hij t.c

theorem list_prod_mem (L : List (TransvectionStruct n ℝ)) :
    (L.map TransvectionStruct.toMatrix).prod ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  refine Submonoid.list_prod_mem _ ?_
  intro M hM
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hM
  exact transvectionStruct_mem t

/-- A positive scaling of one coordinate. -/
theorem diagonal_update_mem (i : n) {c : ℝ} (hc : 0 < c) :
    diagonal (Function.update (1 : n → ℝ) i c) ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  refine Submonoid.subset_closure ⟨i, fun a b hb => ?_, ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp [hb]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
  · simpa using hc

/-- A diagonal matrix with positive entries. -/
theorem diagonal_mem_of_pos {D : n → ℝ} (hD : ∀ i, 0 < D i) :
    diagonal D ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  classical
  -- `diagonal D = ∏ᵢ diagonal (update 1 i (D i))`
  have key : ∀ s : Finset n, diagonal (fun k => if k ∈ s then D k else 1) ∈
      (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h : diagonal (fun k => if k ∈ insert i s then D k else 1) =
          diagonal (Function.update (1 : n → ℝ) i (D i)) *
            diagonal (fun k => if k ∈ s then D k else 1) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext k
        by_cases hk : k = i
        · subst hk
          simp [hi]
        · simp [hk]
      rw [h]
      exact Submonoid.mul_mem _ (diagonal_update_mem i (hD i)) ih
  simpa using key Finset.univ

/-- The sign pattern `-1` on `s`, `1` off `s`. -/
def signDiag (s : Finset n) : Matrix n n ℝ :=
  diagonal fun k => if k ∈ s then -1 else 1

omit [DecidableEq n] in
/-- A transvection acting on a vector. -/
theorem transvection_mulVec [DecidableEq n] (i j : n) (c : ℝ) (v : n → ℝ) :
    transvection i j c *ᵥ v = v + Pi.single i (c * v j) := by
  rw [transvection, add_mulVec, one_mulVec, single_mulVec]
  rfl

/-- `-1` on two coordinates is a product of transvections: the square of a rotation by a right
angle, `R = T_{ij}(-1) T_{ji}(1) T_{ij}(-1)`. -/
theorem signDiag_pair_mem {i j : n} (hij : i ≠ j) :
    signDiag {i, j} ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  have hR : signDiag {i, j} =
      (transvection i j (-1) * transvection j i 1 * transvection i j (-1)) *
        (transvection i j (-1) * transvection j i 1 * transvection i j (-1)) := by
    rw [ext_iff_mulVec]
    intro v
    simp only [← mulVec_mulVec, transvection_mulVec]
    ext a
    by_cases ha : a = i
    · subst ha
      simp [signDiag, hij, mulVec_diagonal]
    · by_cases hb : a = j
      · subst hb
        simp [signDiag, hij, ha, mulVec_diagonal]
      · simp [signDiag, ha, hb, mulVec_diagonal]
  rw [hR]
  have hT := fun (a b : n) (h : a ≠ b) (c : ℝ) => transvection_mem (n := n) h c
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (hT _ _ hij _) (hT _ _ hij.symm _))
      (hT _ _ hij _))
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (hT _ _ hij _) (hT _ _ hij.symm _))
      (hT _ _ hij _))

/-- A sign pattern with an even number of `-1`s is a product of one-column matrices. -/
theorem signDiag_mem_of_even : ∀ (s : Finset n), Even s.card →
    signDiag s ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [signDiag]
    · -- a second element
      have hcard : 2 ≤ s.card := by
        rcases hs with ⟨k, hk⟩
        have : 0 < s.card := Finset.card_pos.2 ⟨i, hi⟩
        omega
      obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
        by_contra hcon
        simp only [ne_eq, not_exists, not_and, not_not] at hcon
        have : s ⊆ {i} := fun x hx => Finset.mem_singleton.2 (hcon x hx)
        have := Finset.card_le_card this
        simp at this
        omega
      set t := (s.erase i).erase j with ht
      have hts : t ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        · have : i ∈ t := h ▸ hi
          simp [ht] at this
      have htcard : t.card + 2 = s.card := by
        have h1 := Finset.card_erase_of_mem hi
        have h2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hji, hj⟩)
        rw [← ht] at h2
        omega
      have hteven : Even t.card := by
        rcases hs with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      have hsplit : signDiag s = signDiag {i, j} * signDiag t := by
        rw [signDiag, signDiag, signDiag, diagonal_mul_diagonal]
        congr 1
        funext k
        by_cases hki : k = i
        · subst hki
          simp [ht, hi]
        · by_cases hkj : k = j
          · subst hkj
            simp [ht, hj, hki]
          · by_cases hks : k ∈ s <;> simp [ht, hki, hkj, hks]
      rw [hsplit]
      exact Submonoid.mul_mem _ (signDiag_pair_mem hji.symm) (ih t hts hteven)

/-- A diagonal matrix with positive determinant is a product of one-column matrices. -/
theorem diagonal_mem_of_det_pos {D : n → ℝ} (hD : 0 < (diagonal D).det) :
    diagonal D ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  classical
  rw [det_diagonal] at hD
  set s : Finset n := Finset.univ.filter fun k => D k < 0 with hs
  have hne : ∀ k, D k ≠ 0 := fun k h0 => by
    have : ∏ i, D i = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0
    linarith
  -- `D = |D| * sign`
  have hsplit : diagonal D = diagonal (fun k => |D k|) * signDiag s := by
    rw [signDiag, diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : D k < 0
    · simp [hs, hk, abs_of_neg hk]
    · simp [hs, hk, abs_of_nonneg (not_lt.1 hk)]
  -- the number of negative entries is even
  have heven : Even s.card := by
    have hsign : ∏ i, D i = (∏ i, |D i|) * (-1) ^ s.card := by
      have : ∀ i, D i = |D i| * (if i ∈ s then -1 else 1) := fun i => by
        by_cases hk : D i < 0
        · simp [hs, hk, abs_of_neg hk]
        · simp [hs, hk, abs_of_nonneg (not_lt.1 hk)]
      conv_lhs => rw [Finset.prod_congr rfl fun i _ => this i]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have hpos : 0 < ∏ i, |D i| := Finset.prod_pos fun i _ => abs_pos.2 (hne i)
    rcases Nat.even_or_odd s.card with h | h
    · exact h
    · rw [hsign, h.neg_one_pow] at hD
      nlinarith
  rw [hsplit]
  exact Submonoid.mul_mem _ (diagonal_mem_of_pos fun k => abs_pos.2 (hne k))
    (signDiag_mem_of_even s heven)

/-- **Every matrix with positive determinant is a product of one-column matrices.** -/
theorem mem_closure_oneCol_of_det_pos {M : Matrix n n ℝ} (hM : 0 < M.det) :
    M ∈ (OneColMonoid : Submonoid (Matrix n n ℝ)) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hD : 0 < (diagonal D).det := by
    simpa [det_mul, TransvectionStruct.det_toMatrix_prod] using hM
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (list_prod_mem L) (diagonal_mem_of_det_pos hD))
    (list_prod_mem L')

/-- A one-column matrix is `1` with column `j` replaced; its determinant is the entry `(j, j)`. -/
theorem det_of_oneCol {E : Matrix n n ℝ} {j : n}
    (hE : ∀ a b, b ≠ j → E a b = (1 : Matrix n n ℝ) a b) : E.det = E j j := by
  have h : E = (1 : Matrix n n ℝ).updateCol j (fun k => ∑ i, (fun i => E i j) i • (1 : Matrix n n ℝ) k i) := by
    ext a b
    by_cases hb : b = j
    · subst hb
      simp only [updateCol_self, smul_eq_mul]
      rw [Finset.sum_eq_single a (fun x _ hx => by rw [one_apply_ne (Ne.symm hx), mul_zero])
        (fun h => absurd (Finset.mem_univ a) h), one_apply_eq, mul_one]
    · rw [updateCol_ne hb, hE a b hb]
  rw [congrArg det h, det_updateCol_sum, det_one, smul_eq_mul, mul_one]

theorem det_pos_of_mem_oneCol {E : Matrix n n ℝ} (hE : E ∈ (OneCol : Set (Matrix n n ℝ))) :
    0 < E.det := by
  obtain ⟨j, hj, hpos⟩ := hE
  rw [det_of_oneCol hj]
  exact hpos

/-- **Interpolating across a one-column step.** If `det A > 0` and `E` is one-column, then the
straight segment from `A` to `A * E` stays in `det > 0`. -/
theorem det_lineMap_pos {A E : Matrix n n ℝ} (hA : 0 < A.det)
    (hE : E ∈ (OneCol : Set (Matrix n n ℝ))) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < ((1 - t) • A + t • (A * E)).det := by
  obtain ⟨j, hj, hpos⟩ := hE
  have hsplit : (1 - t) • A + t • (A * E) = A * ((1 - t) • (1 : Matrix n n ℝ) + t • E) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hcol : ∀ a b, b ≠ j →
      ((1 - t) • (1 : Matrix n n ℝ) + t • E) a b = (1 : Matrix n n ℝ) a b := by
    intro a b hb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hj a b hb]
    ring
  rw [hsplit, det_mul, det_of_oneCol hcol]
  refine mul_pos hA ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq]
  rcases ht1.lt_or_eq with h | rfl
  · nlinarith
  · simpa using hpos

/-- A matrix with positive determinant is a finite product of one-column matrices. -/
theorem exists_list_oneCol_of_det_pos {M : Matrix n n ℝ} (hM : 0 < M.det) :
    ∃ L : List (Matrix n n ℝ), (∀ E ∈ L, E ∈ (OneCol : Set (Matrix n n ℝ))) ∧ L.prod = M := by
  obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure (mem_closure_oneCol_of_det_pos hM)
  exact ⟨L, hL, rfl⟩

end GLChain

end AdmissiblePrescribable
