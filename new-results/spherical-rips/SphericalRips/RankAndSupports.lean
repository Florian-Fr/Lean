import SphericalRips.FiniteCertificate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! Exact rank of the Gram matrix `G7` of the seven-point configuration `X^*_4`, and the five
supports of the vertices of its balancing polytope. This is linear algebra for `d = 4`; it does
not formalize homotopy-theoretic statements. -/
open Matrix BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
namespace SphericalRipsCertificate

noncomputable def ker7 (s : ℝ) : Matrix (Fin 7) (Fin 3) ℝ :=
  fun i j => if j.val = 0 then balance7 s i else if j.val = 1 then nullA7 s i else nullB7 s i

theorem G7_ker7 (s : ℝ) (hs : s^2 = 5) : G7 s * ker7 s = 0 := by
  ext i j
  fin_cases j
  · simpa [ker7, Matrix.mul_apply, Matrix.mulVec, dotProduct] using G7_balance s hs i
  · simpa [ker7, Matrix.mul_apply, Matrix.mulVec, dotProduct] using G7_nullA s hs i
  · simpa [ker7, Matrix.mul_apply, Matrix.mulVec, dotProduct] using G7_nullB s hs i

def kerRows : Fin 3 → Fin 7 := fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 5

theorem ker7_minor_det (s : ℝ) :
    ((ker7 s).submatrix kerRows id).det = 1 := by
  norm_num [Matrix.det_fin_three, kerRows, ker7, balance7, nullA7, nullB7,
    Matrix.submatrix_apply]

theorem ker7_rank (s : ℝ) : (ker7 s).rank = 3 := by
  have hne : ((ker7 s).submatrix kerRows id).det ≠ 0 := by rw [ker7_minor_det]; norm_num
  have hl := Matrix.rank_submatrix_le (ker7 s) kerRows (id : Fin 3 → Fin 3)
  rw [Matrix.rank_of_det_ne_zero hne] at hl
  have hu := Matrix.rank_le_card_width (ker7 s)
  norm_num at hl hu
  omega

def gramRows : Fin 4 → Fin 7 := fun i =>
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 5

theorem G7_rank_upper (s : ℝ) (hs : s^2 = 5) : (G7 s).rank ≤ 4 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero (G7_ker7 s hs)
  rw [ker7_rank] at h
  norm_num at h
  omega

theorem G7_minor_det (s : ℝ) (hs : s^2 = 5) :
    ((G7 s).submatrix gramRows gramRows).det = (3+s)/32 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, gramRows,
    G7, alpha4, B7, id7, adj7, ones7, Fin.succAbove, Fin.castSucc]
  ring_nf
  nlinarith [hs, congrArg (fun x : ℝ => x*s) hs,
    congrArg (fun x : ℝ => x*s^2) hs, congrArg (fun x : ℝ => x*s^3) hs,
    congrArg (fun x : ℝ => x*s^4) hs, congrArg (fun x : ℝ => x*s^5) hs,
    congrArg (fun x : ℝ => x*s^6) hs]

theorem G7_rank (s : ℝ) (hs : s = Real.sqrt 5) : (G7 s).rank = 4 := by
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ s := by rw [hs]; positivity
  have hne : ((G7 s).submatrix gramRows gramRows).det ≠ 0 := by
    rw [G7_minor_det s hs2]
    positivity
  have hl := Matrix.rank_submatrix_le (G7 s) gramRows gramRows
  rw [Matrix.rank_of_det_ne_zero hne] at hl
  have hu := G7_rank_upper s hs2
  norm_num at hl
  omega

def idx5 (i : Fin 5) : Fin 7 := ⟨i.val, by omega⟩

noncomputable def e5 (s : ℝ) : ℝ := (s-1)/2

theorem B7_balanced_rows (s : ℝ) (hs : s = Real.sqrt 5) (p : Fin 7 → ℝ)
    (hSum : ∑ i, p i = 1) (hG : ∀ i, (G7 s *ᵥ p) i = 0) :
    ∀ i, (B7 s *ᵥ p) i = s-2 := by
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hα : 0 < alpha4 s := (lt_trans (by norm_num : (0:ℝ) < 1/4) (alpha4_bounds s hs).1)
  have he : (1+alpha4 s)*(s-2)=alpha4 s := by unfold alpha4; nlinarith [hs2]
  have hn : 1 + alpha4 s ≠ 0 := by positivity
  intro i
  have hi := hG i
  unfold G7 at hi
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hi
  have hJ : (ones7 *ᵥ p) i = 1 := by
    simpa [ones7, Matrix.mulVec, dotProduct] using hSum
  change (1+alpha4 s)*(B7 s *ᵥ p) i - alpha4 s*(ones7 *ᵥ p) i = 0 at hi
  rw [hJ, mul_one] at hi
  apply mul_left_cancel₀ hn
  exact (sub_eq_zero.mp hi).trans he.symm

theorem B7_ring_row (s : ℝ) (p : Fin 7 → ℝ) (i : Fin 5) :
    (B7 s *ᵥ p) (idx5 i) = p (idx5 i) + e5 s *
      (p (idx5 (i+1)) + p (idx5 (i+4))) := by
  fin_cases i <;>
    norm_num [B7, id7, adj7, e5, idx5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem B7_apex_row (s : ℝ) (p : Fin 7 → ℝ) (i : Fin 7) (hi : 5 ≤ i.val) :
    (B7 s *ᵥ p) i = p i := by
  fin_cases i <;> norm_num at hi
  all_goals norm_num [B7, id7, adj7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem apex_mandatory (s : ℝ) (hs : s = Real.sqrt 5) (p : Fin 7 → ℝ)
    (hSum : ∑ i, p i = 1) (hG : ∀ i, (G7 s *ᵥ p) i = 0)
    (i : Fin 7) (hi : 5 ≤ i.val) : p i = s-2 := by
  have h := B7_balanced_rows s hs p hSum hG i
  rwa [B7_apex_row s p i hi] at h

theorem adjacent_zero_impossible (s : ℝ) (hs : s = Real.sqrt 5) (p : Fin 7 → ℝ)
    (hSum : ∑ i, p i = 1) (hG : ∀ i, (G7 s *ᵥ p) i = 0)
    (hPos : ∀ i, 0 ≤ p i) (i : Fin 5) :
    ¬ (p (idx5 i) = 0 ∧ p (idx5 (i+1)) = 0) := by
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hk : 0 < s-2 := by nlinarith
  have heq (j : Fin 5) : p (idx5 j) + e5 s *
      (p (idx5 (j+1)) + p (idx5 (j+4))) = s-2 := by
    rw [← B7_ring_row]
    exact B7_balanced_rows s hs p hSum hG _
  rintro ⟨h0,h1⟩
  have hA := heq i
  have hB := heq (i+1)
  have hC := heq (i+3)
  have hn := hPos (idx5 (i+3))
  fin_cases i <;> norm_num [idx5] at h0 h1 hA hB hC hn ⊢
  all_goals simp [h0,h1] at hA hB
  all_goals linarith

noncomputable def rotWeight (s : ℝ) (k : Fin 5) (i : Fin 7) : ℝ :=
  if i.val < 5 then vertexWeight7 s (⟨(i.val + 5 - k.val) % 5, by omega⟩ : Fin 7)
  else vertexWeight7 s i

theorem rotWeight_sum (s : ℝ) (k : Fin 5) : ∑ i, rotWeight s k i = 1 := by
  fin_cases k <;> norm_num [rotWeight, idx5, vertexWeight7, Fin.sum_univ_succ] <;> ring

theorem rotWeight_balanced (s : ℝ) (hs : s^2 = 5) (k : Fin 5) (i : Fin 7) :
    (G7 s *ᵥ rotWeight s k) i = 0 := by
  fin_cases k <;> fin_cases i <;>
    norm_num [G7, alpha4, B7, adj7, id7, ones7, rotWeight, idx5, vertexWeight7,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring_nf <;>
      nlinarith [hs, congrArg (fun x : ℝ => x*s) hs]

theorem rotWeight_nonnegative (s : ℝ) (hs : s = Real.sqrt 5) (k : Fin 5) (i : Fin 7) :
    0 ≤ rotWeight s k i := by
  unfold rotWeight
  split <;> exact vertexWeight7_nonnegative s hs _

theorem rotWeight_zero_iff (s : ℝ) (hs : s = Real.sqrt 5) (k : Fin 5) (i : Fin 7) :
    rotWeight s k i = 0 ↔ i = idx5 (k+1) ∨ i = idx5 (k+4) := by
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hApos : 0 < s-2 := by nlinarith
  have hBpos : 0 < (7-3*s)/2 := by nlinarith
  have hA := hApos.ne'
  have hB := hBpos.ne'
  fin_cases k <;> fin_cases i <;> norm_num [rotWeight, idx5, vertexWeight7, hA,hB]


/-- The five admissible pairs are the two neighbors of a cycle point. -/
def goodPair7 (i j : Fin 7) : Prop :=
  ∃ k : Fin 5, (i = idx5 (k+1) ∧ j = idx5 (k+4)) ∨
               (j = idx5 (k+1) ∧ i = idx5 (k+4))

theorem pair_cases7 : ∀ i j : Fin 7, i ≠ j →
    5 ≤ i.val ∨ 5 ≤ j.val ∨
    (∃ k : Fin 5, (i = idx5 k ∧ j = idx5 (k+1)) ∨
                  (j = idx5 k ∧ i = idx5 (k+1))) ∨ goodPair7 i j := by
  unfold goodPair7
  decide

/-- Exhaustively characterize which two slots of a balanced law can vanish.
Necessity rules out both apex and adjacent ring omissions; sufficiency uses
the five explicit rotated positive weight vectors. -/
theorem exact_zero_pair7 (s : ℝ) (hs : s = Real.sqrt 5) (i j : Fin 7) (hij : i ≠ j) :
    (∃ p : Fin 7 → ℝ, (∑ k, p k = 1) ∧
      (∀ k, (G7 s *ᵥ p) k = 0) ∧ (∀ k, 0 ≤ p k) ∧
      (∀ k, p k = 0 ↔ k = i ∨ k = j)) ↔ goodPair7 i j := by
  constructor
  · rintro ⟨p,hSum,hG,hPos,hZero⟩
    have hi0 : p i = 0 := (hZero i).2 (Or.inl rfl)
    have hj0 : p j = 0 := (hZero j).2 (Or.inr rfl)
    have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hk : 0 < s-2 := by nlinarith
    rcases pair_cases7 i j hij with hI | hJ | hAdj | hGood
    · have h := apex_mandatory s hs p hSum hG i hI
      rw [hi0] at h
      linarith
    · have h := apex_mandatory s hs p hSum hG j hJ
      rw [hj0] at h
      linarith
    · rcases hAdj with ⟨k,⟨hi,hj⟩ | ⟨hj,hi⟩⟩
      · subst i j
        exact False.elim (adjacent_zero_impossible s hs p hSum hG hPos k ⟨hi0,hj0⟩)
      · subst i j
        exact False.elim (adjacent_zero_impossible s hs p hSum hG hPos k ⟨hj0,hi0⟩)
    · exact hGood
  · rintro ⟨k,⟨hi,hj⟩ | ⟨hj,hi⟩⟩
    · refine ⟨rotWeight s k, rotWeight_sum s k, ?_, rotWeight_nonnegative s hs k, ?_⟩
      · have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
        exact rotWeight_balanced s hs2 k
      · intro l
        rw [rotWeight_zero_iff s hs,hi,hj]
    · refine ⟨rotWeight s k, rotWeight_sum s k, ?_, rotWeight_nonnegative s hs k, ?_⟩
      · have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
        exact rotWeight_balanced s hs2 k
      · intro l
        rw [rotWeight_zero_iff s hs,hi,hj,or_comm]

/-- Positive probabilities realizing an admissible omitted pair are unique. -/
theorem balanced_pair_unique7 (s : ℝ) (hs : s = Real.sqrt 5)
    (p q : Fin 7 → ℝ)
    (hpSum : ∑ i, p i = 1) (hqSum : ∑ i, q i = 1)
    (hpG : ∀ i, (G7 s *ᵥ p) i = 0) (hqG : ∀ i, (G7 s *ᵥ q) i = 0)
    (k : Fin 5)
    (hp1 : p (idx5 (k+1)) = 0) (hp4 : p (idx5 (k+4)) = 0)
    (hq1 : q (idx5 (k+1)) = 0) (hq4 : q (idx5 (k+4)) = 0) : p = q := by
  have hpRow (i : Fin 5) := (B7_ring_row s p i).symm.trans (B7_balanced_rows s hs p hpSum hpG _)
  have hqRow (i : Fin 5) := (B7_ring_row s q i).symm.trans (B7_balanced_rows s hs q hqSum hqG _)
  have h0p := hpRow k
  have h0q := hqRow k
  rw [hp1,hp4,add_zero,mul_zero,add_zero] at h0p
  rw [hq1,hq4,add_zero,mul_zero,add_zero] at h0q
  have he : e5 s ≠ 0 := by
    have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    unfold e5
    have : 0 < (s-1)/2 := by nlinarith
    exact this.ne'
  have hId1 : k+1+4=k := by fin_cases k <;> decide
  have hId2 : k+1+1=k+2 := by fin_cases k <;> decide
  have hId3 : k+4+1=k := by fin_cases k <;> decide
  have hId4 : k+4+4=k+3 := by fin_cases k <;> decide
  have h2p := hpRow (k+1)
  have h2q := hqRow (k+1)
  rw [hId1,hId2,hp1,h0p,zero_add] at h2p
  rw [hId1,hId2,hq1,h0q,zero_add] at h2q
  have h2 := mul_left_cancel₀ he (h2p.trans h2q.symm)
  have hEq2 : p (idx5 (k+2)) = q (idx5 (k+2)) := add_right_cancel h2
  have h3p := hpRow (k+4)
  have h3q := hqRow (k+4)
  rw [hId3,hId4,hp4,h0p,zero_add] at h3p
  rw [hId3,hId4,hq4,h0q,zero_add] at h3q
  have h3 := mul_left_cancel₀ he (h3p.trans h3q.symm)
  have hEq3 : p (idx5 (k+3)) = q (idx5 (k+3)) := add_left_cancel h3
  funext i
  by_cases hi : 5 ≤ i.val
  · rw [apex_mandatory s hs p hpSum hpG i hi,apex_mandatory s hs q hqSum hqG i hi]
  · have hcases : ∀ (k : Fin 5) (i : Fin 7), i.val < 5 →
      i = idx5 k ∨ i = idx5 (k+1) ∨ i = idx5 (k+2) ∨
      i = idx5 (k+3) ∨ i = idx5 (k+4) := by decide
    rcases hcases k i (by omega) with rfl|rfl|rfl|rfl|rfl
    · exact h0p.trans h0q.symm
    · exact hp1.trans hq1.symm
    · exact hEq2
    · exact hEq3
    · exact hp4.trans hq4.symm

#print axioms exact_zero_pair7
#print axioms balanced_pair_unique7
#print axioms G7_rank
#print axioms B7_balanced_rows
#print axioms apex_mandatory
#print axioms adjacent_zero_impossible
#print axioms rotWeight_balanced
#print axioms rotWeight_zero_iff
end SphericalRipsCertificate
