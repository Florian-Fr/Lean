import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact finite identities for the critical pentagon configuration: the bound `eq:theta` for
the five-cycle (`C5_theta_bound`), and the Gram matrix `G7` of the seven-point configuration
`X^*_4` (positive semidefiniteness, balancing and kernel vectors, facet counts). These are
finite matrix facts used in the proofs; they do not formalize homotopy-theoretic statements. -/

open Matrix BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 2000
namespace SphericalRipsCertificate

noncomputable def adj5 : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 1 else 0

noncomputable def id5 : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if i.val = j.val then 1 else 0

noncomputable def ones5 : Matrix (Fin 5) (Fin 5) ℝ := fun _ _ => 1

noncomputable def thetaDual (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  s • id5 - ones5 + ((5-s)/2) • adj5

theorem thetaDual_symmetric (s : ℝ) : (thetaDual s)ᵀ = thetaDual s := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [thetaDual, adj5, id5, ones5, Matrix.one_apply]

theorem thetaDual_sq (s : ℝ) (hs : s ^ 2 = 5) :
    thetaDual s * thetaDual s = ((5*(s-1))/2) • thetaDual s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [thetaDual, adj5, id5, ones5, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply] <;> nlinarith [hs]

noncomputable def baseB (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  id5 + ((s-1)/2) • adj5

noncomputable def centeredB (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  baseB s - (s/5) • ones5

theorem baseB_rows (s : ℝ) (i : Fin 5) :
    ∑ j : Fin 5, baseB s i j = s := by
  fin_cases i <;> norm_num [baseB, adj5, id5, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

theorem centeredB_symmetric (s : ℝ) : (centeredB s)ᵀ = centeredB s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredB, baseB, adj5, id5, ones5, Matrix.one_apply]

theorem centeredB_sq (s : ℝ) (hs : s ^ 2 = 5) :
    centeredB s * centeredB s = ((5-s)/2) • centeredB s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredB, baseB, adj5, id5, ones5, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply] <;> nlinarith [hs]

noncomputable def adj7 : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => if i.val < 5 ∧ j.val < 5 ∧
    ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) then 1 else 0

noncomputable def id7 : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => if i.val = j.val then 1 else 0

noncomputable def B7 (s : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  id7 + ((s-1)/2) • adj7

noncomputable def ones7 : Matrix (Fin 7) (Fin 7) ℝ := fun _ _ => 1

noncomputable def alpha4 (s : ℝ) : ℝ := (s-1)/4

noncomputable def G7 (s : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  (1+alpha4 s) • B7 s - (alpha4 s) • ones7

noncomputable def balance7 (s : ℝ) (i : Fin 7) : ℝ :=
  if i.val < 5 then s/5 else 1

theorem alpha4_bounds (s : ℝ) (hs : s = Real.sqrt 5) :
    1/4 < alpha4 s ∧ alpha4 s < 1/3 := by
  subst s
  have h : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 5
  unfold alpha4
  constructor <;> nlinarith

theorem alpha4_exact (s : ℝ) (hs : s^2 = 5) :
    alpha4 s * (1+s) = 1 := by
  unfold alpha4
  nlinarith [hs]

theorem balance7_positive (s : ℝ) (hs : 0 < s) (i : Fin 7) :
    0 < balance7 s i := by
  unfold balance7
  split <;> positivity

theorem balance7_sum (s : ℝ) : ∑ i : Fin 7, balance7 s i = 2+s := by
  norm_num [balance7, Fin.sum_univ_succ]
  ring

theorem B7_balance (s : ℝ) (hs : s^2 = 5) (i : Fin 7) :
    (B7 s *ᵥ balance7 s) i = 1 := by
  fin_cases i <;>
    norm_num [B7, adj7, id7, balance7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.one_apply] <;> nlinarith [hs]

theorem G7_balance (s : ℝ) (hs : s^2 = 5) (i : Fin 7) :
    (G7 s *ᵥ balance7 s) i = 0 := by
  fin_cases i <;>
    norm_num [G7, alpha4, B7, adj7, id7, ones7, balance7, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.one_apply] <;> ring_nf <;> nlinarith [hs, congrArg (fun x : ℝ => x * s) hs]


theorem psd_of_symm_sq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : Aᵀ = A) (lam : ℝ)
    (hlam : 0 < lam) (hSq : A * A = lam • A) : A.PosSemidef := by
  have hh := Matrix.posSemidef_conjTranspose_mul_self A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA, hSq] at hh
  have hh' := hh.smul (inv_nonneg.mpr hlam.le)
  rwa [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hh'

theorem thetaDual_psd (s : ℝ) (hs : s = Real.sqrt 5) : (thetaDual s).PosSemidef := by
  subst s
  apply psd_of_symm_sq _ (thetaDual_symmetric _) _ _ (thetaDual_sq _ (Real.sq_sqrt (by norm_num)))
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg 5
  nlinarith

theorem centeredB_psd (s : ℝ) (hs : s = Real.sqrt 5) : (centeredB s).PosSemidef := by
  subst s
  apply psd_of_symm_sq _ (centeredB_symmetric _) _ _ (centeredB_sq _ (Real.sq_sqrt (by norm_num)))
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg 5
  nlinarith

theorem id5_eq_one : id5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [id5, Matrix.one_apply]

theorem trace_thetaDual_mul_nonneg (s : ℝ) (hs : s = Real.sqrt 5)
    (H : Matrix (Fin 5) (Fin 5) ℝ) (hH : H.PosSemidef) :
    0 ≤ (thetaDual s * H).trace := by
  let A := thetaDual s
  let lam : ℝ := 5*(s-1)/2
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hlam : 0 < lam := by
    dsimp [lam]
    have h0 : 0 ≤ s := by rw [hs]; positivity
    nlinarith
  have hh := hH.conjTranspose_mul_mul_same A
  have hn : 0 ≤ (Aᴴ * H * A).trace := by
    exact Finset.sum_nonneg (fun i _ => hh.diag_nonneg)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, show Aᵀ = A from thetaDual_symmetric _] at hn
  rw [Matrix.trace_mul_cycle, show A * A = lam • A from thetaDual_sq s hs2,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hn
  exact nonneg_of_mul_nonneg_right hn hlam

theorem C5_theta_bound (s : ℝ) (hs : s = Real.sqrt 5)
    (H : Matrix (Fin 5) (Fin 5) ℝ) (hH : H.PosSemidef)
    (hz : ∀ i j : Fin 5, (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val → H i j = 0) :
    (ones5 * H).trace ≤ s * H.trace := by
  have hzero : (adj5 * H).trace = 0 := by
    unfold Matrix.trace
    refine Finset.sum_eq_zero (fun i _ => ?_)
    change (adj5 * H) i i = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    unfold adj5
    split
    next h =>
      rw [hz j i (Or.symm h), mul_zero]
    next => exact zero_mul _
  have hn := trace_thetaDual_mul_nonneg s hs H hH
  simp only [thetaDual, id5_eq_one, Matrix.add_mul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, hzero, mul_zero, add_zero] at hn
  linarith


noncomputable def mask5 (i : Fin 7) : ℝ := if i.val < 5 then 1 else 0
noncomputable def rest7 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal (fun i => if i.val < 5 then 0 else 1)
noncomputable def maskOuter : Matrix (Fin 7) (Fin 7) ℝ := Matrix.vecMulVec mask5 mask5
noncomputable def centeredB7 (s : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  B7 s - rest7 - (s/5) • maskOuter

theorem centeredB7_symmetric (s : ℝ) : (centeredB7 s)ᵀ = centeredB7 s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredB7, B7, adj7, id7, rest7, maskOuter, mask5, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply]

theorem centeredB7_sq (s : ℝ) (hs : s^2 = 5) :
    centeredB7 s * centeredB7 s = ((5-s)/2) • centeredB7 s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredB7, B7, adj7, id7, rest7, maskOuter, mask5, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [hs]

theorem B7_psd (s : ℝ) (hs : s = Real.sqrt 5) : (B7 s).PosSemidef := by
  have h0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hc : (centeredB7 s).PosSemidef :=
    psd_of_symm_sq _ (centeredB7_symmetric s) _ (by nlinarith) (centeredB7_sq s hs2)
  have hr : rest7.PosSemidef := by unfold rest7; apply Matrix.PosSemidef.diagonal; intro i; change 0 ≤ (if i.val < 5 then (0:ℝ) else 1); split <;> norm_num
  have hm : maskOuter.PosSemidef := by
    simpa [maskOuter] using Matrix.posSemidef_vecMulVec_self_star mask5
  have hsum := (hc.add hr).add (hm.smul (show 0 ≤ s/5 by positivity))
  convert hsum using 1
  unfold centeredB7
  abel

theorem B7_symmetric (s : ℝ) : (B7 s)ᵀ = B7 s := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B7, adj7, id7]

def onesVec7 : Fin 7 → ℝ := fun _ => 1

theorem ones7_eq_outer : ones7 = Matrix.vecMulVec onesVec7 onesVec7 := by
  ext i j
  simp [ones7, onesVec7, Matrix.vecMulVec_apply]

theorem B7_balance_vec (s : ℝ) (hs : s^2 = 5) :
    B7 s *ᵥ balance7 s = onesVec7 := by
  funext i
  exact B7_balance s hs i

theorem balance_B7_vec (s : ℝ) (hs : s^2 = 5) :
    Matrix.vecMul (balance7 s) (B7 s) = onesVec7 := by
  rw [← Matrix.mulVec_transpose, B7_symmetric]
  exact B7_balance_vec s hs

theorem J7_outer_balance (s : ℝ) :
    ones7 * Matrix.vecMulVec (balance7 s) onesVec7 = (2+s) • ones7 := by
  rw [ones7_eq_outer, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have h : onesVec7 ⬝ᵥ balance7 s = 2+s := by simpa [dotProduct, onesVec7] using balance7_sum s
  rw [h]

noncomputable def proj7 (s : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  1 - (s-2) • Matrix.vecMulVec (balance7 s) onesVec7

theorem proj7_identity (s : ℝ) (hs : s^2 = 5) :
    (proj7 s)ᵀ * B7 s * proj7 s = B7 s - (s-2) • ones7 := by
  have hL : Matrix.vecMulVec onesVec7 (balance7 s) * B7 s = ones7 := by
    rw [Matrix.vecMulVec_mul, balance_B7_vec s hs, ones7_eq_outer]
  have hR : B7 s * Matrix.vecMulVec (balance7 s) onesVec7 = ones7 := by
    rw [Matrix.mul_vecMulVec, B7_balance_vec s hs, ones7_eq_outer]
  unfold proj7
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_vecMulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    hL, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
    hR, Matrix.smul_mul, J7_outer_balance, smul_smul]
  have he : (s-2)*(2+s)=1 := by nlinarith [hs]
  rw [he, one_smul, sub_self, smul_zero, sub_zero]

theorem G7_psd (s : ℝ) (hs : s = Real.sqrt 5) : (G7 s).PosSemidef := by
  have hB := B7_psd s hs
  have hc := hB.conjTranspose_mul_mul_same (proj7 s)
  have hs2 : s^2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, proj7_identity s hs2] at hc
  have h0 : 0 < 1+alpha4 s := by
    have h := (alpha4_bounds s hs).1
    linarith
  have h := hc.smul h0.le
  convert h using 1
  unfold G7
  rw [smul_sub, smul_smul]
  have he : (1+alpha4 s)*(s-2)=alpha4 s := by unfold alpha4; nlinarith [hs2]
  rw [he]


theorem G7_diag (s : ℝ) (i : Fin 7) : G7 s i i = 1 := by
  fin_cases i <;> norm_num [G7, B7, id7, adj7, ones7]

theorem G7_offdiag_bound (s : ℝ) (hs : s = Real.sqrt 5) (i j : Fin 7)
    (hij : i ≠ j) : -alpha4 s ≤ G7 s i j ∧ G7 s i j < 1 := by
  have h0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hbounds := alpha4_bounds s hs
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals (norm_num [G7, alpha4, B7, id7, adj7, ones7]; (try constructor) <;> nlinarith)

/-- One of the five balanced vertices, omitting cycle coordinates 1 and 4. -/
noncomputable def vertexWeight7 (s : ℝ) (i : Fin 7) : ℝ :=
  if i.val = 1 ∨ i.val = 4 then 0
  else if i.val = 2 ∨ i.val = 3 then (7-3*s)/2
  else s-2

theorem vertexWeight7_sum (s : ℝ) : ∑ i : Fin 7, vertexWeight7 s i = 1 := by
  norm_num [vertexWeight7, Fin.sum_univ_succ]
  ring

theorem vertexWeight7_balanced (s : ℝ) (hs : s^2 = 5) (i : Fin 7) :
    (G7 s *ᵥ vertexWeight7 s) i = 0 := by
  fin_cases i <;>
    norm_num [G7, alpha4, B7, id7, adj7, ones7, vertexWeight7,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring_nf <;> nlinarith [hs, congrArg (fun x : ℝ => x*s) hs]

theorem vertexWeight7_nonnegative (s : ℝ) (hs : s = Real.sqrt 5) (i : Fin 7) :
    0 ≤ vertexWeight7 s i := by
  have h0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [vertexWeight7] <;> nlinarith

theorem vertexWeight7_positive_iff (s : ℝ) (hs : s = Real.sqrt 5) (i : Fin 7) :
    0 < vertexWeight7 s i ↔ i.val ≠ 1 ∧ i.val ≠ 4 := by
  have h0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 5 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [vertexWeight7] <;> nlinarith

noncomputable def nullA7 (s : ℝ) (i : Fin 7) : ℝ :=
  if i.val = 0 then 1 else if i.val = 2 then -1
  else if i.val = 3 then (s+1)/2 else if i.val = 4 then -(s+1)/2 else 0

noncomputable def nullB7 (s : ℝ) (i : Fin 7) : ℝ :=
  if i.val = 1 then 1 else if i.val = 2 then -(s+1)/2
  else if i.val = 3 then (s+1)/2 else if i.val = 4 then -1 else 0

theorem G7_nullA (s : ℝ) (hs : s^2 = 5) (i : Fin 7) :
    (G7 s *ᵥ nullA7 s) i = 0 := by
  fin_cases i <;>
    norm_num [G7, alpha4, B7, id7, adj7, ones7, nullA7,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> nlinarith [hs, congrArg (fun x : ℝ => x*s) hs]

theorem G7_nullB (s : ℝ) (hs : s^2 = 5) (i : Fin 7) :
    (G7 s *ᵥ nullB7 s) i = 0 := by
  fin_cases i <;>
    norm_num [G7, alpha4, B7, id7, adj7, ones7, nullB7,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> nlinarith [hs, congrArg (fun x : ℝ => x*s) hs]

/-- Split an inactive row gives a prism, split an active row gives a wedge.
The geometry is in the manuscript; this checks the enumerated facet lengths. -/
def splitInactiveFacetLengths : List Nat := [5,5,4,4,4,4,4]
def splitActiveFacetLengths : List Nat := [5,5,3,3,4,4]

theorem splitInactive_pentagon_count : splitInactiveFacetLengths.count 5 = 2 := by decide
theorem splitActive_pentagon_count : splitActiveFacetLengths.count 5 = 2 := by decide

/-- The possible zero pairs on the five-cycle are the pairs of neighbors of a vertex. -/
def pentagonZeroPair (i j : Fin 5) : Prop :=
  i.val < j.val ∧ ((j.val-i.val)%5 = 2 ∨ (j.val-i.val)%5 = 3)
instance (i j : Fin 5) : Decidable (pentagonZeroPair i j) := by unfold pentagonZeroPair; infer_instance

theorem pentagonZeroPair_count :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => pentagonZeroPair p.1 p.2)).card = 5 := by decide

#print axioms thetaDual_sq
#print axioms thetaDual_psd
#print axioms centeredB_psd
#print axioms C5_theta_bound
#print axioms centeredB_sq
#print axioms G7_balance
#print axioms B7_psd
#print axioms proj7_identity
#print axioms G7_psd
#print axioms G7_diag
#print axioms G7_offdiag_bound
#print axioms vertexWeight7_balanced
#print axioms G7_nullA
#print axioms G7_nullB
#print axioms splitInactive_pentagon_count
#print axioms splitActive_pentagon_count
#print axioms pentagonZeroPair_count

end SphericalRipsCertificate
