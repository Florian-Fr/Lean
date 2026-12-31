import RandomThresholds.TopologyNearSurfaceAtlas
import RandomThresholds.RelativeGoodBins
import RandomThresholds.LocalGlobalRelativeEventEntropy
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

def lmSmallCodeBudget (q j H : ℕ) : ℕ :=
  let R := 3*H+j+1
  200000*(R+1+nearSurfaceRoleBound q R)

def lmNearCodeFree (q R : ℕ) : ℕ := 7*(9*q/R)+20

def lmNearCodeBudget (q r R : ℕ) : ℕ :=
  let j := 9*q/R
  let J := j+2
  let H := r+J-2*q
  let R' := 3*(H+J)+j+6
  200000*(R'+1+nearSurfaceRoleBound q R')

theorem lm_budget_general (q x R : ℕ) (hx : 1 ≤ x) (hR : R ≤ 3*x) :
    200000*(R+1+nearSurfaceRoleBound q R) ≤ mergerRoleBudget 3000000 q x := by
  have hsq := Nat.succ_le_succ_sqrt' (x*q)
  have hmul : R*q ≤ 3*(x*q) := by nlinarith
  have hlt : R*q < (3*(Nat.sqrt (x*q)+1))^2 := by nlinarith
  have hs := Nat.sqrt_lt'.mpr hlt
  unfold mergerRoleBudget nearSurfaceRoleBound
  omega

theorem lmSmallCodeBudget_pos (q j H : ℕ) : 1 ≤ lmSmallCodeBudget q j H := by
  unfold lmSmallCodeBudget nearSurfaceRoleBound
  exact Nat.succ_le_of_lt (by positivity)

theorem lmSmallCodeBudget_le (q j H : ℕ) :
    lmSmallCodeBudget q j H ≤ mergerRoleBudget 3000000 q (H+j+1) := by
  unfold lmSmallCodeBudget
  exact lm_budget_general q _ _ (by omega) (by omega)

theorem lmNearCodeBudget_pos (q r R : ℕ) : 1 ≤ lmNearCodeBudget q r R := by
  unfold lmNearCodeBudget nearSurfaceRoleBound
  generalize 9*q/R=j
  exact Nat.succ_le_of_lt (by positivity)

theorem lmNearCodeBudget_le {q r R H : ℕ} (hr : r ≤ 2*q+H) :
    lmNearCodeBudget q r R ≤ mergerRoleBudget 3000000 q (H+lmNearCodeFree q R) := by
  unfold lmNearCodeBudget lmNearCodeFree
  generalize 9*q/R=j
  exact lm_budget_general q _ _ (by omega) (by omega)

theorem nearSurfaceBudget_le_two (q : ℕ) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0<t) :
    nearSurfaceBudget 2 β t q ≤ 2*q := by
  unfold nearSurfaceBudget
  apply Nat.ceil_le.mpr
  push_cast
  nlinarith [mul_nonneg (div_nonneg hβ ht.le) (Nat.cast_nonneg (α:=ℝ) q)]

end RandomThresholds
