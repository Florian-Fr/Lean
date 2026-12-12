module

public import Youden.DavidCounting
public import Youden.DavidFixedExact
public import Youden.DavidFixedStirling
public import Youden.DavidSimplexLimit

@[expose] public section

/-! # David's fixed-count asymptotic for Youden's demon

The exact block integral controls the possible choices of `k` observations.
Its overcount comes from configurations covered by smaller blocks. The bound
for blocks of size `k-1` is of lower order even after counting their extensions.
-/

noncomputable section

namespace Youden

open Filter Asymptotics Real
open scoped Topology

/-- The count of unrestricted blocks has David's leading term for every fixed positive size. -/
theorem lowerBlockCount_asymptotic {k : ℕ} (hk : 0 < k) :
    (fun n => lowerBlockCount n k) ~[atTop] (fun n => davidFixedTerm n k) := by
  have lim := (tendsto_simplexKernelExpectation (k : ℝ) (by positivity)).comp
    (tendsto_sub_atTop_nat (1 + k))
  apply (davidFixed_isEquivalent_of_correction hk lim).congr_left
  filter_upwards [eventually_ge_atTop (1 + k)] with n hn
  let d := n - (1 + k)
  have eq : d + 1 + k = n := by
    dsimp [d]
    omega
  have block : lowerBlockCount (d + 1 + k) k =
      davidFixedPrefactor (d + 1 + k) k * simplexKernelExpectation k d := by
    rw [lowerBlockCount, lowerBlockProb_add]
    exact fixedBlock_eq_prefactor_mul_simplex d hk
  change davidFixedPrefactor n k * simplexKernelExpectation (k : ℝ) d = lowerBlockCount n k
  rw [eq] at block
  exact block.symm

private theorem lowerBlockCount_isTheta {k : ℕ} (hk : 0 < k) :
    (fun n => lowerBlockCount n k) =Θ[atTop] (fun n => davidFixedPrefactor n k) := by
  have comparison :=
    ((lowerBlockCount_asymptotic hk).trans (davidFixedPrefactor_isEquivalent hk).symm).isTheta
  apply (isTheta_const_mul_right (exp_ne_zero (-(k : ℝ)))).mp
  simpa only [mul_comm] using comparison

/-- **Theorem 3, equation (4).** As the number of independent samples tends to infinity,
the probability of exactly `k` observations above their mean is asymptotic to David's
explicit square-root expression, for every fixed `k ≥ 1`. -/
theorem david_fixed_asymptotic {k : ℕ} (hk : 0 < k) :
    (fun n => (youden n k).toReal) ~[atTop] (fun n => davidFixedTerm n k) := by
  by_cases one : k = 1
  · subst k
    exact (lowerBlockCount_asymptotic (k := 1) (by decide)).congr_left
      ((eventually_ge_atTop 2).mono fun _ hn => lowerBlockCount_one hn)
  have hk' : 1 < k := by omega
  have bound : ((fun n => (youden n k).toReal) - (fun n => lowerBlockCount n k)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * lowerBlockCount n (k - 1)) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 2] with n hkn hn
    have upper := youden_le_lowerBlockCount (k := k) hn hkn
    have overcount := lowerBlockCount_sub_youden_le hn hk hkn
    have choices : ((n - k + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show n - k + 1 ≤ n by omega)
    have nonneg := lowerBlockCount_nonneg n (k - 1)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr upper), neg_sub,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) nonneg)]
    exact overcount.trans (mul_le_mul_of_nonneg_right choices nonneg)
  have previous := (isTheta_refl (fun n : ℕ => (n : ℝ)) atTop).mul
    (lowerBlockCount_isTheta (k := k - 1) (by omega))
  have small := previous.trans_isLittleO (davidFixedPrefactor_pred_isLittleO hk')
  have eq : (fun n => (youden n k).toReal) ~[atTop] (fun n => lowerBlockCount n k) :=
    (bound.trans_isLittleO small).trans_isTheta (lowerBlockCount_isTheta hk).symm
  exact eq.trans (lowerBlockCount_asymptotic hk)

/-- The ratio formulation used in the statement of David's asymptotic. -/
theorem david_fixed_ratio_tendsto_one {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n => (youden n k).toReal / davidFixedTerm n k) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one _).mp (david_fixed_asymptotic hk)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < davidFixedTerm n k := by
    unfold davidFixedTerm
    positivity
  exact h.ne'

end Youden
