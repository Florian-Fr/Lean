module

public import TopComb.AdaptiveMeasurements.Basic
public import TopComb.Index.RealFiberGenus

@[expose] public section

/-!
# The genus bound for adaptive continuous measurements

A scheme of `n` adaptive continuous measurements distinguishing every antipodal pair on a compact
Hausdorff space forces its genus to be at most `2^n - 1`. At the first measurement, its odd part
accounts for one coordinate. On its zero set the measurement is even; each fiber carries a
scheme of length `n - 1`. The real-fiber genus bound doubles the number of coordinates needed
on the fibers. This is Proposition 4 of M. Ullrich, arXiv:2610.33781.
-/

noncomputable section
open Set Topology

namespace TopComb.AdaptiveMeasurements

open Z2

/-- **Proposition 4, in compact Hausdorff generality.** Distinguishing antipodes with `n` adaptive
continuous measurements forces genus at most `2^n - 1`. No regularity is imposed on the choice
of later measurements as a function of earlier values. -/
theorem genusLE_of_distinguishes {n : ℕ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    (N : AdaptiveMeasurements X n) (hN : N.Distinguishes (fun x => (-1 : ℤˣ) • x)) :
    GenusLE X (2 ^ n - 1) := by
  induction n generalizing X with
  | zero =>
    apply genusLE_zero_iff.mpr
    exact ⟨fun x => hN x rfl⟩
  | succ n ih =>
    let δ : C(X, ℝ) := N.1 - N.1.comp negOne
    have hδ (x : X) : δ ((-1 : ℤˣ) • x) = -δ x := by
      change N.1 ((-1 : ℤˣ) • x) - N.1 ((-1 : ℤˣ) • (-1 : ℤˣ) • x) =
        -(N.1 x - N.1 ((-1 : ℤˣ) • x))
      rw [neg_one_smul_neg_one_smul]; ring
    let Z := oddZeroSet δ hδ
    let : CompactSpace Z := isCompact_iff_compactSpace.mp (isClosed_oddZeroSet δ hδ).isCompact
    let μ : C(Z, ℝ) := N.1.comp ⟨Subtype.val, continuous_subtype_val⟩
    have hμ (x : Z) : μ ((-1 : ℤˣ) • x) = μ x := by
      have hx : N.1 (x : X) - N.1 ((-1 : ℤˣ) • (x : X)) = 0 := x.property
      exact (sub_eq_zero.mp hx).symm
    have hfib (y : ℝ) : GenusLE (evenFiber μ hμ y) (2 ^ n - 1) := by
      let F := evenFiber μ hμ y
      let : CompactSpace F := isCompact_iff_compactSpace.mp (isClosed_evenFiber μ hμ y).isCompact
      let incl : C(F, X) := ⟨fun x => x.val.val, by fun_prop⟩
      apply ih ((N.2 y).comap incl)
      intro x hx
      have h1 : N.1 (incl x) = y := x.property
      have h2 : N.1 ((-1 : ℤˣ) • incl x) = y := ((-1 : ℤˣ) • x).property
      apply hN (incl x)
      apply (eval_succ_eq_iff N _ _).mpr
      refine ⟨h1.trans h2.symm, ?_⟩
      rw [h1]
      simpa only [eval_comap, incl, ContinuousMap.coe_mk, SubMulAction.val_smul] using hx
    have hZ : GenusLE Z (2 * (2 ^ n - 1)) := genusLE_of_real_fibers μ hμ hfib
    have h := genusLE_of_odd_zeroSet δ hδ hZ
    have heq : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by
      have hp : 0 < 2 ^ n := pow_pos (by omega) n
      rw [pow_succ]; omega
    rwa [heq] at h

/-- If the genus is greater than `2^n - 1`, an adaptive scheme has an antipodal coincidence. -/
theorem exists_antipodal_eq_of_not_genusLE {n : ℕ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    (N : AdaptiveMeasurements X n) (h : ¬ GenusLE X (2 ^ n - 1)) :
    ∃ x, N.eval x = N.eval ((-1 : ℤˣ) • x) := by
  by_contra! hn
  exact h (N.genusLE_of_distinguishes hn)

end TopComb.AdaptiveMeasurements
