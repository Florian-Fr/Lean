module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientThirdIntegral
public import MetricReconstruction.RotationQuotientThirdCore
public import MetricReconstruction.RotationQuotientSpinFiveIntegral

@[expose] public section

/-!
# Third integral homology of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientThirdIntegral.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The integral third homology of compact `Spin(n)` is infinite cyclic for `n ≥ 5`. -/
alias nonempty_spinThirdIntegralHomologyIso :=
  TopComb.CriticalSphere.nonempty_spinThirdIntegralHomologyIso
/-- Transfer to the Spin cover followed by pushforward is multiplication by the
order of the binary simplex group. -/
alias exists_spinTransfer_factorial := TopComb.CriticalSphere.exists_spinTransfer_factorial
/-- The order of the binary simplex group annihilates the torsion in third integral
homology for every sphere dimension at least four. -/
alias factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology :=
  TopComb.CriticalSphere.factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology
/-- For the four-sphere rotation quotient, the order of every integral torsion element in
degree three divides `720`. -/
alias addOrderOf_rotationQuotientFourThirdHomology_dvd :=
  TopComb.CriticalSphere.addOrderOf_rotationQuotientFourThirdHomology_dvd
/-- The fourth integral homology of the four-sphere rotation quotient is killed by
the degree of the Spin cover. -/
alias nsmul720_id_rotationQuotientFourFourthHomology_eq_zero :=
  TopComb.CriticalSphere.nsmul720_id_rotationQuotientFourFourthHomology_eq_zero

end MetricReconstruction
