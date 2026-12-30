module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientSpinFiveIntegral

@[expose] public section

/-!
# The compact spin group in dimension five

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientSpinFiveIntegral.lean`), where they
are also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The even Clifford algebra of the positive five-dimensional real form is the
quaternion matrix algebra, with reversal carried to conjugate transpose. -/
@[reducible] alias spinFiveEvenQuaternionMatrixEquiv :=
  TopComb.CriticalSphere.spinFiveEvenQuaternionMatrixEquiv
/-- Clifford reversal acts by conjugate transpose in the quaternion matrix model. -/
alias spinFiveEvenQuaternionMatrixEquiv_reverse :=
  TopComb.CriticalSphere.spinFiveEvenQuaternionMatrixEquiv_reverse
/-- Compact `Spin(5)` and the group of two by two quaternionic unitary matrices
are continuously multiplicatively equivalent. -/
@[reducible] alias spinFiveContinuousMulEquivQuaternionUnitary :=
  TopComb.CriticalSphere.spinFiveContinuousMulEquivQuaternionUnitary
/-- Below degree six, the integral homology of compact `Spin(5)` agrees with that
of the unit quaternions. -/
@[reducible] alias spinFiveIntegralHomologyIsoQuaternionSphere :=
  TopComb.CriticalSphere.spinFiveIntegralHomologyIsoQuaternionSphere
/-- The third integral homology of compact `Spin(5)` is a copy of the integers. -/
@[reducible] alias spinFiveThirdIntegralHomologyIso :=
  TopComb.CriticalSphere.spinFiveThirdIntegralHomologyIso
/-- Compact `Spin(5)` has zero fourth integral homology. -/
alias isZero_spinFiveFourthIntegralHomology :=
  TopComb.CriticalSphere.isZero_spinFiveFourthIntegralHomology

end MetricReconstruction
