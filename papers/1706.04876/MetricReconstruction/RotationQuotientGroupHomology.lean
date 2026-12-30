module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientGroupHomology
public import MetricReconstruction.RotationQuotientFirstHomology
public import MetricReconstruction.RotationQuotientSecondHomology

@[expose] public section

/-!
# Low-degree integral homology of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientGroupHomology.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Below the connectivity of a quotient cover's total space plus one, its base has the
group homology of the deck group. -/
@[reducible] alias quotientHomologyIsoGroupHomology :=
  TopComb.CriticalSphere.quotientHomologyIsoGroupHomology
/-- Through degree two the homology of the simplex rotation quotient agrees with the group
homology of the opposite binary simplex group, the right deck group of the Spin cover. -/
@[reducible] alias rotationQuotientLowHomologyIsoBinaryGroup :=
  TopComb.CriticalSphere.rotationQuotientLowHomologyIsoBinaryGroup
/-- The second integral homology of the simplex rotation quotient is a finite abelian group. -/
alias finite_rotationQuotientSecondHomology :=
  TopComb.CriticalSphere.finite_rotationQuotientSecondHomology
/-- The order of the binary simplex deck group is the factorial of the vertex count. -/
alias card_binarySimplexGroup := TopComb.CriticalSphere.card_binarySimplexGroup
/-- The index of a subgroup of the binary simplex group with vanishing second integral group
homology annihilates the second integral homology of the rotation quotient. -/
alias index_nsmul_id_rotationQuotientSecondHomology_eq_zero :=
  TopComb.CriticalSphere.index_nsmul_id_rotationQuotientSecondHomology_eq_zero
/-- The index of every prime-order cyclic subgroup of the binary simplex group annihilates
the rotation quotient's second integral homology. Cauchy's theorem supplies such a subgroup
for each prime dividing the group's order. -/
alias div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero :=
  TopComb.CriticalSphere.div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero
/-- The gcd of two natural numbers annihilating a module also annihilates it. -/
alias gcd_nsmul_id_eq_zero := TopComb.CriticalSphere.gcd_nsmul_id_eq_zero
/-- Multiplication by 24 annihilates the second integral homology of the four-sphere
simplex rotation quotient. -/
alias nsmul24_id_rotationQuotientFourSecondHomology_eq_zero :=
  TopComb.CriticalSphere.nsmul24_id_rotationQuotientFourSecondHomology_eq_zero
/-- Multiplication by 24 annihilates the second integral homology of the five-sphere
simplex rotation quotient. -/
alias nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero :=
  TopComb.CriticalSphere.nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero

end MetricReconstruction
