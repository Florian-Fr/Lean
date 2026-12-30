module

public import TopComb.MetricThickening.CriticalSphere.SimplexModuli
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

import TauCeti.Geometry.Lie.Subgroup.Quotient
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

@[expose] public section

/-!
# Finite CW type of the simplex rotation quotient

The matrix rotation group has the compact Lie-group structure obtained from
its closed image in the matrix units. Quotienting by the finite subgroup of
simplex rotations gives a space of finite CW type.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Matrix Set TauCeti TauCeti.Lie TopComb Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TopComb.CriticalSphere

open RegularFrame

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local notation "SOMatrix(" m ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm m 0 : QuadraticForm ℝ (Fin m → ℝ)))

local notation "SOModel(" m ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ)) (SOMatrix(m)))

set_option maxHeartbeats 600000 in
/-- The simplex rotation quotient has the homotopy type of a finite CW complex. -/
theorem finiteCWType_simplexRotationQuotient (n : ℕ) :
    FiniteCWType (SimplexRotationQuotient n) := by
  let : CompactSpace (Rotation n) := compactSpace_rotation n
  let : CompactSpace (SimplexRotationQuotient n) :=
    inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))
  let : T2Space (SimplexRotationQuotient n) := (simplexModuliHomeomorph n).symm.t2Space
  let m := n + 1
  let data : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ)
      (SOMatrix(m)) (SOModel(m)) := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (by
    rw [MonoidHom.coe_range]
    exact QuadraticMap.isClosed_range_specialOrthogonalToGeneralLinear_realCliffordForm m)
  let : ChartedSpace (SOModel(m)) (SOMatrix(m)) := data.chartedSpace
  let : LieGroup 𝓘(ℝ, SOModel(m)) ∞ (SOMatrix(m)) := data.lieGroup
  let Q : QuadraticForm ℝ (Fin m → ℝ) := realCliffordForm m 0
  have hEmb : IsEmbedding (QuadraticMap.specialOrthogonalToGeneralLinear Q) := by
    convert QuadraticMap.isEmbedding_specialOrthogonalToGeneralLinear Q
    exact Matrix.linftyOpTopologicalSpace_eq (Fin m) (Fin m) ℝ
  let f : QuadraticMap.specialOrthogonalGroup Q →ₜ* Matrix.GeneralLinearGroup (Fin m) ℝ :=
    ⟨QuadraticMap.specialOrthogonalToGeneralLinear Q, hEmb.continuous⟩
  let e := (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm m).trans
    (f.equivRangeOfIsEmbedding hEmb)
  let : ChartedSpace (SOModel(m)) (Rotation n) := e.toHomeomorph.pullbackChartedSpace
  let : LieGroup 𝓘(ℝ, SOModel(m)) ∞ (Rotation n) := e.lieGroup_pullbackChartedSpace
  have hclosed : IsClosed (simplexRotationGroup n : Set (Rotation n)) :=
    (Set.finite_range (alternatingRotation n)).isClosed
  let : ChartedSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, SOModel(m)) (simplexRotationGroup n))
      (SimplexRotationQuotient n) :=
    Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, SOModel(m)) hclosed
  let := Subgroup.isManifold_quotientOfIsClosed (I := 𝓘(ℝ, SOModel(m))) hclosed
  exact FiniteCWType.of_isManifold (SimplexRotationQuotient n)
    𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, SOModel(m)) (simplexRotationGroup n))

/-- Singular homology of the simplex rotation quotient with integral coefficients
is finitely generated in every degree. -/
theorem finite_rotationQuotientIntegralHomology (n j : ℕ) :
    Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology j) := by
  let : FiniteCWType (SimplexRotationQuotient n) := finiteCWType_simplexRotationQuotient n
  exact finite_singularHomology_of_finiteCWType (SimplexRotationQuotient n) (ModuleCat.of ℤ ℤ) j

end TopComb.CriticalSphere
