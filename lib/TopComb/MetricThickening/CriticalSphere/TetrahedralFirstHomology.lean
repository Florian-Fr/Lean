module

public import TopComb.MetricThickening.CriticalSphere.TetrahedralAbelianization
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# The first homology of the binary tetrahedral spherical space form

The unit quaternions are simply connected, so the quotient of `SU(2)` by the binary
tetrahedral subgroup has that subgroup as its fundamental group. Its first integral
homology is `ℤ/3` by the degree-one Hurewicz theorem.

For `n = 2` this space form is the rotation quotient in Theorem 5.4 of M. Adamaszek, H. Adams, F.
Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open CategoryTheory Quaternion TauCeti TauCeti.SU2

namespace TopComb.CriticalSphere

/-- The spherical space form of the binary tetrahedral group. -/
abbrev BinaryTetrahedralSpace := SU2 ⧸ binaryTetrahedralSubgroup

/-- The special unitary group of degree two is simply connected. -/
theorem simplyConnectedSpace_specialUnitaryGroup_two : SimplyConnectedSpace SU2 :=
  unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The fundamental group of the binary tetrahedral spherical space form. -/
def binaryTetrahedralFundamentalGroupMulEquiv (x : BinaryTetrahedralSpace) :
    FundamentalGroup BinaryTetrahedralSpace x ≃* binaryTetrahedralSubgroup := by
  letI := simplyConnectedSpace_specialUnitaryGroup_two
  letI : Finite ↥(binaryTetrahedralSubgroup : Set SU2) :=
    inferInstanceAs (Finite binaryTetrahedralSubgroup)
  have hdiscrete : IsDiscrete (binaryTetrahedralSubgroup : Set SU2) :=
    (Set.toFinite _).isDiscrete
  let h := binaryTetrahedralSubgroup.isQuotientCoveringMap hdiscrete
  exact (h.fundamentalGroupEquiv ⟨x.out, x.out_eq⟩).trans
    binaryTetrahedralSubgroup.mulEquivOpMop.symm

/-- First integral singular homology of the binary tetrahedral spherical space form. -/
def binaryTetrahedralFirstHomologyAddEquiv :
    ((singularChains ℤ).obj (TopCat.of BinaryTetrahedralSpace)).homology 1 ≃+ ZMod 3 := by
  letI := simplyConnectedSpace_specialUnitaryGroup_two
  have : PathConnectedSpace BinaryTetrahedralSpace :=
    inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel binaryTetrahedralSubgroup)))
  let x : BinaryTetrahedralSpace := QuotientGroup.mk (1 : SU2)
  exact (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of BinaryTetrahedralSpace) x).symm.trans
    (AddEquiv.toMultiplicativeRight.symm
      ((binaryTetrahedralFundamentalGroupMulEquiv x).abelianizationCongr.trans
        binaryTetrahedralAbelianizationMulEquiv))

end TopComb.CriticalSphere
