module

public import TopComb.Covering.Detection
public import TopComb.Cohomology.Dimension.Local
public import TauCeti.Topology.Constructions.Pi
public import TopComb.Cohomology.Configurations

@[expose] public section

/-!
# Quotients of configuration spaces

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ConfigurationQuotients.lean` (general part).
-/

noncomputable section

namespace TopComb.Geometry

open TauCeti Topology ContinuousMap Postnikov ConnectedCover

/-- Unordered configurations of `n` points in Euclidean `q`-space. -/
abbrev UnorderedEuclidean (q n : ℕ) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Conf q n)

/-- The quotient of the ordered configuration space by the symmetric group is a covering map. -/
theorem configuration_cover (q n : ℕ) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Conf q n))) (Equiv.Perm (Fin n)) := by
  let G := Equiv.Perm (Fin n)
  let _ : ContinuousConstSMul G (Conf q n) := ⟨fun g => by
    have hc : Continuous (fun x : Conf q n => x.val ∘ g.symm) :=
      continuous_pi fun i => (continuous_apply (g.symm i)).comp continuous_subtype_val
    exact hc.subtype_mk (fun x => x.property.comp g.symm.injective)⟩
  have : LocallyCompactSpace (Conf q n) := (isOpen_setOf_injective (κ := Fin n) (X := Vec q)).locallyCompactSpace
  have : IsCancelSMul G (Conf q n) := isCancelSMul_iff_eq_one_of_smul_eq.mpr (by
    intro g x h
    apply Equiv.ext
    intro i
    have hh := congrFun (congrArg Subtype.val h) (g i)
    change x.val (g.symm (g i)) = x.val (g i) at hh
    change g i = i
    exact (x.property ((congrArg x.val (g.left_inv i)).symm.trans hh)).symm)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

end TopComb.Geometry
