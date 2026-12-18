module

public import MetricReconstruction.LatschevSubdivision
public import MetricReconstruction.LocallyFinite
public import TopComb.Nerve.PartitionNerve
public import TopComb.Simplicial.StraightLine

import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy

@[expose] public section

/-!
# Homotopies of weak realizations and metric thickenings of discrete vertex spaces

A pointwise straight-line homotopy between maps of weak realizations is jointly
continuous on every closed simplex cylinder. For a discrete metric vertex space,
the positive atom weights form an open cover of the metric thickening. A
subordinate partition of unity gives a map back into the weak realization.
-/

noncomputable section

open AbstractSimplicialComplex Set Filter TopComb TopComb.Nerve TopComb.Simplicial
open TauCeti.SetLike
open scoped ContinuousMap

namespace MetricReconstruction

/-- Maps of weak realizations that land pointwise in a common closed simplex
are homotopic through the straight line in that simplex. -/
theorem realization_homotopic_of_common_face {X Y : Type*}
    {K : AbstractSimplicialComplex X} {L : AbstractSimplicialComplex Y}
    (a b : C(Realization K, Realization L))
    (h : ∀ x, ∃ σ ∈ L, (a x).1.support ⊆ σ ∧ (b x).1.support ⊆ σ) :
    a.Homotopic b := by
  classical
  refine ⟨{
    toFun := fun p => realizationSegment p.1 (a p.2) (b p.2) (h p.2)
    continuous_toFun := continuous_prod_iff_faceInclusion.mpr fun σ => ?_
    map_zero_left := fun _ => realizationSegment_zero _ _ _
    map_one_left := fun _ => realizationSegment_one _ _ _ }⟩
  let j : C(StandardSimplex σ.1, Realization K) :=
    ⟨faceInclusion K σ, continuous_faceInclusion K σ⟩
  obtain ⟨A, hA⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_univ.image (a.comp j).continuous)
  obtain ⟨B, hB⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_univ.image (b.comp j).continuous)
  refine continuous_realization_of_eventually_support_subset (fun y => ?_)
    (fun _ => ⟨A ∪ B, Eventually.of_forall fun p => ?_⟩)
  · simp only [realizationSegment_apply]
    have ha : Continuous fun x => (a (j x)).1 y :=
      (continuous_apply y).comp ((continuous_realization_coe L).comp (a.comp j).continuous)
    have hb : Continuous fun x => (b (j x)).1 y :=
      (continuous_apply y).comp ((continuous_realization_coe L).comp (b.comp j).continuous)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (ha.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hb.comp continuous_snd))
  · exact support_realizationSegment_subset _ _ _ _
      ((hA _ ⟨p.2, mem_univ _, rfl⟩).trans Finset.subset_union_left)
      ((hB _ ⟨p.2, mem_univ _, rfl⟩).trans Finset.subset_union_right)

/-- The canonical map from the weak realization to the metric thickening of a
complex on a discrete metric space is a homotopy equivalence. The inverse map
uses only vertices with positive mass in its input. -/
theorem complexThickening_homotopyEquiv_of_isOpen_singleton {Y : Type*} [MetricSpace Y]
    (K : AbstractSimplicialComplex Y) (hopen : ∀ y : Y, IsOpen ({y} : Set Y)) :
    ∃ e : Realization K ≃ₕ ComplexThickening K, e.toFun = ComplexThickening.toThickening K := by
  classical
  let _ : ParacompactSpace (ComplexThickening K) := Metric.instParacompactSpace
  let U (y : Y) : Set (ComplexThickening K) := {μ | 0 < μ.1.weights y}
  have hU : ∀ y, IsOpen (U y) := fun y => isOpen_lt continuous_const
    ((ComplexThickeningAux.continuous_weights_apply (hopen y)).comp continuous_subtype_val)
  have hcover : (univ : Set (ComplexThickening K)) ⊆ ⋃ y, U y := by
    intro μ _
    obtain ⟨y, hy⟩ := μ.1.support_nonempty
    exact mem_iUnion.mpr ⟨y, lt_of_le_of_ne (μ.1.nonneg y)
      (Ne.symm (Finsupp.mem_support_iff.mp hy))⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  have hsub {μ : ComplexThickening K} {y : Y} (hy : y ∈ ρ.finsupport μ) :
      y ∈ μ.1.weights.support :=
    Finsupp.mem_support_iff.mpr (ne_of_gt (mem_of_isSubordinate ρ hρ
      ((ρ.mem_finsupport μ).mp hy)))
  have hK : partitionNerve ρ ≤ K := by
    intro σ hσ
    rcases exists_subset_finsupport_of_mem_partitionNerveOn ρ hσ with ⟨μ, _, hμ⟩ | hs
    · exact K.isRelLowerSet_faces.mem_of_le μ.2 (fun _ hy => hsub (hμ hy))
        ((partitionNerve ρ).isRelLowerSet_faces.prop_of_mem hσ)
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hs
      exact K.singleton_mem y
  let q := ComplexThickening.toThickening K
  let j : C(ComplexThickening K, Realization K) :=
    (⟨realizationMap hK, continuous_realizationMap hK⟩ :
      C(Realization (partitionNerve ρ), Realization K)).comp (partitionNerveMap ρ)
  have hj (μ : ComplexThickening K) : (j μ).1.support ⊆ μ.1.weights.support := by
    change (realizationMap hK (partitionNerveMap ρ μ)).1.support ⊆ _
    rw [realizationMap_val, support_partitionNerveMap]
    exact fun _ hy => hsub hy
  refine ⟨⟨q, j, realization_homotopic_of_common_face _ _ (fun x => ?_),
    complexThickening_homotopic_of_support_union _ _ (fun μ => ?_)⟩, rfl⟩
  · exact ⟨x.1.support, support_mem K x, hj (q x), Finset.Subset.rfl⟩
  · change (j μ).1.support ∪ μ.1.weights.support ∈ K
    rw [Finset.union_eq_right.mpr (hj μ)]
    exact μ.2

end MetricReconstruction
