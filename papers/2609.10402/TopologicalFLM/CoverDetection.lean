module

public import TopComb.Covering.Classification
public import TopologicalFLM.FreeCells
public import TopComb.Covering.EquivariantLift
public import TopologicalFLM.GeometricPowers
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.Topology.Covering.Equivariant
public import TopComb.Covering.Detection

@[expose] public section
noncomputable section

namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover

open TauCeti Topology CategoryTheory ContinuousMap Postnikov Sampling EquivariantMorse
open scoped Topology.Homotopy

private theorem few_universal {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (r : ℕ)
    (hn : Fintype.card V ≤ 1) : ∃ (Z : FiniteModel.{0} 0) (j : C(K.Realization,Z.set)),
    Universal.{0} r j := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  have := K.finite_realizationCWComplex
  have hd (m) (hm : 0 < m) : IsEmpty (RelCWComplex.cell (Set.univ : Set K.Realization) m) := by
    refine ⟨fun i => ?_⟩
    let j := K.realizationCellEquiv m i
    have e := j.property
    have := Finset.card_le_univ j.val.val
    omega
  let Z : FiniteModel 0 := { space := K.Realization,set := Set.univ,dim := hd }
  refine ⟨Z,⟨fun x => ⟨x,Set.mem_univ _⟩,continuous_id.subtype_mk _⟩,fun _ _ _ f => ?_⟩
  exact ⟨⟨fun x => f x.val,f.continuous.comp continuous_subtype_val⟩,Homotopic.refl _⟩

/-- If cohomology of a finite principal cover detects a map to an `r`-type, the
vertex count of the base satisfies the same bound, independently of the covering degree. -/
theorem cover_detection {G E V T : Type} [Group G] [Fintype G] [TopologicalSpace E]
    [MulAction G E] [Fintype V] [TopologicalSpace T] (K : AbstractSimplicialComplex V)
    {p : C(E,K.Realization)} (hp : IsQuotientCoveringMap p G) {r d : ℕ}
    (hr : 1 ≤ r) (hd : 0 < d) (ht : Truncated.IsType T r) (a : C(E,T))
    {M : ModuleCat.{0} ℤ} {x : H T M d} (hx : pull a M d x ≠ 0) : Estimates r d (Fintype.card V) := by
  obtain ⟨Y,W,_,_,_,q,hq,tr,b,w,v,hw,ha⟩ := classify_map hp hr ht a
  have bound {m} (Z : FiniteModel.{0} m) (j : C(K.Realization,Z.set)) (hj : Universal.{0} r j) : d ≤ m := by
    by_contra! hm
    obtain ⟨g,hg⟩ := hj Y _ tr b
    obtain ⟨i,hi⟩ := lift_factor p hq b w hw j g hg.symm
    let P : FreeModel G m := ⟨Z,Pull hq g,Pull.fst hq g,Pull.quotient hq g⟩
    obtain ⟨_,_,_,_,_,dim,_⟩ := P.cells
    have hz : Subsingleton (H P.total M d) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_univ_of_isEmpty_cell_gt P.total _ M dim hm)
    apply hx
    rw [← ha,pull_comp,← pull_homotopic hi.symm,pull_comp]
    rw [hz.elim (pull (Pull.snd hq g) M d (pull v M d x)) 0,map_zero]
  have hn : 2 ≤ Fintype.card V := by
    by_contra! h
    obtain ⟨Z,j,hj⟩ := few_universal K r (by omega)
    have := bound Z j hj
    omega
  obtain ⟨Z,j,_,hj⟩ := universal_factor K r hn
  exact estimates hn (bound Z j hj)

end TopologicalFLM.ConnectedCover
