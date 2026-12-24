module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TopComb.GCW.Discrete

/-!
# `G`-CW structures on realizations of simplicial complexes

Let a discrete group `G` act on a simplicial complex `K`, by permutations of the vertices that
preserve the faces. If every element that maps a face to itself fixes the vertices of this face, the
open simplices are the cells of a cellular action on the realization, so the realization is a
`G`-CW complex.

* `isFreeAction_realization_iff`: the action on the realization is free if and only if only the unit
  maps a face to itself.
* `isCellularAction_realization`: the action is cellular for the CW structure with one cell for each
  face.
* `nonempty_gCWComplex_realization`: the realization has the structure of a `G`-CW complex.
* `nonempty_gCWComplex_realization_of_free`: the case of an action such that only the unit maps a
  face to itself.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II (1.15), pp. 101–102.
-/

public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped Pointwise

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- The support of `g • x` is the image of the support of `x`. -/
theorem support_smul_realization (g : G) (x : K.Realization) :
    (g • x).1.support = x.1.support.map ⟨(g • ·), MulAction.injective g⟩ := by
  classical
  rw [realizationMulAction_smul_val, Finsupp.mapDomain_support_of_injective (MulAction.injective g),
    Finset.map_eq_image]
  rfl

/-- **Free simplicial actions.** The action on the realization is free if and only if only the unit
maps a face to itself. -/
theorem isFreeAction_realization_iff : IsFreeAction G K.Realization ↔
    ∀ g : G, ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1 := by
  classical
  refine ⟨fun h g σ hσ hg => ?_, fun h g x hx => ?_⟩
  · -- the barycenter of the face is fixed
    let x : K.Realization := ⟨faceBarycenter K ⟨σ, hσ⟩,
      mem_realization_iff.2 ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩
    refine h (x := x) (Subtype.ext ?_)
    rw [realizationMulAction_smul_val]
    refine Finsupp.ext fun v => ?_
    obtain ⟨w, rfl⟩ := MulAction.surjective g v
    refine (Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ w).trans ?_
    have hw : g • w ∈ σ ↔ w ∈ σ := by
      conv_lhs => rw [← hg]
      exact Finset.mem_map' (⟨(g • ·), MulAction.injective g⟩ : V ↪ V)
    change faceBarycenter K ⟨σ, hσ⟩ w = faceBarycenter K ⟨σ, hσ⟩ (g • w)
    simp only [faceBarycenter_apply, hw]
  · refine h g x.1.support (support_mem K x) ?_
    rw [← support_smul_realization, hx]

/-- **Simplicial actions are cellular** if every element that maps a face to itself fixes its
vertices. -/
theorem isCellularAction_realization [LinearOrder V]
    (h : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → ∀ v ∈ σ, g • v = v) :
    letI := K.realizationCWComplex
    IsCellularAction G (univ : Set K.Realization) := by
  let := K.realizationCWComplex
  -- translates of open simplices
  have key (g : G) (n : ℕ) (c : RealizationCell K n) :
      g • {x : K.Realization | x.1.support = c.1.1} =
        {x : K.Realization | x.1.support = c.1.1.map ⟨(g • ·), MulAction.injective g⟩} := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, support_smul_realization]
    constructor
    · intro hx
      rw [← hx, Finset.map_map]
      ext v
      simp
    · intro hx
      rw [hx, Finset.map_map]
      ext v
      simp
  refine ⟨fun g n i => ?_, fun g n i hi x hx => ?_⟩
  · obtain ⟨c, rfl⟩ := (realizationCellEquiv K n).symm.surjective i
    refine ⟨(realizationCellEquiv K n).symm ⟨⟨c.1.1.map ⟨(g • ·), MulAction.injective g⟩,
      IsSimplicialAction.smul_mem g c.1.2⟩, (Finset.card_map _).trans c.2⟩, ?_⟩
    rw [openCell_realizationCellEquiv_symm, openCell_realizationCellEquiv_symm]
    exact key g n c
  · obtain ⟨c, rfl⟩ := (realizationCellEquiv K n).symm.surjective i
    rw [openCell_realizationCellEquiv_symm] at hi hx
    have hsupp : c.1.1.map ⟨(g • ·), MulAction.injective g⟩ = c.1.1 := by
      have : g • x ∈ {x : K.Realization | x.1.support = c.1.1} := hi ▸ smul_mem_smul_set hx
      rw [mem_ofPred_eq, support_smul_realization, show x.1.support = c.1.1 from hx] at this
      exact this
    refine Subtype.ext ?_
    rw [realizationMulAction_smul_val]
    refine (Finsupp.mapDomain_congr fun v hv => ?_).trans Finsupp.mapDomain_id
    exact h g c.1.1 c.1.2 hsupp v (hx ▸ hv)

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **The realization is a `G`-CW complex** if every element that maps a face to itself fixes its
vertices. -/
theorem nonempty_gCWComplex_realization
    (h : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → ∀ v ∈ σ, g • v = v) :
    Nonempty (GCWComplex G (univ : Set K.Realization)) := by
  have := K.continuousConstSMul_realization G
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let := K.realizationCWComplex
  exact ⟨(isCellularAction_realization K G h).toGCWComplex⟩

/-- **Free simplicial actions.** If only the unit maps a face to itself, the realization is a
`G`-CW complex. -/
theorem nonempty_gCWComplex_realization_of_free
    (h : ∀ (g : G), ∀ σ ∈ K, σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    Nonempty (GCWComplex G (univ : Set K.Realization)) :=
  nonempty_gCWComplex_realization K G fun g σ hσ hg v _ => by rw [h g σ hσ hg, one_smul]

end TopComb

end
