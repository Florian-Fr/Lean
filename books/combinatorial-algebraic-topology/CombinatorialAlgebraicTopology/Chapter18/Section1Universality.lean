module

public import PaperLib.Topology.Homotopy.EquivariantDescent
public import TopComb.Graph.LoopGraph
public import TopComb.Hom.Universal

/-!
# Chapter 18, Section 1.2: Universality

D. N. Kozlov, *Combinatorial Algebraic Topology*, Theorem 18.2, pp. 311–312.

The group `ℤ₂` is the group `ℤˣ` with the generator `-1`. `Bip(G)` is isomorphic to `Hom(K₂, G)`,
and `HomInv (swapInvolution 0) G.Adj` is the space `Hom(K₂, G)` with the action of `ℤ₂` that
exchanges the two vertices of `K₂`. An action of `ℤ₂` on a simplicial complex acts on the
realization by `AbstractSimplicialComplex.realizationMulAction`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TauCeti.PreAbstractSimplicialComplex
open TopComb TopComb.Nerve TopComb.ProductComplex TopComb.HomComplex
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

section Universality

variable {α : Type*} (X : AbstractSimplicialComplex α) [MulAction ℤˣ α] [X.IsSimplicialAction ℤˣ]

/-- **Free actions** (p. 311). An action of `ℤ₂` on a simplicial complex is free on the realization
if and only if the generator maps no simplex to itself. -/
theorem section_18_1_2_free : IsFreeAction ℤˣ X.Realization ↔
    ∀ σ ∈ X, σ.map ⟨((-1 : ℤˣ) • ·), MulAction.injective _⟩ ≠ σ := by
  rw [isFreeAction_realization_iff]
  refine ⟨fun h σ hσ hg => absurd (h (-1) σ hσ hg) (by decide), fun h g σ hσ hg => ?_⟩
  refine (Int.units_eq_one_or g).resolve_right ?_
  rintro rfl
  exact h σ hσ hg

/-- **Theorem 18.2** (p. 311). For every finite simplicial complex `X` with a free action of `ℤ₂`
there is a finite graph `G`, which has no loops, such that `Bip(G) ≅ Hom(K₂, G)` is `ℤ₂`-homotopy
equivalent to `X`. -/
theorem theorem_18_2 (hX : X.faces.Finite) (hfree : IsFreeAction ℤˣ X.Realization) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (EquivariantHomotopyEquiv ℤˣ X.Realization (HomInv (swapInvolution 0) G.Adj)) :=
  exists_equivariantHomotopyEquiv_homInv_edge X hX ((section_18_1_2_free X).1 hfree)

/-- **Theorem 18.2** (p. 311) without the action, the statement of the proof in the text: `X` is
homotopy equivalent to `Bip(G) ≅ Hom(K₂, G)` for a finite graph `G` without loops. -/
theorem theorem_18_2_homotopyEquiv (hX : X.faces.Finite)
    (hfree : IsFreeAction ℤˣ X.Realization) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (X.Realization ≃ₕ HomSp (LoopGraph.complete 2).Adj G.Adj) := by
  obtain ⟨n, G, ⟨e⟩⟩ := theorem_18_2 X hX hfree
  exact ⟨n, G, ⟨e.toHomotopyEquiv⟩⟩

end Universality

/-- **`Bip(G)` and `Hom(K₂, G)` as `ℤ₂`-spaces** (p. 311). For a finite graph `G` the space
`Hom(K₂, G)` is homeomorphic to the barycentric subdivision of `Bip(G)`, and the homeomorphism
exchanges the action on `Hom(K₂, G)` with the exchange `(A, B) ↦ (B, A)` on `Bip(G)`. -/
theorem section_18_1_2_bip {W : Type} [Fintype W] [DecidableEq W] (G : LoopGraph W) :
    ∃ e : HomInv (swapInvolution 0) G.Adj ≃ₜ (orderComplex (bipCells G.Adj)).Realization,
      ∀ x, e ((-1 : ℤˣ) • x) = (orderComplexMap (bipFlip G.Adj)).realizationMap (e x) := by
  classical
  let E := HomCell.edgeIso G.Adj
  let f : HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj →o bipCells G.Adj := E
  let g : bipCells G.Adj →o HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj := E.symm
  have hgf : (orderComplexMap g).realizationMap.comp (orderComplexMap f).realizationMap = .id _ :=
    realizationMap_comp_of_leftInverse (e := E.toOrderEmbedding) (ρ := g) E.symm_apply_apply
  have hfg : (orderComplexMap f).realizationMap.comp (orderComplexMap g).realizationMap = .id _ :=
    realizationMap_comp_of_leftInverse (e := E.symm.toOrderEmbedding) (ρ := f) E.apply_symm_apply
  -- the homeomorphism of order complexes given by the isomorphism of posets
  let h : (orderComplex (HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj)).Realization ≃ₜ
      (orderComplex (bipCells G.Adj)).Realization :=
    { toFun := (orderComplexMap f).realizationMap
      invFun := (orderComplexMap g).realizationMap
      left_inv := fun z => DFunLike.congr_fun hgf z
      right_inv := fun z => DFunLike.congr_fun hfg z
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  refine ⟨(HomSp.realizationHomeomorph (⊤ : SimpleGraph (Fin 2)).Adj G.Adj).symm.trans h,
    fun x => ?_⟩
  refine (congrArg h ((HomInvCells.ofHomInv (swapInvolution 0) G.Adj).map_smul (-1) x)).trans ?_
  rw [HomInvCells.neg_one_smul]
  have hcomm := DFunLike.congr_fun (congrArg SimplicialMap.realizationMap
    (orderComplexMap_comp_eq_of_commute (HomCell.comap (swapInvolution 0).toRelHom)
      (bipFlip G.Adj : bipCells G.Adj →o bipCells G.Adj) f (HomCell.edgeIso_swap G.Adj)))
    (HomInvCells.ofHomInv (swapInvolution 0) G.Adj x)
  rw [SimplicialMap.realizationMap_comp, SimplicialMap.realizationMap_comp] at hcomm
  refine Eq.trans (congrArg (orderComplexMap f).realizationMap (Subtype.ext ?_))
    (hcomm.trans (Subtype.ext ?_))
  · refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans
      (Eq.trans ?_ (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).symm)
    exact congrArg (Finsupp.mapDomain · _)
      ((@coe_orderComplexMap _ _ _ _ (_) _).trans (@coe_orderComplexMap _ _ _ _ (_) _).symm)
  · refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans
      (Eq.trans ?_ (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).symm)
    exact congrArg (Finsupp.mapDomain · _)
      ((@coe_orderComplexMap _ _ _ _ (_) _).trans (@coe_orderComplexMap _ _ _ _ (_) _).symm)

end CombinatorialAlgebraicTopology
