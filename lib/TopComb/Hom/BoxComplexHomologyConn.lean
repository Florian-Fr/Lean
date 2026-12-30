module

public import TopComb.Hom.BoxComplexHomotopy
public import TopComb.Index.HomologyConnCoindex
import TopComb.Connectivity.SpaceJoin

/-!
# The coindex and the homological connectivity of the box complex `B₀(G)`

For every finite graph `G`, `coind(B₀(G)) ≥ conn_{𝔽₂}(B₀(G)) + 1`
(`TopComb.Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind`), where `conn_{𝔽₂}` is the largest
`d` such that the reduced homology over the field with two elements vanishes in the degrees
`-1, …, d`. This is the second part of Corollary 6.2 of arXiv:2612.10355; it answers Question 3 of
H. R. Daneshpajouh, F. Meunier, *Box complexes: at the crossroad of graph theory and topology*.
Graphs without edges and the graph without vertices are included; for the latter `B₀(G)` is empty,
its coindex is `-1` and its homological connectivity is `-2`.

The bound is a special case of the bound for the suspension of a finite `ℤ/2`-complex `L`, the join
of `L` with the two-point complex `ℤˣ` (`TopComb.Z2.homologyConn_join_bot_add_one_le_intCoind`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
open TopComb.SimplicialJoin TopComb.SimplicialTopology

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization
  TopComb.isSimplicialAction_bot

namespace TopComb

/-- **Corollary 6.2 of arXiv:2612.10355, first part, for simplicial complexes.** Let `L` be a finite
simplicial complex with a simplicial involution, and let `ΣL` be the join of the complex `ℤˣ` with
two vertices and no edge with `L`, with the diagonal involution. Then
`coind(ΣL) ≥ conn_{𝔽₂}(ΣL) + 1`. Here `ΣL` consists of the two vertices if `L` is empty. -/
theorem Z2.homologyConn_join_bot_add_one_le_intCoind {β : Type} [Finite β] [MulAction ℤˣ β]
    (L : AbstractSimplicialComplex β) [L.IsSimplicialAction ℤˣ] :
    homologyConn (ZMod 2) ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization + 1 ≤
      Z2.intCoind ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization := by
  classical
  refine Z2.homologyConn_add_one_le_intCoind_iff.2 fun n h => ?_
  have h₀ : Z2.CoindexGE (⊥ : AbstractSimplicialComplex ℤˣ).Realization 0 :=
    have : Nonempty (⊥ : AbstractSimplicialComplex ℤˣ).Realization :=
      ⟨AbstractSimplicialComplex.vertex _ 1⟩
    Z2.coindexGE_zero
  rcases isEmpty_or_nonempty β with hβ | hβ
  · -- the join is the two-point space
    have h₁ : Z2.CoindexGE ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization 0 :=
      h₀.map (inlEquivariantMap _ _)
    refine h₁.mono (le_of_not_gt fun hn => ?_)
    have : PathConnectedSpace ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization :=
      (homologyConnGE_zero_iff (k := ZMod 2)).1 (h.mono (by omega))
    let f : ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization → ℤˣ :=
      realizationBotHomeomorph ∘ leftEquivariantProjection (G := ℤˣ) ⊥ L
    have hf : Continuous f :=
      realizationBotHomeomorph.continuous.comp (map_continuous (leftEquivariantProjection ⊥ L))
    obtain ⟨x⟩ := (inferInstance :
      Nonempty ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization)
    have h₂ : f ((-1 : ℤˣ) • x) = f x := hf.isConst_of_preconnectedSpace _ _
    have h₃ := ((leftEquivariantProjection (G := ℤˣ) ⊥ L).map_smul' (-1) x).symm.trans
      (realizationBotHomeomorph.injective h₂)
    obtain ⟨u, hu⟩ := vertex_bot_surjective (leftEquivariantProjection (G := ℤˣ) ⊥ L x)
    have h₄ := congrArg (fun y => y.1 u) h₃
    change ((-1 : ℤˣ) • leftEquivariantProjection (G := ℤˣ) ⊥ L x).1 u =
      (leftEquivariantProjection (G := ℤˣ) ⊥ L x).1 u at h₄
    rw [← hu, realization_smul_apply, vertex_val, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by rcases Int.units_eq_one_or u with rfl | rfl <;> decide)] at h₄
    exact zero_ne_one h₄
  · let e := joinRealizationHomeomorph (⊥ : AbstractSimplicialComplex ℤˣ) L
    let e₀ := QuotientJoin.congr (realizationBotHomeomorph (ι := ℤˣ)).symm
      (Homeomorph.refl L.Realization)
    let E := (e₀.trans e).toHomotopyEquiv
    obtain ⟨b⟩ := hβ
    have : Nonempty L.Realization := ⟨AbstractSimplicialComplex.vertex _ b⟩
    rcases le_or_gt n 1 with hn | hn
    · exact (Z2.coindexGE_join (⊥ : AbstractSimplicialComplex ℤˣ) L h₀ Z2.coindexGE_zero).mono hn
    · have : PathConnectedSpace L.Realization := by
        obtain ⟨e⟩ := nonempty_reducedHomologySuspensionUnitsIso (k := ZMod 2)
          (K := L.Realization) 0
        refine (homologyConnGE_zero_iff (k := ZMod 2)).1 ⟨fun _ => inferInstance, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        exact e.isZero_iff.1 (((homologyConnGE_congr E).2 h).2 1 (by omega))
      have : SimplyConnectedSpace (QuotientJoin ℤˣ L.Realization) :=
        QuotientJoin.simplyConnectedSpace_of_right
      have : SimplyConnectedSpace ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization :=
        E.symm.simplyConnectedSpace
      have : FiniteCWType ((⊥ : AbstractSimplicialComplex ℤˣ).join L).Realization :=
        finiteCWType_realization_of_finite_faces (Set.toFinite _)
      exact Z2.coindexGE_of_finiteCWType fun i hi hin =>
        homologyConnGE_iff_of_pathConnectedSpace.1 h i hi (by omega)

/-- **Corollary 6.2 of arXiv:2612.10355, second part.** Every finite loopless graph `G` satisfies
`coind(B₀(G)) ≥ conn_{𝔽₂}(B₀(G)) + 1`. The graph may have no edges or no vertices; for the empty
space the coindex is `-1` and the homological connectivity is `-2`. -/
theorem Lovasz.homologyConn_boxComplexZero_add_one_le_intCoind {V : Type} [Finite V]
    (G : SimpleGraph V) :
    homologyConn (ZMod 2) (boxComplexZero G).Realization + 1 ≤
      Z2.intCoind (boxComplexZero G).Realization := by
  refine Z2.homologyConn_add_one_le_intCoind_iff.2 fun n h => ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain ⟨x⟩ := h.1 (by omega)
    obtain ⟨v, -⟩ := (support_mem (boxComplexZero G) x).1
    exact (isEmptyElim (Sum.elim id id v : V))
  · obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension G
    exact (Z2.homologyConn_add_one_le_intCoind_iff.1
      (Z2.homologyConn_join_bot_add_one_le_intCoind (boxComplex G)) n
        ((homologyConnGE_congr e.toHomotopyEquiv).1 h)).map e.symm.toFun

end TopComb
