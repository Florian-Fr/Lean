import RandomThresholds.PruningVoltageQuotient

/-! Topological covering map of the actual weak geometric realization,
using PaperLib's free simplicial quotient covering theorem. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open AbstractSimplicialComplex PreAbstractSimplicialComplex

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq G]

noncomputable section
local instance : DecidableEq (DeckOrbit (G := G) (V := V) (E := E) (F := F)) := Classical.decEq _

def deckQuotientSimplicialMap :
    ((X.voltageCover φ hφ).barycentric.quotient G).toPreAbstractSimplicialComplex.SimplicialMap
      X.barycentric.toPreAbstractSimplicialComplex where
  toFun := deckOrbitEquiv
  map_face' {s} h := by
    change s.image ((deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).toEmbedding : _ → _) ∈ X.barycentric
    rw [← Finset.map_eq_image]
    exact (X.deckOrbit_simplex_iff φ hφ (s := s)).mp h

def deckQuotientSimplicialInv :
    X.barycentric.toPreAbstractSimplicialComplex.SimplicialMap
      ((X.voltageCover φ hφ).barycentric.quotient G).toPreAbstractSimplicialComplex where
  toFun := (deckOrbitEquiv (G := G)).symm
  map_face' {s} h := by
    have htarget : s.map (deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).symm.toEmbedding ∈
        (X.voltageCover φ hφ).barycentric.quotient G := by
      apply (X.deckOrbit_simplex_iff φ hφ).mpr
      rw [Finset.map_map]
      have he : (deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).symm.toEmbedding.trans
        (deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).toEmbedding = Function.Embedding.refl _ := by
        ext c
        change deckOrbitEquiv (deckOrbitEquiv.symm c) = c
        exact Equiv.apply_symm_apply _ _
      rw [he,Finset.map_refl]
      exact h
    change s.image ((deckOrbitEquiv (G := G) (V := V) (E := E) (F := F)).symm.toEmbedding : _ → _) ∈
      (X.voltageCover φ hφ).barycentric.quotient G
    rwa [← Finset.map_eq_image]

theorem deckQuotient_inv_comp :
    (X.deckQuotientSimplicialInv φ hφ).comp (X.deckQuotientSimplicialMap φ hφ) =
      SimplicialMap.id _ := by
  apply SimplicialMap.ext
  funext c
  exact Equiv.symm_apply_apply _ _

theorem deckQuotient_comp_inv :
    (X.deckQuotientSimplicialMap φ hφ).comp (X.deckQuotientSimplicialInv φ hφ) =
      SimplicialMap.id _ := by
  apply SimplicialMap.ext
  funext c
  exact Equiv.apply_symm_apply _ _

/-- Realization of the orbit quotient is canonically homeomorphic to
the original actual triangular-cell realization. -/
def deckQuotientHomeomorph :
    ((X.voltageCover φ hφ).barycentric.quotient G).Realization ≃ₜ X.barycentric.Realization :=
  (X.deckQuotientSimplicialMap φ hφ).realizationHomeomorph
    (X.deckQuotientSimplicialInv φ hφ) (X.deckQuotient_inv_comp φ hφ) (X.deckQuotient_comp_inv φ hφ)

/-- The actual topological map induced by projection of lifted cells. -/
def voltageRealizationCover : (X.voltageCover φ hφ).barycentric.Realization → X.barycentric.Realization :=
  (X.deckQuotientHomeomorph φ hφ) ∘
    (X.voltageCover φ hφ).barycentric.quotientProjRealizationMap G

theorem voltageRealization_isCoveringMap : IsCoveringMap (X.voltageRealizationCover φ hφ) :=
  (IsFreeSimplicialAction.isCoveringMap_quotientProjRealizationMap
    (X.voltageCover φ hφ).barycentric G).homeomorph_comp (X.deckQuotientHomeomorph φ hφ)

#print axioms deckQuotientHomeomorph
#print axioms voltageRealization_isCoveringMap

end
end RandomThresholds.TriComplex
