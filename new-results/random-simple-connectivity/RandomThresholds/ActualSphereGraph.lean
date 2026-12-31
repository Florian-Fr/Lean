import RandomThresholds.AugmentedWitness
import TopComb.Polytopes.Eulerian
import TopComb.GNumbers.IndependenceNumber
import TopComb.TriangulatedSurfaces.Numbers
import TopComb.GraphComplexes.NotConnected
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import Mathlib.Tactic

open Finset Set TopComb PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.ActualSphereGraph
open RootedWitnessBalance TopComb.TriangulatedSurfaces

variable {V : Type*} [Fintype V] [DecidableEq V] (K : PreAbstractSimplicialComplex V)

abbrev sphereGraph := K.oneSkeleton

def fullVertexEquiv (hfull : ∀ v : V, ({v}:Finset V)∈K) :
    V ≃ Rigidity.vertices K :=
  ⟨fun v => ⟨v,hfull v⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

def fullVertexGraphIso (hfull : ∀ v : V, ({v}:Finset V)∈K) :
    sphereGraph K ≃g (K.oneSkeleton.induce (Rigidity.vertices K)) where
  toEquiv := fullVertexEquiv K hfull
  map_rel_iff' := by intro u v; rfl

theorem sphereGraph_four_connected (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (hS : K.IsCombinatorialSphere 2) (hV : 4<Fintype.card V)
    (htri : ∀ T : Finset V, T.card=3 →
      (∀ a∈T,∀ b∈T,({a,b}:Finset V)∈K) → T∈K) :
    (sphereGraph K).IsVertexConnected 4 := by
  have hv : 4 < (Rigidity.vertices K).ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_congr (fullVertexEquiv K hfull),Nat.card_eq_fintype_card]
    exact hV
  exact (fullVertexGraphIso K hfull).isVertexConnected_iff.mp
    (four_connected_sphere_of_no_missing_triangles K hS hv htri)

omit [Fintype V] in theorem sphere_isTriangulatedSurface (hS : K.IsCombinatorialSphere 2) :
    IsTriangulatedSurface K := by
  refine isTriangulatedSurface_iff.mpr ⟨hS.finite_faces,hS.isClosedWeakPseudomanifold,?_⟩
  intro v hv
  exact TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex (by decide)
    (hS.isCombinatorialSphere_link_singleton hv)

omit [Fintype V] [DecidableEq V] in theorem iso_edge_ncard {U : Type*} [Finite U] {G : SimpleGraph V} {H : SimpleGraph U}
    (e : G ≃g H) : G.edgeSet.ncard=H.edgeSet.ncard := by
  have he : Sym2.map e '' G.edgeSet=H.edgeSet := by
    ext t
    constructor
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      exact e.map_rel_iff.mpr hu
    · intro ht
      obtain ⟨u,v⟩ := t
      refine ⟨s(e.symm u,e.symm v),e.symm.map_rel_iff.mpr ht,?_⟩
      change s(e (e.symm u),e (e.symm v)) = s(u,v)
      rw [e.apply_symm_apply,e.apply_symm_apply]
  rw [← he,Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

theorem sphereGraph_Euler (hfull : ∀ v : V, ({v}:Finset V)∈K)
    (hS : K.IsCombinatorialSphere 2) :
    (sphereGraph K).edgeSet.ncard+6=3*Fintype.card V := by
  have htri := sphere_isTriangulatedSurface K hS
  have he := htri.faceCount_one_eq
  rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hS] at he
  have hcard := TopComb.GNumbers.card_vertices_eq (L:=K)
  rw [← Nat.card_eq_fintype_card] at hcard
  change Nat.card {v : V // ({v}:Finset V)∈K}=K.faceCount 0 at hcard
  have hv : Nat.card {v : V // ({v}:Finset V)∈K}=Nat.card V :=
    Nat.card_congr (fullVertexEquiv K hfull).symm
  rw [hv,Nat.card_eq_fintype_card] at hcard
  have hg := TopComb.GNumbers.card_edgeSet_vertexGraph (L:=K)
  have hIso : sphereGraph K ≃g TopComb.GNumbers.vertexGraph K := by
    exact ⟨fullVertexEquiv K hfull,by intro u v; rw [TopComb.GNumbers.vertexGraph_adj,PreAbstractSimplicialComplex.oneSkeleton_adj]; rfl⟩
  have hE := iso_edge_ncard hIso
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hg
  rw [hg] at hE
  omega

end RandomThresholds.ActualSphereGraph
