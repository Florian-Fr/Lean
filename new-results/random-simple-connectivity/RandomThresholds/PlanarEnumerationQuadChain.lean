import RandomThresholds.PlanarEnumerationQuadIrred
import RandomThresholds.PlanarEnumerationTree
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

/-- A rooted chain of irreducible blocks, with at most one child per node. -/
def IsBlockChain : BlockTree V → Prop
  | .node _ _ .nil => True
  | .node _ _ (.cons _ t .nil) => IsBlockChain t
  | .node _ _ (.cons _ _ (.cons _ _ _)) => False

/-- If every separator includes the rooted edge, the rooted block tree is
necessarily a chain. No combinatorial topology approximation is involved. -/
theorem chain_of_common_edge (e : Finset V) (he : e.card=2)
    (T : BlockTree V) (hv : ValidTree T) (hr : e ⊆ treeRoot T)
    (hex : ∀ f, treeExitCount f T ≤ 1)
    (hcommon : ∀ f, 0 < treeExitCount f T → e ⊆ f) : IsBlockChain T := by
  cases T with
  | node b m ch =>
    cases ch with
    | nil => trivial
    | cons f t rest =>
      have hf : f ∈ b.sphere ∧ f.card=3 ∧ f≠b.root ∧ treeRoot t=f ∧ ValidTree t ∧ ValidForest b rest := hv
      have hfex : 0 < treeExitCount f (.node b m (.cons f t rest)) := by
        simp only [treeExitCount,forestExitCount,ite_true]; omega
      have hef := hcommon f hfex
      have hbsub : e ⊆ b.root := hr
      have hR : b.root ∈ b.sphere.incidentFacets 2 e :=
        mem_incidentFacets_iff.mpr ⟨b.root_mem,hbsub,b.root_card⟩
      have hF : f ∈ b.sphere.incidentFacets 2 e :=
        mem_incidentFacets_iff.mpr ⟨hf.1,hef,hf.2.1⟩
      have hp := weak_incident_pair b.sphere_isSphere.isPseudomanifold.isWeakPseudomanifold he hF hR hf.2.2.1
      cases rest with
      | nil =>
        change IsBlockChain t
        apply chain_of_common_edge e he t hf.2.2.2.2.1
        · rw [hf.2.2.2.1]; exact hef
        · intro q
          have hh := hex q
          change (if q=f then 1 else 0) + treeExitCount q t + 0 ≤ 1 at hh
          omega
        · intro q hq
          apply hcommon q
          change 0 < (if q=f then 1 else 0) + treeExitCount q t + 0
          omega
      | cons g u more =>
        have hg : g ∈ b.sphere ∧ g.card=3 ∧ g≠b.root ∧ treeRoot u=g ∧ ValidTree u ∧ ValidForest b more := hf.2.2.2.2.2
        have hgex : 0 < treeExitCount g (.node b m (.cons f t (.cons g u more))) := by
          simp only [treeExitCount,forestExitCount,ite_true]; omega
        have heg := hcommon g hgex
        have hG : g ∈ b.sphere.incidentFacets 2 e := mem_incidentFacets_iff.mpr ⟨hg.1,heg,hg.2.1⟩
        rw [hp] at hG
        have hg' : g=f ∨ g=b.root := by simpa using hG
        rcases hg' with rfl | hbad
        · have hh := hex g
          simp only [treeExitCount,forestExitCount,ite_true] at hh
          omega
        · exact False.elim (hg.2.2.1 hbad)
termination_by T

omit [Finite V] in
theorem all_missing_capped_include_diagonal {v x z w : V} {D : PC V}
    (h : Distinct4 v x z w)
    (hb : D.pseudomanifoldBoundary 2 = quadBoundary v x z w)
    (hI : ∀ f, ¬ MissingTriangle D f) :
    ∀ f, MissingTriangle (D ⊔ cap v x z w) f → ({v,x} : Finset V) ⊆ f := by
  intro f hf
  by_contra hn
  exact hI f ((missing_capped_of_no_diagonal h hb hn).mp hf)

theorem rooted_quadrangle_decomposes_as_chain {v x z w : V}
    (h : Distinct4 v x z w) (D : RootQuadrangle v x z w)
    (hI : ∀ f, ¬ MissingTriangle D.disk f) :
    ∃ T : BlockTree V, Represents (D.disk ⊔ cap v x z w) {v,x,z} T ∧ IsBlockChain T := by
  let S := insertDiagonal h D
  obtain ⟨T,hT⟩ := exists_blockTree S.sphere S.isSphere {v,x,z} S.leftFace (left_card h)
  refine ⟨T,hT,?_⟩
  apply chain_of_common_edge {v,x} (edge_card h) T hT.valid
  · rw [hT.root]; simp [insert_subset]
  · intro f
    rw [hT.exits]
    by_cases hh : MissingTriangle S.sphere f <;> simp [missingIndicator,hh]
  · intro f hf
    rw [hT.exits] at hf
    have hh : MissingTriangle S.sphere f := by
      by_contra hn
      simp [missingIndicator,hn] at hf
    exact all_missing_capped_include_diagonal h D.boundary hI f hh

#print axioms chain_of_common_edge
#print axioms rooted_quadrangle_decomposes_as_chain
end RandomThresholds.PlanarEnumeration
