import RandomThresholds.LocalGlobalPrimalCuts

/-! The complementary dual graph of a primal tree is connected in a
closed dual-connected triangulation: otherwise the boundary of a dual
component would be a nonempty even subset of the primal tree. The proof
uses the actual finite parity theorem, not a planar-duality axiom. A sphere
Euler formula and the absence of repeated dual edge pairs then turn this
connected complement into a dual tree; these geometric/cardinality bridges
remain separate. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E V : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq V]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- Adjacency of domain triangles across a side not in the given primal
edge set. This is the underlying adjacency of the complementary dual. -/
def ComplementAdj (T : Finset E) (f g : F) : Prop :=
  f ∈ D.faces ∧ g ∈ D.faces ∧ ∃ e ∈ D.edges \ T, e ∈ D.sides f ∧ e ∈ D.sides g

/-- Connectivity of the dual complement of the primal tree follows from
closed face-side incidence, dual connectivity of the whole triangulation,
and parity of individual triangle boundaries. -/
theorem complementary_dual_connected (ends : E → Finset V) (T : PrimalTree ends)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f)) :
    ∀ f ∈ D.faces, ∀ g ∈ D.faces,
      Relation.ReflTransGen (D.ComplementAdj T.edges) f g := by
  classical
  intro f hf g hg
  let S := D.faces.filter fun x => Relation.ReflTransGen (D.ComplementAdj T.edges) f x
  have hS : S ⊆ D.faces := filter_subset _ _
  have hfS : f ∈ S := mem_filter.mpr ⟨hf,.refl⟩
  have hboundary : D.boundary S ⊆ T.edges := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    by_contra hnot
    have hs₁ : (S.filter fun x => e ∈ D.sides x).Nonempty :=
      card_pos.mp (by change 0 < D.degree S e; omega)
    have hdcomp : D.degree (D.faces \ S) e = 1 := by
      have rhs := D.degree_union (S := S) (T := D.faces \ S) disjoint_sdiff e
      rw [union_sdiff_of_subset hS,hclosed e he,hd] at rhs
      omega
    have hs₂ : ((D.faces \ S).filter fun x => e ∈ D.sides x).Nonempty :=
      card_pos.mp (by change 0 < D.degree (D.faces \ S) e; omega)
    obtain ⟨a,ha⟩ := hs₁
    obtain ⟨b,hb⟩ := hs₂
    obtain ⟨haS,hae⟩ := mem_filter.mp ha
    obtain ⟨hbS,hbe⟩ := mem_filter.mp hb
    have hreach := (mem_filter.mp haS).2
    have hnext : D.ComplementAdj T.edges a b :=
      ⟨hS haS,(mem_sdiff.mp hbS).1,e,mem_sdiff.mpr ⟨he,hnot⟩,hae,hbe⟩
    exact (mem_sdiff.mp hbS).2 (mem_filter.mpr ⟨(mem_sdiff.mp hbS).1,hreach.tail hnext⟩)
  have hempty : D.boundary S = ∅ := T.even_subset_empty hboundary (D.boundary_even ends hfaces hS)
  have hsubset : D.boundary S ⊆ D.boundary D.faces := by rw [hempty]; exact empty_subset _
  rcases D.all_or_none_of_dualConnected subset_rfl hS hsubset hconn with hall | hnone
  · exact (mem_filter.mp (hall hg)).2
  · exact False.elim (disjoint_left.mp hnone hf hfS)

end TriangleIncidence
end RandomThresholds.LocalGlobal
