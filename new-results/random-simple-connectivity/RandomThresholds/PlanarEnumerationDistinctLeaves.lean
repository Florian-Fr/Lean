import RandomThresholds.PlanarEnumerationProtectedMarks
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
variable {V : Type} [LinearOrder V]

mutual
theorem distinct_leaf_two_free {b c : IrredBlock V} (hne : b≠c)
    {f : Finset V} (hc : f.card=3)
    (hb : f∈b.sphere) (hbr : f≠b.root) (hd : f∈c.sphere) (hcr : f≠c.root)
    (T : BlockTree V) (h1 : LeafIn b T) (h2 : LeafIn c T) :
    2≤treeFreeCount f T := by
  cases T with
  | node d m ch =>
    cases ch with
    | nil =>
      have be : b=d := h1
      have ce : c=d := h2
      exact False.elim (hne (be.trans ce.symm))
    | cons x t ch =>
      change LeafIn b t ∨ ForestLeafIn b ch at h1
      change LeafIn c t ∨ ForestLeafIn c ch at h2
      change 2 ≤ (faceIndicator d.sphere f-(rootIndicator d f+localSlotCount f (.cons x t ch)))+
        (treeFreeCount f t+forestFreeCount f ch)
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · have hh := distinct_leaf_two_free hne hc hb hbr hd hcr t h1 h2
        omega
      · have hh := leaf_facet_free_pos hb hc hbr t h1
        have hh' := forest_leaf_facet_free_pos hd hc hcr ch h2
        omega
      · have hh := forest_leaf_facet_free_pos hb hc hbr ch h1
        have hh' := leaf_facet_free_pos hd hc hcr t h2
        omega
      · have hh := distinct_forest_leaf_two_free hne hc hb hbr hd hcr ch h1 h2
        omega
theorem distinct_forest_leaf_two_free {b c : IrredBlock V} (hne : b≠c)
    {f : Finset V} (hc : f.card=3)
    (hb : f∈b.sphere) (hbr : f≠b.root) (hd : f∈c.sphere) (hcr : f≠c.root)
    (ch : BlockForest V) (h1 : ForestLeafIn b ch) (h2 : ForestLeafIn c ch) :
    2≤forestFreeCount f ch := by
  cases ch with
  | nil => contradiction
  | cons x t ch =>
      change LeafIn b t ∨ ForestLeafIn b ch at h1
      change LeafIn c t ∨ ForestLeafIn c ch at h2
      change 2≤treeFreeCount f t+forestFreeCount f ch
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · have hh := distinct_leaf_two_free hne hc hb hbr hd hcr t h1 h2
        omega
      · have hh := leaf_facet_free_pos hb hc hbr t h1
        have hh' := forest_leaf_facet_free_pos hd hc hcr ch h2
        omega
      · have hh := forest_leaf_facet_free_pos hb hc hbr ch h1
        have hh' := leaf_facet_free_pos hd hc hcr t h2
        omega
      · have hh := distinct_forest_leaf_two_free hne hc hb hbr hd hcr ch h1 h2
        omega
end

/-- Distinct terminal irreducible blocks of one actual sphere share
no noncap triangular face. -/
theorem distinct_leaf_noncap_disjoint {S : PC V} {r : Finset V} {T : BlockTree V}
    (h : Represents S r T) {b c : IrredBlock V} (hne : b≠c)
    (h1 : LeafIn b T) (h2 : LeafIn c T) {f : Finset V} (hc : f.card=3)
    (hb : f∈b.sphere) (hbr : f≠b.root) (hd : f∈c.sphere) : f=c.root := by
  by_contra hcr
  have hh := distinct_leaf_two_free hne hc hb hbr hd hcr T h1 h2
  have hacc := represented_free_account h f
  have hface : faceIndicator S f≤1 := by unfold faceIndicator; split_ifs <;> decide
  omega

#print axioms distinct_leaf_noncap_disjoint
end RandomThresholds.PlanarEnumeration
