import RandomThresholds.PlanarEnumerationGraft
import TopComb.DavisComplex.HomologyManifold
import TopComb.FaceNumbers.EulerianSphere
import TopComb.TriangulatedSurfaces.Basic

/-! Mod-two separating triangle on an actual combinatorial sphere. We obtain
a two-coloring of its triangles from homology; adjacency flips precisely
across the three boundary edges. A chosen root triangle fixes the coloring.
This is not yet the assertion that both colored subcomplexes are balls. -/

namespace RandomThresholds.PlanarEnumeration

open Finset Set PreAbstractSimplicialComplex
open TopComb TopComb.SetChain TopComb.FaceNumbers

variable {V : Type*} [LinearOrder V] [Finite V] {S : PC V} {t : Finset V}

/-- A triangular boundary is present but the triangular face itself is missing. -/
def MissingTriangle (S : PC V) (t : Finset V) : Prop :=
  t.card = 3 ∧ simplexBoundary t ≤ S ∧ t ∉ S

/-- Color values on the triangles. Across each shared edge the values differ
exactly when the edge lies in the given missing triangle. -/
structure TriangleColoring (S : PC V) (t : Finset V) where
  color : Finset V → ZMod 2
  edge_rule : ∀ r F G : Finset V, r.card = 2 → F ≠ G →
    S.incidentFacets 2 r = {F,G} →
      color F + color G = if r ⊆ t then 1 else 0

omit [Finite V] in theorem missing_triangle_boundary_chain (h : MissingTriangle S t) :
    supp (ZMod 2) (augFaces S) 2 (bdFace (ZMod 2) t) := by
  rw [supp_iff]
  intro r hr
  rw [bdFace_zmod_two_apply] at hr
  have hs : r ⊆ t ∧ t.card = r.card + 1 := by
    by_contra hn
    exact hr (ite_eq_right hn)
  have hc : r.card = 2 := by have := h.1; omega
  refine ⟨Or.inr (h.2.1 ?_),hc⟩
  apply mem_simplexBoundary.mpr
  refine ⟨card_pos.mp (by omega),Finset.ssubset_iff_subset_ne.mpr ⟨hs.1,?_⟩⟩
  intro he
  have hec := congrArg Finset.card he
  omega

/-- Existence of the rooted dual-edge coloring follows from H_1(S;F_2)=0,
not from a separately postulated planar separator. -/
noncomputable def triangleColoringOfSphere (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) : TriangleColoring S t := by
  have hg := DavisComplex.isGorensteinStar_of_isCombinatorialSphere (k := ZMod 2) hS
  have ha : IsAcyclicBelow (ZMod 2) S 3 := by
    simpa [link_empty] using (hg.2 ∅ empty_mem_augFaces).1
  have hex := (isAcyclicBelow_iff.mp ha) 2 (by decide)
    (bdFace (ZMod 2) t) (missing_triangle_boundary_chain h) (bd_bdFace _ _)
  let y := Classical.choose hex
  have hy := (Classical.choose_spec hex).1
  have hby := (Classical.choose_spec hex).2
  refine ⟨y, ?_⟩
  intro r F G hc hne hinc
  have hinc' : {τ | τ ∈ augFaces S ∧ r ⊆ τ ∧ τ.card = 3} = {F,G} := by
    rw [← hinc]
    ext τ
    rw [mem_incidentFacets_iff]
    simp only [Set.mem_ofPred_eq, mem_augFaces]
    constructor
    · rintro ⟨he | hm,hsub,hc'⟩
      · simp [he] at hc'
      · exact ⟨hm,hsub,hc'⟩
    · exact fun hh => ⟨Or.inr hh.1,hh.2⟩
  have hb := bd_zmod_two_apply hy (show r.card + 1 = 3 by omega) hne hinc'
  rw [hby, bdFace_zmod_two_apply] at hb
  have ht := h.1
  have he : t.card = r.card + 1 := by omega
  simpa [he] using hb.symm

/-- Adding a constant exchanges the two sides (and preserves the edge rule). -/
def TriangleColoring.shift (C : TriangleColoring S t) (a : ZMod 2) : TriangleColoring S t where
  color F := C.color F + a
  edge_rule r F G hc hne hinc := by
    have ha : a+a=0 := by fin_cases a <;> decide
    rw [show C.color F + a + (C.color G + a) =
      (C.color F + C.color G) + (a+a) by ring, ha, add_zero]
    exact C.edge_rule r F G hc hne hinc

omit [Finite V] in theorem shifted_root_zero (C : TriangleColoring S t) (F : Finset V) :
    (C.shift (C.color F)).color F = 0 := by
  change C.color F + C.color F = 0
  generalize C.color F = a
  fin_cases a <;> decide

omit [Finite V] in
/-- Common ridge of adjacent sphere facets has exactly these two incidences. -/
theorem adjacent_incident_pair (hS : S.IsCombinatorialSphere 2)
    {F G : Finset V} (hF : F ∈ S ∧ F.card = 3) (hG : G ∈ S ∧ G.card = 3)
    (hAdj : RidgeAdjacent 2 F G) :
    (F ∩ G).card = 2 ∧ F ≠ G ∧ S.incidentFacets 2 (F ∩ G) = {F,G} := by
  have hc := (ridgeAdjacent_def 2 F G).mp hAdj
  have hcard : (F ∩ G).card = 2 := by
    simpa only [← Finset.coe_inter, Set.ncard_coe_finset] using hc.2
  have hr : (F ∩ G) ∈ S := (S.isRelLowerSet_faces hF.1).2
    inter_subset_left (card_pos.mp (by omega))
  have h2 := (TopComb.TriangulatedSurfaces.isClosedWeakPseudomanifold_iff_encard.mp
    hS.isClosedWeakPseudomanifold).2 (F ∩ G) (isRidge_iff.mpr ⟨hr,hcard⟩)
  have hmF : F ∈ S.incidentFacets 2 (F ∩ G) := mem_incidentFacets_iff.mpr
    ⟨hF.1, inter_subset_left,hF.2⟩
  have hmG : G ∈ S.incidentFacets 2 (F ∩ G) := mem_incidentFacets_iff.mpr
    ⟨hG.1, inter_subset_right,hG.2⟩
  obtain ⟨X,Y,hXY,hEq⟩ := Set.encard_eq_two.mp h2
  have hFG : F = X ∨ F = Y := by rw [hEq] at hmF; simpa using hmF
  have hGG : G = X ∨ G = Y := by rw [hEq] at hmG; simpa using hmG
  refine ⟨hcard,hc.1,?_⟩
  rcases hFG with h | h <;> rcases hGG with j | j
  · exact False.elim (hc.1 (h.trans j.symm))
  · exact hEq.trans (by rw [h,j])
  · exact hEq.trans (by rw [h,j,Set.pair_comm])
  · exact False.elim (hc.1 (h.trans j.symm))

omit [Finite V] in theorem coloring_difference_adjacent (hS : S.IsCombinatorialSphere 2)
    (C D : TriangleColoring S t) {F G : Finset V}
    (hF : F ∈ S ∧ F.card = 3) (hG : G ∈ S ∧ G.card = 3)
    (hAdj : RidgeAdjacent 2 F G) :
    C.color F + D.color F = C.color G + D.color G := by
  obtain ⟨hc,hne,hinc⟩ := adjacent_incident_pair hS hF hG hAdj
  have ha := C.edge_rule (F ∩ G) F G hc hne hinc
  have hb := D.edge_rule (F ∩ G) F G hc hne hinc
  have hsum := ha.trans hb.symm
  generalize C.color F = a at *
  generalize C.color G = b at *
  generalize D.color F = c at *
  generalize D.color G = d at *
  revert hsum
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

omit [Finite V] in
/-- Once a root face's color is fixed, the coloring on every actual facet is
unique. Strong connectivity of the sphere dual is used here. -/
theorem triangleColoring_unique (hS : S.IsCombinatorialSphere 2)
    (C D : TriangleColoring S t)
    {F0 : Finset V} (hF0 : F0 ∈ S ∧ F0.card = 3) (hroot : C.color F0 = D.color F0)
    {F : Finset V} (hF : F ∈ S ∧ F.card = 3) : C.color F = D.color F := by
  let a : {σ : Finset V // σ ∈ S ∧ σ.card = 3} := ⟨F0,hF0⟩
  let b : {σ : Finset V // σ ∈ S ∧ σ.card = 3} := ⟨F,hF⟩
  have hpath : Relation.ReflTransGen (fun x y : {σ : Finset V // σ ∈ S ∧ σ.card = 3} =>
      RidgeAdjacent 2 x.1 y.1) a b := (isPseudomanifold_iff.mp hS.isPseudomanifold).2 a b
  have hkey : ∀ c : {σ : Finset V // σ ∈ S ∧ σ.card = 3},
      Relation.ReflTransGen (fun x y : {σ : Finset V // σ ∈ S ∧ σ.card = 3} =>
      RidgeAdjacent 2 x.1 y.1) a c →
      C.color a.1 + D.color a.1 = C.color c.1 + D.color c.1 := by
    intro c hp
    induction hp with
    | refl => rfl
    | @tail x y hp hadj ih =>
      exact ih.trans (coloring_difference_adjacent hS C D x.2 y.2 hadj)
  have hdiff := hkey b hpath
  change C.color F0 + D.color F0 = C.color F + D.color F at hdiff
  rw [hroot] at hdiff
  have hzero : D.color F0 + D.color F0 = 0 := by
    generalize D.color F0 = x
    fin_cases x <;> decide
  rw [hzero] at hdiff
  have hneg : -D.color F = D.color F := by
    generalize D.color F = y
    fin_cases y
    · change -(0 : ZMod 2) = 0; decide
    · change -(1 : ZMod 2) = 1; decide
  exact (add_eq_zero_iff_eq_neg.mp hdiff.symm).trans hneg

#print axioms triangleColoringOfSphere
#print axioms triangleColoring_unique

end RandomThresholds.PlanarEnumeration

