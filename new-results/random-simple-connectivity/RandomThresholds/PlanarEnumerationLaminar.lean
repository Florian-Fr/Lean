import RandomThresholds.PlanarEnumerationSides
import TopComb.FacetPaths.Manifolds
import TopComb.CohenMacaulay.Sphere

namespace RandomThresholds.PlanarEnumeration

open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.Pseudomanifold

variable {V : Type} [LinearOrder V] [Finite V] {S : PC V} {t u : Finset V}

/-- Every side of any separator coloring is a combinatorial 2-ball. -/
theorem side_ball (C : TriangleColoring S t) (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) (a : ZMod 2) : (C.side a).IsCombinatorialBall 2 := by
  have hpair := cappedSide_spheres C hS h
  have hcap : (C.cappedSide a).IsCombinatorialSphere 2 := by
    rcases zmod2_one_or_zero a with rfl | rfl
    · exact hpair.1
    · exact hpair.2
  have hm : PreAbstractSimplicialComplex.simplex t ≤ C.cappedSide a := le_sup_right
  have he := hcap.isCombinatorialBall_eraseFacets (by decide)
    (isCombinatorialBall_simplex h.1) hm
  rwa [erase_cappedSide C hS h a] at he

theorem side_boundary (C : TriangleColoring S t) (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) (a : ZMod 2) :
    (C.side a).pseudomanifoldBoundary 2 = simplexBoundary t := by
  have hpair := cappedSide_spheres C hS h
  have hcap : (C.cappedSide a).IsCombinatorialSphere 2 := by
    rcases zmod2_one_or_zero a with rfl | rfl
    · exact hpair.1
    · exact hpair.2
  have hm : PreAbstractSimplicialComplex.simplex t ≤ C.cappedSide a := le_sup_right
  have he := pseudomanifoldBoundary_eraseFacets (by decide) hcap hm
  rwa [erase_cappedSide C hS h a,pseudomanifoldBoundary_simplex (by decide) h.1] at he

omit [Finite V] [LinearOrder V] in theorem singleton_in_missing_boundary (h : MissingTriangle S u)
    {v : V} (hv : v ∈ u) : ({v} : Finset V) ∈ S := by
  exact h.2.1 (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by simp,
    Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv,fun he => by
      have hec := congrArg Finset.card he
      simp [h.1] at hec⟩⟩)

omit [Finite V] in theorem pair_in_missing_boundary (h : MissingTriangle S u)
    {v w : V} (hv : v ∈ u) (hw : w ∈ u) : ({v,w} : Finset V) ∈ S := by
  exact h.2.1 (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by simp,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨insert_subset hv (singleton_subset_iff.mpr hw),fun he => by
        have hec := congrArg Finset.card he
        have hc := card_insert_le v ({w} : Finset V)
        simp only [card_singleton,h.1] at hec hc
        omega⟩⟩)

omit [Finite V] in
/-- Distinct missing triangular boundaries cannot cross: the entire boundary
of u lies in a unique colored side of t. This is a combinatorial consequence
of the constancy of the coloring around any vertex outside t. -/
theorem missing_boundary_in_side (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t)
    (hu : MissingTriangle S u) (hne : u ≠ t) :
    ∃! a : ZMod 2, simplexBoundary u ≤ C.side a := by
  have ht := h.1
  have hu3 := hu.1
  have hnt : ¬ u ⊆ t := fun hs => hne (eq_of_subset_of_card_le hs (by omega))
  obtain ⟨v,hvu,hvt⟩ := Finset.not_subset.mp hnt
  have hvS := singleton_in_missing_boundary hu hvu
  obtain ⟨F,hF,hsubF,hcF⟩ := hS.isPure.exists_coface hvS
  let a := C.color F
  have hvA : ({v} : Finset V) ∈ C.side a := (side_mem_iff C a).mpr
    ⟨by simp,F,hF,hcF,rfl,hsubF⟩
  have hvertices : ∀ w ∈ u, ({w} : Finset V) ∈ C.side a := by
    intro w hw
    have he := pair_in_missing_boundary hu hvu hw
    have heA := face_at_interior_vertex C hS a hvt (mem_sup.mpr (Or.inl hvA)) he (by simp)
    exact ((C.side a).isRelLowerSet_faces heA).2 (by simp) (by simp)
  refine ⟨a, ?_, ?_⟩
  · intro s hs
    obtain ⟨hne',hsub⟩ := PreAbstractSimplicialComplex.mem_simplexBoundary.mp hs
    by_cases hst : s ⊆ t
    · apply boundary_le_side C hS h a
      exact PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨hne',
        Finset.ssubset_iff_subset_ne.mpr ⟨hst,fun he => by
          have hec := congrArg Finset.card he
          have hlt := Finset.card_lt_card hsub
          omega⟩⟩
    · obtain ⟨w,hw,hwt⟩ := Finset.not_subset.mp hst
      exact face_at_interior_vertex C hS a hwt (mem_sup.mpr (Or.inl
        (hvertices w (hsub.subset hw)))) (hu.2.1 hs) hw
  · intro b hb
    by_contra hab
    have hvb : ({v} : Finset V) ∈ C.side b := hb
      (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by simp,
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hvu,fun he => by
          have hec := congrArg Finset.card he
          simp [hu3] at hec⟩⟩)
    exact hvt (side_inter_vertex C hS hab hvb hvA)

omit [Finite V] in theorem missing_other_on_side_iff (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2) (hu : MissingTriangle S u) (hne : u ≠ t) :
    MissingTriangle (C.cappedSide a) u ↔ simplexBoundary u ≤ C.side a := by
  have ht := h.1
  have hu3 := hu.1
  constructor
  · intro hm s hs
    have hss := hm.2.1 hs
    rcases mem_sup.mp hss with hl | hr
    · exact hl
    · obtain ⟨hne',hsub⟩ := mem_simplex.mp hr
      apply boundary_le_side C hS h a
      exact PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨hne',
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => by
          have hec := congrArg Finset.card he
          have hlt := Finset.card_lt_card (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hs).2
          omega⟩⟩
  · intro hb
    refine ⟨hu3, fun s hs => mem_sup.mpr (Or.inl (hb hs)), ?_⟩
    intro hn
    rcases (cappedSide_facet_iff C a ht hu3).mp hn with h1 | h2
    · exact hu.2.2 h1.1
    · exact hne h2



omit [Finite V] in
/-- Conversely every missing triangle in a capped side was a distinct old
missing triangle. No new separator can be created by closing the other cut. -/
theorem missing_side_to_sphere (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2)
    (hu : MissingTriangle (C.cappedSide a) u) : MissingTriangle S u ∧ u ≠ t := by
  have hu3 := hu.1
  have ht := h.1
  have hne : u ≠ t := fun he => hu.2.2 (show u ∈ C.cappedSide a from
    he.symm ▸ mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨card_pos.mp (by omega),Finset.Subset.rfl⟩)))
  have hb : PreAbstractSimplicialComplex.simplexBoundary u ≤ S := by
    intro s hs
    exact cappedSide_low_le C h a (hu.2.1 hs)
      (by have := Finset.card_lt_card (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hs).2; omega)
  refine ⟨⟨hu3,hb,?_⟩,hne⟩
  intro hm
  have hcol : C.color u ≠ a := fun ha => hu.2.2
    ((cappedSide_facet_iff C a ht hu3).mpr (Or.inl ⟨hm,ha⟩))
  have hsub : u ⊆ t := by
    intro v hv
    have hvB : ({v} : Finset V) ∈ PreAbstractSimplicialComplex.simplexBoundary u :=
      PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by simp,
        Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv,fun he => by
          have hec := congrArg Finset.card he
          simp [hu3] at hec⟩⟩
    have hvCap := hu.2.1 hvB
    have hvA : ({v} : Finset V) ∈ C.side a := by
      rcases mem_sup.mp hvCap with hl | hr
      · exact hl
      · apply boundary_le_side C hS h a
        obtain ⟨hne',hsub'⟩ := mem_simplex.mp hr
        exact PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨hne',
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub',fun he => by
            have hec := congrArg Finset.card he
            simp [ht] at hec⟩⟩
    have hvOther := (side_mem_iff C (C.color u)).mpr
      ⟨by simp,u,hm,hu3,rfl,singleton_subset_iff.mpr hv⟩
    exact side_inter_vertex C hS hcol hvOther hvA
  exact hne (eq_of_subset_of_card_le hsub (by omega))

omit [Finite V] in
/-- Exact partition of the set of missing triangles under any such split. -/
theorem missing_partition (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) :
    MissingTriangle S u ↔ u = t ∨
      MissingTriangle (C.cappedSide 0) u ∨ MissingTriangle (C.cappedSide 1) u := by
  constructor
  · intro hu
    by_cases he : u = t
    · exact Or.inl he
    · obtain ⟨a,ha,_⟩ := missing_boundary_in_side C hS h hu he
      have hm := (missing_other_on_side_iff C hS h a hu he).mpr ha
      rcases zmod2_one_or_zero a with rfl | rfl
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hm)
  · rintro (rfl | h0 | h1)
    · exact h
    · exact (missing_side_to_sphere C hS h 0 h0).1
    · exact (missing_side_to_sphere C hS h 1 h1).1

omit [Finite V] in theorem missing_partition_disjoint (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) :
    ¬ (MissingTriangle (C.cappedSide 0) u ∧ MissingTriangle (C.cappedSide 1) u) := by
  rintro ⟨h0,h1⟩
  obtain ⟨hu,hne⟩ := missing_side_to_sphere C hS h 0 h0
  obtain ⟨a,_,uniq⟩ := missing_boundary_in_side C hS h hu hne
  have e0 := uniq 0 ((missing_other_on_side_iff C hS h 0 hu hne).mp h0)
  have e1 := uniq 1 ((missing_other_on_side_iff C hS h 1 hu hne).mp h1)
  exact (show (0 : ZMod 2) ≠ 1 by decide) (e0.trans e1.symm)

omit [Finite V] in theorem ball_connected {K : PC V} (hK : K.IsCombinatorialBall 2) :
    IsConnectedComplex K :=
  isAcyclicBelow_two_iff.mp (isAcyclicBelow_of_isConnBelow (R := ℚ)
    (isConnBelow_poly_of_isCombinatorialBall hK 1))

omit [Finite V] in theorem ball_normal {K : PC V} (hK : K.IsCombinatorialBall 2) :
    FacetPaths.IsNormalComplex K 2 := by
  apply FacetPaths.isNormalComplex_of_hasConnectedLinks hK.isPure (ball_connected hK)
  intro σ hσ hc
  have hc1 : σ.card = 1 := by
    have := (K.isRelLowerSet_faces hσ).1.card_pos
    omega
  rcases PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.link_isCombinatorialSphere_or_isCombinatorialBall
    hK hσ (by omega) with hl | hl
  · have hl' : (link K σ).IsCombinatorialSphere 1 := by simpa [hc1] using hl
    exact isAcyclicBelow_two_iff.mp (isAcyclicBelow_of_isConnBelow (R := ℚ)
      (isConnBelow_poly_of_isCombinatorialSphere hl'))
  · exact isAcyclicBelow_two_iff.mp (isAcyclicBelow_of_isConnBelow (R := ℚ)
      (isConnBelow_poly_of_isCombinatorialBall hl 1))

omit [Finite V] in theorem ball_dual_path {K : PC V} (hK : K.IsCombinatorialBall 2)
    (F G : {s : Finset V // s ∈ K ∧ s.card = 3}) :
    Relation.ReflTransGen (fun x y : {s : Finset V // s ∈ K ∧ s.card = 3} =>
      RidgeAdjacent 2 x.1 y.1) F G := by
  have hn := ball_normal hK
  let f : {A : {s : Finset V // s ∈ K ∧ s.card = 2+1} // (∅ : Finset V) ⊆ A.1} :=
    ⟨F,empty_subset _⟩
  let g : {A : {s : Finset V // s ∈ K ∧ s.card = 2+1} // (∅ : Finset V) ⊆ A.1} :=
    ⟨G,empty_subset _⟩
  have hp := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hn.2 ∅ empty_mem_augFaces f g)
  have hkey : ∀ z : {A : {s : Finset V // s ∈ K ∧ s.card = 2+1} // (∅ : Finset V) ⊆ A.1},
      Relation.ReflTransGen ((FacetPaths.dualGraph K 2).induce {A | (∅ : Finset V) ⊆ A.1}).Adj f z →
      Relation.ReflTransGen (fun x y : {s : Finset V // s ∈ K ∧ s.card = 3} =>
      RidgeAdjacent 2 x.1 y.1) F z.1 := by
    intro z hz
    induction hz with
    | refl => exact .refl
    | @tail x y hp hadj ih =>
      apply ih.tail
      have hcard : (x.1.1 ∩ y.1.1).card = 2 := hadj
      apply ridgeAdjacent_iff_card_inter.mpr
      exact ⟨fun he => by rw [he,inter_self,y.1.2.2] at hcard; omega,hcard⟩
  exact hkey g hp

/-- Across the side of t not containing the boundary of u, the u-coloring
is constant on every facet. This proves the actual noncrossing relation. -/
theorem color_constant_on_opposite_side (C : TriangleColoring S t) (D : TriangleColoring S u)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t)
    {a b : ZMod 2} (hab : a ≠ b) (hu : simplexBoundary u ≤ C.side a) (hu3 : u.card = 3)
    {F G : Finset V} (hF : F ∈ C.side b ∧ F.card = 3)
    (hG : G ∈ C.side b ∧ G.card = 3) :
    D.color F = D.color G := by
  let A : {s : Finset V // s ∈ C.side b ∧ s.card = 3} := ⟨F,hF⟩
  let B : {s : Finset V // s ∈ C.side b ∧ s.card = 3} := ⟨G,hG⟩
  have hp := ball_dual_path (side_ball C hS h b) A B
  have hstep : ∀ x y : {s : Finset V // s ∈ C.side b ∧ s.card = 3},
      RidgeAdjacent 2 x.1 y.1 → D.color x.1 = D.color y.1 := by
    intro x y hadj
    obtain ⟨hc,hne,hinc⟩ := adjacent_incident_pair hS
      ⟨side_le C b x.2.1,x.2.2⟩ ⟨side_le C b y.2.1,y.2.2⟩ hadj
    have hx := ((side_facet_iff C b x.2.2).mp x.2.1).2
    have hy := ((side_facet_iff C b y.2.2).mp y.2.1).2
    have hrnt : ¬ x.1 ∩ y.1 ⊆ t := by
      have hxinc : x.1 ∈ S.incidentFacets 2 (x.1 ∩ y.1) := by rw [hinc]; simp
      have hyinc : y.1 ∈ S.incidentFacets 2 (x.1 ∩ y.1) := by rw [hinc]; simp
      exact (edge_color_xor C hS hc hxinc hyinc hne).mp (hx.trans hy.symm)
    have hrnu : ¬ x.1 ∩ y.1 ⊆ u := by
      intro hrsub
      have hrB : x.1 ∩ y.1 ∈ C.side b :=
        ((C.side b).isRelLowerSet_faces x.2.1).2 inter_subset_left (card_pos.mp (by omega))
      have hrA : x.1 ∩ y.1 ∈ C.side a := hu
        (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨card_pos.mp (by omega),
          Finset.ssubset_iff_subset_ne.mpr ⟨hrsub,fun he => by
            have := congrArg Finset.card he; omega⟩⟩)
      have hm : x.1 ∩ y.1 ∈ C.side a ⊓ C.side b := PreAbstractSimplicialComplex.mem_inf.mpr ⟨hrA,hrB⟩
      rw [side_intersection C hS h hab] at hm
      exact hrnt (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hm).2.subset
    have hD := D.edge_rule (x.1 ∩ y.1) x.1 y.1 hc hne hinc
    rw [ite_eq_right hrnu] at hD
    exact (zmod2_same_iff_sum_zero _ _).mpr hD
  have hkey : ∀ x : {s : Finset V // s ∈ C.side b ∧ s.card = 3},
      Relation.ReflTransGen (fun x y : {s : Finset V // s ∈ C.side b ∧ s.card = 3}
      => RidgeAdjacent 2 x.1 y.1) A x → D.color A.1 = D.color x.1 := by
    intro x hp
    induction hp with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  exact hkey B hp

/-- The family of rooted-away sides of all missing triangular faces is
laminar on the actual triangle facets: no partially overlapping pair. -/
theorem rooted_sides_laminar (C : TriangleColoring S t) (D : TriangleColoring S u)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (hu : MissingTriangle S u)
    (hne : u ≠ t) {R : Finset V} (hR : R ∈ S ∧ R.card = 3)
    (hC : C.color R = 0) (hD : D.color R = 0) :
    C.side 1 ≤ D.side 1 ∨ D.side 1 ≤ C.side 1 ∨ C.side 1 ⊓ D.side 1 ≤ simplexBoundary t := by
  obtain ⟨a,ha,_⟩ := missing_boundary_in_side C hS h hu hne
  rcases zmod2_one_or_zero a with rfl | rfl
  · -- u lies on the root side of t; the entire other side has one D color.
    have hball := side_ball C hS h 1
    have hnon := hball.ne_bot
    obtain ⟨v,hv⟩ := exists_singleton_mem_of_ne_bot hnon
    obtain ⟨F,hF,_,hcF⟩ := (side_pure C 1).exists_coface hv
    have hconst : ∀ G ∈ C.side 1, G.card = 3 → D.color G = D.color F :=
      fun G hG hcG => color_constant_on_opposite_side C D hS h (by decide : (0:ZMod 2) ≠ 1)
        ha hu.1 ⟨hG,hcG⟩ ⟨hF,hcF⟩
    rcases zmod2_one_or_zero (D.color F) with h0 | h1
    · right; right
      intro s hs
      obtain ⟨hsC,hsD⟩ := PreAbstractSimplicialComplex.mem_inf.mp hs
      obtain ⟨hne',G,hG,hcG,hcol,hsub⟩ := (side_mem_iff D 1).mp hsD
      have hG0 : C.color G = 0 := by
        rcases zmod2_one_or_zero (C.color G) with h0' | h1'
        · exact h0'
        · have hG1 := (side_facet_iff C 1 hcG).mpr ⟨hG,h1'⟩
          exact False.elim ((show (1 : ZMod 2) ≠ 0 by decide)
            (hcol.symm.trans ((hconst G hG1 hcG).trans h0)))
      have hs0 := (side_mem_iff C 0).mpr ⟨hne',G,hG,hcG,hG0,hsub⟩
      have hi : s ∈ C.side 0 ⊓ C.side 1 := PreAbstractSimplicialComplex.mem_inf.mpr ⟨hs0,hsC⟩
      rw [side_intersection C hS h (by decide : (0 : ZMod 2) ≠ 1)] at hi
      exact hi
    · left
      intro s hs
      obtain ⟨hne',G,hG,hcG,hcol,hsub⟩ := (side_mem_iff C 1).mp hs
      have hG1 := (side_facet_iff C 1 hcG).mpr ⟨hG,hcol⟩
      exact (side_mem_iff D 1).mpr ⟨hne',G,hG,hcG,(hconst G hG1 hcG).trans h1,hsub⟩
  · -- u lies on the nonroot side of t; the opposite side contains R.
    right; left
    have hR0 := (side_facet_iff C 0 hR.2).mpr ⟨hR.1,hC⟩
    intro s hs
    obtain ⟨hne',G,hG,hcG,hcol,hsub⟩ := (side_mem_iff D 1).mp hs
    have hG1 : C.color G = 1 := by
      rcases zmod2_one_or_zero (C.color G) with h0' | h1'
      · have hG0 := (side_facet_iff C 0 hcG).mpr ⟨hG,h0'⟩
        have he := color_constant_on_opposite_side C D hS h (by decide : (1:ZMod 2) ≠ 0)
          ha hu.1 ⟨hG0,hcG⟩ ⟨hR0,hR.2⟩
        exact False.elim ((show (1 : ZMod 2) ≠ 0 by decide) (hcol.symm.trans (he.trans hD)))
      · exact h1'
    exact (side_mem_iff C 1).mpr ⟨hne',G,hG,hcG,hG1,hsub⟩

#print axioms side_ball
#print axioms missing_partition
#print axioms missing_partition_disjoint
#print axioms ball_dual_path
#print axioms rooted_sides_laminar

end RandomThresholds.PlanarEnumeration
