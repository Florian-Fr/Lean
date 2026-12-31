import RandomThresholds.PlanarEnumerationSeparator
import TopComb.PolyhedralSpheres.LowDimensions
import TopComb.TriangulatedSurfaces.Classification
import TopComb.StrictImplications.TwoDimensional
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall

namespace RandomThresholds.PlanarEnumeration

open Finset Set PreAbstractSimplicialComplex
open TopComb TopComb.TriangulatedSurfaces TopComb.Pseudomanifold
open PaperLib.PreAbstractSimplicialComplex

variable {V : Type} [LinearOrder V] [Finite V] {S : PC V} {t : Finset V}

def TriangleColoring.side (C : TriangleColoring S t) (a : ZMod 2) : PC V where
  faces := {s | s.Nonempty ∧ ∃ F ∈ S, F.card = 3 ∧ C.color F = a ∧ s ⊆ F}
  isRelLowerSet_faces := by
    rintro s ⟨hne,F,hF,hc,ha,hsub⟩
    exact ⟨hne, fun r hrs hrne => ⟨hrne,F,hF,hc,ha,hrs.trans hsub⟩⟩

def TriangleColoring.cappedSide (C : TriangleColoring S t) (a : ZMod 2) : PC V :=
  C.side a ⊔ simplex t

omit [Finite V] in theorem side_mem_iff (C : TriangleColoring S t) (a : ZMod 2) {s : Finset V} :
    s ∈ C.side a ↔ s.Nonempty ∧ ∃ F ∈ S, F.card = 3 ∧ C.color F = a ∧ s ⊆ F := Iff.rfl

omit [Finite V] in theorem side_le (C : TriangleColoring S t) (a : ZMod 2) : C.side a ≤ S := by
  intro s hs
  obtain ⟨hne,F,hF,_,_,hsub⟩ := (side_mem_iff C a).mp hs
  exact (S.isRelLowerSet_faces hF).2 hsub hne

omit [Finite V] in theorem side_pure (C : TriangleColoring S t) (a : ZMod 2) :
    (C.side a).IsPure 2 := by
  rw [isPure_iff]
  intro s hs
  obtain ⟨hne,F,hF,hc,ha,hsub⟩ := (side_mem_iff C a).mp hs
  exact ⟨F,(side_mem_iff C a).mpr ⟨card_pos.mp (by omega),F,hF,hc,ha,Finset.Subset.rfl⟩,hsub,hc⟩

omit [Finite V] in theorem side_facet_iff (C : TriangleColoring S t) (a : ZMod 2)
    {F : Finset V} (hF : F.card = 3) :
    F ∈ C.side a ↔ F ∈ S ∧ C.color F = a := by
  rw [side_mem_iff]
  constructor
  · rintro ⟨_,G,hG,hc,ha,hsub⟩
    have he := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨he ▸ hG, he ▸ ha⟩
  · rintro ⟨hm,ha⟩
    exact ⟨card_pos.mp (by omega),F,hm,hF,ha,Finset.Subset.rfl⟩

omit [Finite V] in theorem cappedSide_facet_iff (C : TriangleColoring S t) (a : ZMod 2)
    (ht : t.card = 3) {F : Finset V} (hF : F.card = 3) :
    F ∈ C.cappedSide a ↔ (F ∈ S ∧ C.color F = a) ∨ F = t := by
  rw [TriangleColoring.cappedSide,mem_sup,side_facet_iff C a hF,mem_simplex]
  refine or_congr_right ⟨fun h => eq_of_subset_of_card_le h.2 (by omega),
    fun h => h ▸ ⟨card_pos.mp (by omega),Finset.Subset.rfl⟩⟩

omit [Finite V] in theorem cappedSide_pure (C : TriangleColoring S t) (a : ZMod 2)
    (ht : t.card = 3) : (C.cappedSide a).IsPure 2 := by
  rw [isPure_iff]
  intro s hs
  rcases mem_sup.mp hs with hl | hr
  · obtain ⟨F,hF,hsub,hc⟩ := (side_pure C a).exists_coface hl
    exact ⟨F, mem_sup.mpr (Or.inl hF),hsub,hc⟩
  · obtain ⟨hne,hsub⟩ := mem_simplex.mp hr
    exact ⟨t,mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨hne.mono hsub,Finset.Subset.rfl⟩)),hsub,ht⟩

omit [Finite V] in theorem all_sphere_edges {r : Finset V} (hS : S.IsCombinatorialSphere 2)
    (hr : r ∈ S) (hc : r.card = 2) :
    ∃ F G : Finset V, F ≠ G ∧ S.incidentFacets 2 r = {F,G} := by
  have h2 := (isClosedWeakPseudomanifold_iff_encard.mp hS.isClosedWeakPseudomanifold).2
    r (isRidge_iff.mpr ⟨hr,hc⟩)
  exact Set.encard_eq_two.mp h2

omit [Finite V] in theorem incident_pair_of_two (hS : S.IsCombinatorialSphere 2)
    {r F G : Finset V} (hc : r.card = 2)
    (hF : F ∈ S.incidentFacets 2 r) (hG : G ∈ S.incidentFacets 2 r) (hne : F ≠ G) :
    S.incidentFacets 2 r = {F,G} := by
  have hFm := mem_incidentFacets_iff.mp hF
  have hr := (S.isRelLowerSet_faces hFm.1).2 hFm.2.1 (card_pos.mp (by omega))
  obtain ⟨X,Y,hXY,hEq⟩ := all_sphere_edges hS hr hc
  have h1 : F = X ∨ F = Y := by rw [hEq] at hF; simpa using hF
  have h2 : G = X ∨ G = Y := by rw [hEq] at hG; simpa using hG
  rcases h1 with h | h <;> rcases h2 with j | j
  · exact False.elim (hne (h.trans j.symm))
  · exact hEq.trans (by rw [h,j])
  · exact hEq.trans (by rw [h,j,Set.pair_comm])
  · exact False.elim (hne (h.trans j.symm))

theorem zmod2_one_or_zero (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_same_iff_sum_zero (x y : ZMod 2) : x = y ↔ x+y=0 := by
  rcases zmod2_one_or_zero x with rfl | rfl <;>
    rcases zmod2_one_or_zero y with rfl | rfl <;> decide

theorem zmod2_other (a x y : ZMod 2) (h : x+y=1) : (x=a) ↔ y≠a := by
  revert h
  rcases zmod2_one_or_zero a with rfl | rfl <;>
    rcases zmod2_one_or_zero x with rfl | rfl <;>
    rcases zmod2_one_or_zero y with rfl | rfl <;> decide

omit [Finite V] in theorem edge_color_xor (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) {r F G : Finset V} (hc : r.card = 2)
    (hF : F ∈ S.incidentFacets 2 r) (hG : G ∈ S.incidentFacets 2 r) (hne : F ≠ G) :
    (C.color F = C.color G) ↔ ¬ r ⊆ t := by
  have hinc := incident_pair_of_two hS hc hF hG hne
  rw [zmod2_same_iff_sum_zero,C.edge_rule r F G hc hne hinc]
  split_ifs <;> simp_all

omit [Finite V] in theorem boundary_edge_in_both_sides (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t)
    (a : ZMod 2) {r : Finset V} (hc : r.card = 2) (hsub : r ⊆ t) :
    r ∈ C.side a := by
  have hr : r ∈ S := h.2.1 (mem_simplexBoundary.mpr ⟨card_pos.mp (by omega),
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => by have := congrArg Finset.card he; have := h.1; omega⟩⟩)
  obtain ⟨F,G,hne,hinc⟩ := all_sphere_edges hS hr hc
  have hF : F ∈ S.incidentFacets 2 r := by rw [hinc]; simp
  have hG : G ∈ S.incidentFacets 2 r := by rw [hinc]; simp
  have hx := C.edge_rule r F G hc hne hinc
  rw [ite_eq_left hsub] at hx
  by_cases hf : C.color F = a
  · obtain ⟨hFm,hsubF,hcF⟩ := mem_incidentFacets_iff.mp hF
    exact (side_mem_iff C a).mpr ⟨card_pos.mp (by omega),F,hFm,hcF,hf,hsubF⟩
  · have hg : C.color G = a := by
      by_contra hng
      exact hf ((zmod2_other a _ _ hx).mpr hng)
    obtain ⟨hGm,hsubG,hcG⟩ := mem_incidentFacets_iff.mp hG
    exact (side_mem_iff C a).mpr ⟨card_pos.mp (by omega),G,hGm,hcG,hg,hsubG⟩

omit [Finite V] in
/-- All faces of the triangular boundary lie on each side. -/
theorem boundary_le_side (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2) :
    simplexBoundary t ≤ C.side a := by
  intro s hs
  obtain ⟨hne,hsub⟩ := mem_simplexBoundary.mp hs
  have ht := h.1
  have hcard : s.card ≤ 2 := by have := Finset.card_lt_card hsub; omega
  by_cases hc : s.card = 2
  · exact boundary_edge_in_both_sides C hS h a hc hsub.subset
  · have hc1 : s.card = 1 := by have := hne.card_pos; omega
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc1
    have hv : v ∈ t := hsub.subset (mem_singleton_self v)
    have hne' : (t.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv]; omega)
    obtain ⟨w,hw⟩ := hne'
    have hw' := mem_erase.mp hw
    have hr : ({v,w} : Finset V) ∈ C.side a := boundary_edge_in_both_sides C hS h a
      (Finset.card_pair hw'.1.symm) (insert_subset hv (singleton_subset_iff.mpr hw'.2))
    exact ((C.side a).isRelLowerSet_faces hr).2 (by simp) (by simp)

omit [Finite V] in theorem cappedSide_incident_iff (C : TriangleColoring S t)
    (a : ZMod 2) (ht : t.card = 3) {r F : Finset V} :
    F ∈ (C.cappedSide a).incidentFacets 2 r ↔
      (F ∈ S.incidentFacets 2 r ∧ C.color F = a) ∨ (F = t ∧ r ⊆ t) := by
  rw [mem_incidentFacets_iff]
  constructor
  · rintro ⟨hm, hsub, hc⟩
    rcases (cappedSide_facet_iff C a ht hc).mp hm with ⟨hs,ha⟩ | he
    · exact Or.inl ⟨mem_incidentFacets_iff.mpr ⟨hs,hsub,hc⟩,ha⟩
    · exact Or.inr ⟨he,he ▸ hsub⟩
  · rintro (⟨hF,ha⟩ | ⟨rfl,hsub⟩)
    · obtain ⟨hm, hsub, hc⟩ := mem_incidentFacets_iff.mp hF
      exact ⟨(cappedSide_facet_iff C a ht hc).mpr (Or.inl ⟨hm,ha⟩),hsub,hc⟩
    · exact ⟨(cappedSide_facet_iff C a ht ht).mpr (Or.inr rfl),hsub,ht⟩

omit [Finite V] in
/-- Both capped color classes are genuine closed weak 2-pseudomanifolds. -/
theorem cappedSide_closedWeak (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2) :
    (C.cappedSide a).IsClosedWeakPseudomanifold 2 := by
  have ht := h.1
  refine isClosedWeakPseudomanifold_iff_encard.mpr ⟨cappedSide_pure C a ht,?_⟩
  intro r hr
  obtain ⟨hm,hc⟩ := isRidge_iff.mp hr
  have hrS : r ∈ S := by
    rcases mem_sup.mp hm with hl | hr
    · exact side_le C a hl
    · obtain ⟨hne,hsub⟩ := mem_simplex.mp hr
      apply h.2.1
      exact mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun he => by have := congrArg Finset.card he; omega⟩⟩
  obtain ⟨F,G,hne,hinc⟩ := all_sphere_edges hS hrS hc
  have hF : F ∈ S.incidentFacets 2 r := by rw [hinc]; simp
  have hG : G ∈ S.incidentFacets 2 r := by rw [hinc]; simp
  have hFnt : F ≠ t := fun he => h.2.2 (he ▸ (mem_incidentFacets_iff.mp hF).1)
  have hGnt : G ≠ t := fun he => h.2.2 (he ▸ (mem_incidentFacets_iff.mp hG).1)
  have hx := C.edge_rule r F G hc hne hinc
  by_cases hsub : r ⊆ t
  · rw [ite_eq_left hsub] at hx
    by_cases hf : C.color F = a
    · have hg : C.color G ≠ a := (zmod2_other a _ _ hx).mp hf
      apply Set.encard_eq_two.mpr ⟨F,t,hFnt,?_⟩
      ext Q
      rw [cappedSide_incident_iff C a ht,hinc]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hsub,and_true]
      constructor
      · rintro (⟨rfl | rfl,hc'⟩ | rfl)
        · exact Or.inl rfl
        · exact False.elim (hg hc')
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl,hf⟩
        · exact Or.inr rfl
    · have hg : C.color G = a := by
        by_contra hng
        exact hf ((zmod2_other a _ _ hx).mpr hng)
      apply Set.encard_eq_two.mpr ⟨G,t,hGnt,?_⟩
      ext Q
      rw [cappedSide_incident_iff C a ht,hinc]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hsub,and_true]
      constructor
      · rintro (⟨rfl | rfl,hc'⟩ | rfl)
        · exact False.elim (hf hc')
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inr rfl,hg⟩
        · exact Or.inr rfl
  · rw [ite_eq_right hsub] at hx
    have he := (zmod2_same_iff_sum_zero _ _).mpr hx
    obtain ⟨Q,hQ,hsubQ,hQc⟩ := (cappedSide_pure C a ht).exists_coface hm
    have hincQ : Q ∈ (C.cappedSide a).incidentFacets 2 r :=
      mem_incidentFacets_iff.mpr ⟨hQ,hsubQ,hQc⟩
    have hf : C.color F = a := by
      rcases (cappedSide_incident_iff C a ht).mp hincQ with ⟨hh,hcol⟩ | hh
      · rw [hinc] at hh
        rcases Set.mem_insert_iff.mp hh with rfl | hh
        · exact hcol
        · obtain rfl := Set.mem_singleton_iff.mp hh
          exact he.trans hcol
      · exact False.elim (hsub hh.2)
    have hg := he.symm.trans hf
    apply Set.encard_eq_two.mpr ⟨F,G,hne,?_⟩
    ext Q
    rw [cappedSide_incident_iff C a ht,hinc]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hsub,and_false,or_false]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl,hf⟩
      · exact ⟨Or.inr rfl,hg⟩

#print axioms boundary_le_side
#print axioms cappedSide_closedWeak



omit [Finite V] in theorem link_insert_triangle {K : PC V} {v : V} {r : Finset V}
    (hr : r ∈ link K {v}) (hc : r.card = 2) :
    insert v r ∈ K ∧ (insert v r).card = 3 := by
  obtain ⟨hv,hm⟩ := (mem_link_singleton (card_pos.mp (by omega))).mp hr
  exact ⟨hm,by rw [card_insert_of_notMem hv,hc]⟩

omit [Finite V] in theorem link_erase_triangle {K : PC V} {v : V} {F : Finset V}
    (hF : F ∈ K) (hc : F.card = 3) (hv : v ∈ F) :
    F.erase v ∈ link K {v} ∧ (F.erase v).card = 2 := by
  have hc' : (F.erase v).card = 2 := by rw [card_erase_of_mem hv,hc]
  refine ⟨(mem_link_singleton (card_pos.mp (by omega))).mpr ⟨notMem_erase _ _,?_⟩,hc'⟩
  rwa [insert_erase hv]

omit [Finite V] in
/-- Away from the missing triangle, every incident triangle at a vertex
has the same color. This uses the actual cyclic link of that vertex. -/
theorem color_const_at_interior_vertex (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) {v : V} (hv : v ∉ t)
    {F G : Finset V} (hF : F ∈ S) (hG : G ∈ S)
    (hcF : F.card = 3) (hcG : G.card = 3) (hvF : v ∈ F) (hvG : v ∈ G) :
    C.color F = C.color G := by
  have hvS : ({v} : Finset V) ∈ S :=
    (S.isRelLowerSet_faces hF).2 (singleton_subset_iff.mpr hvF) (by simp)
  have hL : (link S {v}).IsCombinatorialSphere 1 := by
    simpa using hS.link_isCombinatorialSphere hvS (by simp)
  let A : {r : Finset V // r ∈ link S {v} ∧ r.card = 2} :=
    ⟨F.erase v,link_erase_triangle hF hcF hvF⟩
  let B : {r : Finset V // r ∈ link S {v} ∧ r.card = 2} :=
    ⟨G.erase v,link_erase_triangle hG hcG hvG⟩
  have hpath : Relation.ReflTransGen
      (fun x y : {r : Finset V // r ∈ link S {v} ∧ r.card = 2} => RidgeAdjacent 1 x.1 y.1) A B :=
    (isPseudomanifold_iff.mp hL.isPseudomanifold).2 A B
  have hstep : ∀ x y : {r : Finset V // r ∈ link S {v} ∧ r.card = 2},
      RidgeAdjacent 1 x.1 y.1 → C.color (insert v x.1) = C.color (insert v y.1) := by
    intro x y hxy
    obtain ⟨hn,hcard⟩ := (ridgeAdjacent_def 1 x.1 y.1).mp hxy
    have he : (x.1 ∩ y.1).card = 1 := by
      simpa only [← Finset.coe_inter, Set.ncard_coe_finset] using hcard
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp he
    have hu1 : u ∈ x.1 ∩ y.1 := hu ▸ mem_singleton_self u
    have hu2 := mem_inter.mp hu1
    have hvx := ((mem_link_singleton (card_pos.mp (by have := x.2.2; omega))).mp x.2.1).1
    have hvy := ((mem_link_singleton (card_pos.mp (by have := y.2.2; omega))).mp y.2.1).1
    have hvu : v ≠ u := fun h => hvx (h ▸ hu2.1)
    let r : Finset V := {v,u}
    have hr : r.card = 2 := Finset.card_pair hvu
    have hxF := link_insert_triangle x.2.1 x.2.2
    have hyG := link_insert_triangle y.2.1 y.2.2
    have hix : insert v x.1 ∈ S.incidentFacets 2 r := mem_incidentFacets_iff.mpr
      ⟨hxF.1,insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hu2.1)),hxF.2⟩
    have hiy : insert v y.1 ∈ S.incidentFacets 2 r := mem_incidentFacets_iff.mpr
      ⟨hyG.1,insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hu2.2)),hyG.2⟩
    have hineq : insert v x.1 ≠ insert v y.1 := by
      intro h'
      exact hn (by simpa [erase_insert hvx,erase_insert hvy] using congrArg (fun z : Finset V => z.erase v) h')
    exact (edge_color_xor C hS hr hix hiy hineq).mpr (fun hsub => hv (hsub (by simp [r])))
  have hkey : ∀ Z : {r : Finset V // r ∈ link S {v} ∧ r.card = 2},
      Relation.ReflTransGen
        (fun x y : {r : Finset V // r ∈ link S {v} ∧ r.card = 2} => RidgeAdjacent 1 x.1 y.1) A Z →
      C.color (insert v A.1) = C.color (insert v Z.1) := by
    intro Z hp
    induction hp with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  have he := hkey B hpath
  change C.color (insert v (F.erase v)) = C.color (insert v (G.erase v)) at he
  rwa [insert_erase hvF,insert_erase hvG] at he

omit [Finite V] in
/-- A vertex outside t cannot be incident to both colors. -/
theorem side_inter_vertex (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) {a b : ZMod 2} (hab : a ≠ b) {v : V}
    (ha : ({v} : Finset V) ∈ C.side a) (hb : ({v} : Finset V) ∈ C.side b) :
    v ∈ t := by
  by_contra hv
  obtain ⟨_,F,hF,hcF,hca,hvF⟩ := (side_mem_iff C a).mp ha
  obtain ⟨_,G,hG,hcG,hcb,hvG⟩ := (side_mem_iff C b).mp hb
  exact hab (hca.symm.trans ((color_const_at_interior_vertex C hS hv hF hG hcF hcG
    (singleton_subset_iff.mp hvF) (singleton_subset_iff.mp hvG)).trans hcb))

omit [Finite V] in
/-- The two side complexes meet exactly in the three boundary edges and
their vertices. -/
theorem side_intersection (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) {a b : ZMod 2} (hab : a ≠ b) :
    C.side a ⊓ C.side b = simplexBoundary t := by
  apply SetLike.ext
  intro s
  constructor
  · rintro hs
    obtain ⟨ha,hb⟩ := mem_inf.mp hs
    have hne := ((C.side a).isRelLowerSet_faces ha).1
    have hsub : s ⊆ t := by
      intro v hv
      exact side_inter_vertex C hS hab
        (((C.side a).isRelLowerSet_faces ha).2 (singleton_subset_iff.mpr hv) (by simp))
        (((C.side b).isRelLowerSet_faces hb).2 (singleton_subset_iff.mpr hv) (by simp))
    exact mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun he => h.2.2 (side_le C a (show t ∈ C.side a from he ▸ ha))⟩⟩
  · intro hs
    exact mem_inf.mpr ⟨boundary_le_side C hS h a hs,boundary_le_side C hS h b hs⟩

omit [Finite V] in
/-- The sides together cover every face of the sphere. -/
theorem side_union (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) : C.side 0 ⊔ C.side 1 = S := by
  apply le_antisymm (sup_le (side_le C 0) (side_le C 1))
  intro s hs
  obtain ⟨F,hF,hsub,hc⟩ := hS.isPure.exists_coface hs
  rcases zmod2_one_or_zero (C.color F) with h0 | h1
  · exact mem_sup.mpr (Or.inl ((side_mem_iff C 0).mpr
      ⟨(S.isRelLowerSet_faces hs).1,F,hF,hc,h0,hsub⟩))
  · exact mem_sup.mpr (Or.inr ((side_mem_iff C 1).mpr
      ⟨(S.isRelLowerSet_faces hs).1,F,hF,hc,h1,hsub⟩))

#print axioms color_const_at_interior_vertex
#print axioms side_intersection
#print axioms side_union


omit [Finite V] in
/-- All faces of dimension at most one in a capped side were already in S. -/
theorem cappedSide_low_le (C : TriangleColoring S t)
    (h : MissingTriangle S t) (a : ZMod 2) {s : Finset V}
    (hs : s ∈ C.cappedSide a) (hc : s.card ≤ 2) : s ∈ S := by
  rcases mem_sup.mp hs with hl | hr
  · exact side_le C a hl
  · obtain ⟨hne,hsub⟩ := mem_simplex.mp hr
    exact h.2.1 (mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun he => by have := congrArg Finset.card he; have := h.1; omega⟩⟩)

omit [Finite V] in
/-- Every old simplex touching an interior vertex of a capped side already
belongs to that side. -/
theorem face_at_interior_vertex (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (a : ZMod 2) {v : V} (hv : v ∉ t)
    (hvA : ({v} : Finset V) ∈ C.cappedSide a) {s : Finset V} (hs : s ∈ S) (hvs : v ∈ s) :
    s ∈ C.side a := by
  have hvA' : ({v} : Finset V) ∈ C.side a := by
    rcases mem_sup.mp hvA with h1 | h2
    · exact h1
    · exact False.elim (hv ((mem_simplex.mp h2).2 (by simp)))
  obtain ⟨_,F,hF,hcF,hcol,hsubF⟩ := (side_mem_iff C a).mp hvA'
  obtain ⟨G,hG,hsubG,hcG⟩ := hS.isPure.exists_coface hs
  have he := color_const_at_interior_vertex C hS hv hF hG hcF hcG
    (singleton_subset_iff.mp hsubF) (hsubG hvs)
  exact (side_mem_iff C a).mpr
    ⟨(S.isRelLowerSet_faces hs).1,G,hG,hcG,he.symm.trans hcol,hsubG⟩

omit [Finite V] in
/-- A root joined to every vertex by an edge path certifies connectivity. -/
theorem connected_from_root {K : PC V} {v : V}
    (hv : ({v} : Finset V) ∈ K)
    (hp : ∀ w, ({w} : Finset V) ∈ K →
      Relation.ReflTransGen (fun x y => ({x,y} : Finset V) ∈ K) v w) :
    IsConnectedComplex K := by
  let : Std.Symm (fun x y => ({x,y} : Finset V) ∈ K) :=
    ⟨fun x y h => by rwa [Finset.pair_comm]⟩
  exact ⟨⟨v,hv⟩,fun x y hx hy => (Std.Symm.symm _ _ (hp x hx)).trans (hp y hy)⟩

omit [Finite V] in theorem cappedSide_connected (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2) :
    IsConnectedComplex (C.cappedSide a) := by
  let A := C.cappedSide a
  have hSn := IsCombinatorialSphere.isConnectedComplex (by decide) hS
  have ht := h.1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < t.card by omega)
  have hvA : ({v} : Finset V) ∈ A := mem_sup.mpr (Or.inr
    (mem_simplex.mpr ⟨by simp,singleton_subset_iff.mpr hv⟩))
  have hvS := cappedSide_low_le C h a hvA (by simp)
  apply connected_from_root hvA
  intro w hw
  have hwS := cappedSide_low_le C h a hw (by simp)
  have hp := hSn.2 v w hvS hwS
  have hkey : ∀ z, Relation.ReflTransGen (fun x y => ({x,y} : Finset V) ∈ S) v z →
      ({z} : Finset V) ∈ A →
      Relation.ReflTransGen (fun x y => ({x,y} : Finset V) ∈ A) v z := by
    intro z hp
    induction hp with
    | refl => exact fun _ => .refl
    | @tail x y hp hxy ih =>
      intro hy
      by_cases hyt : y ∈ t
      · exact Relation.ReflTransGen.single (mem_sup.mpr (Or.inr
          (mem_simplex.mpr ⟨by simp,insert_subset hv (singleton_subset_iff.mpr hyt)⟩)))
      · have he := face_at_interior_vertex C hS a hyt hy hxy (by simp)
        have heA : ({x,y} : Finset V) ∈ A := mem_sup.mpr (Or.inl he)
        have hxA : ({x} : Finset V) ∈ A :=
          (A.isRelLowerSet_faces heA).2 (by simp) (by simp)
        exact (ih hxA).tail heA
  exact hkey w hp hw

omit [Finite V] in
/-- The link at an interior vertex is unchanged by cutting and capping. -/
theorem cappedSide_link_interior (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (a : ZMod 2) {v : V} (hv : v ∉ t)
    (hvA : ({v} : Finset V) ∈ C.cappedSide a) :
    link (C.cappedSide a) {v} = link S {v} := by
  apply SetLike.ext
  intro r
  constructor
  · intro hr
    have hne := ((link (C.cappedSide a) {v}).isRelLowerSet_faces hr).1
    obtain ⟨hn,hm⟩ := (mem_link_singleton hne).mp hr
    apply (mem_link_singleton hne).mpr
    refine ⟨hn,?_⟩
    rcases mem_sup.mp hm with h1 | h2
    · exact side_le C a h1
    · exact False.elim (hv ((mem_simplex.mp h2).2 (by simp)))
  · intro hr
    have hne := ((link S {v}).isRelLowerSet_faces hr).1
    obtain ⟨hn,hm⟩ := (mem_link_singleton hne).mp hr
    exact (mem_link_singleton hne).mpr ⟨hn,mem_sup.mpr (Or.inl
      (face_at_interior_vertex C hS a hv hvA hm (by simp)))⟩

omit [Finite V] in
/-- Each vertex of a capped-side link was already a vertex of the old link. -/
theorem cappedSide_link_vertex_le (C : TriangleColoring S t)
    (h : MissingTriangle S t) (a : ZMod 2) {v u : V}
    (hu : ({u} : Finset V) ∈ link (C.cappedSide a) {v}) :
    ({u} : Finset V) ∈ link S {v} := by
  obtain ⟨hne,hm⟩ := (mem_link_singleton (singleton_nonempty u)).mp hu
  exact (mem_link_singleton (singleton_nonempty u)).mpr ⟨hne,
    cappedSide_low_le C h a hm (by simpa using card_insert_le v ({u} : Finset V))⟩

omit [Finite V] in theorem cappedSide_link_connected (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2)
    {v : V} (hv : ({v} : Finset V) ∈ C.cappedSide a) :
    IsConnectedComplex (link (C.cappedSide a) {v}) := by
  have hvS := cappedSide_low_le C h a hv (by simp)
  have hL : (link S {v}).IsCombinatorialSphere 1 := by
    simpa using hS.link_isCombinatorialSphere hvS (by simp)
  have hconn := IsCombinatorialSphere.isConnectedComplex (by decide) hL
  by_cases hvt : v ∈ t
  · let L := link (C.cappedSide a) {v}
    have ht := h.1
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (t.erase v).card by rw [card_erase_of_mem hvt]; omega)
    obtain ⟨huv,hut⟩ := mem_erase.mp hu
    have huL : ({u} : Finset V) ∈ L := (mem_link_singleton (singleton_nonempty u)).mpr
      ⟨by simpa using huv.symm,mem_sup.mpr (Or.inr (mem_simplex.mpr
        ⟨by simp,insert_subset hvt (singleton_subset_iff.mpr hut)⟩))⟩
    have huS := cappedSide_link_vertex_le C h a huL
    apply connected_from_root huL
    intro w hw
    have hwS := cappedSide_link_vertex_le C h a hw
    have hp := hconn.2 u w huS hwS
    have hkey : ∀ z, Relation.ReflTransGen (fun x y => ({x,y} : Finset V) ∈ link S {v}) u z →
        ({z} : Finset V) ∈ L →
        Relation.ReflTransGen (fun x y => ({x,y} : Finset V) ∈ L) u z := by
      intro z hp
      induction hp with
      | refl => exact fun _ => .refl
      | @tail x y hp hxy ih =>
        intro hy
        have hyv := ((mem_link_singleton (singleton_nonempty y)).mp hy).1
        by_cases hyt : y ∈ t
        · apply Relation.ReflTransGen.single
          apply (mem_link_singleton (insert_nonempty _ _)).mpr
          refine ⟨?_,mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,?_⟩))⟩
          · simp [huv.symm,show v ≠ y by simpa using hyv]
          · exact insert_subset hvt (insert_subset hut (singleton_subset_iff.mpr hyt))
        · obtain ⟨hn,hm⟩ := (mem_link_singleton (insert_nonempty _ _)).mp hxy
          have hycap : ({y} : Finset V) ∈ C.cappedSide a := by
            have he := ((mem_link_singleton (singleton_nonempty y)).mp hy).2
            exact ((C.cappedSide a).isRelLowerSet_faces he).2 (by simp) (by simp)
          have he := face_at_interior_vertex C hS a hyt hycap hm (by simp)
          have heL : ({x,y} : Finset V) ∈ L :=
            (mem_link_singleton (insert_nonempty _ _)).mpr ⟨hn,mem_sup.mpr (Or.inl he)⟩
          have hxL : ({x} : Finset V) ∈ L := (L.isRelLowerSet_faces heL).2 (by simp) (by simp)
          exact (ih hxL).tail heL
    exact hkey w hp hw
  · rw [cappedSide_link_interior C hS a hvt hv]
    exact hconn

theorem cappedSide_isSurface (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2) :
    IsTriangulatedSurface (C.cappedSide a) :=
  isTriangulatedSurface_iff.mpr
    ⟨Set.toFinite _,cappedSide_closedWeak C hS h a,fun _v hv => cappedSide_link_connected C hS h a hv⟩

#print axioms cappedSide_connected
#print axioms cappedSide_link_connected
#print axioms cappedSide_isSurface


omit [Finite V] [LinearOrder V] in theorem sphere_simplex_intersection (h : MissingTriangle S t) :
    S ⊓ PreAbstractSimplicialComplex.simplex t = PreAbstractSimplicialComplex.simplexBoundary t := by
  apply SetLike.ext
  intro s
  rw [PreAbstractSimplicialComplex.mem_inf,mem_simplex,PreAbstractSimplicialComplex.mem_simplexBoundary]
  constructor
  · rintro ⟨hs,hne,hsub⟩
    exact ⟨hne,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => h.2.2 (he ▸ hs)⟩⟩
  · intro hs
    exact ⟨h.2.1 (mem_simplexBoundary.mpr hs),hs.1,hs.2.subset⟩

omit [Finite V] in theorem side_simplex_intersection (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) (a : ZMod 2) :
    C.side a ⊓ PreAbstractSimplicialComplex.simplex t = PreAbstractSimplicialComplex.simplexBoundary t := by
  apply le_antisymm
  · rw [← sphere_simplex_intersection h]
    exact inf_le_inf_right _ (side_le C a)
  · exact le_inf (boundary_le_side C hS h a) simplexBoundary_le_simplex

omit [Finite V] in theorem cappedSide_union (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) :
    C.cappedSide 0 ⊔ C.cappedSide 1 = S ⊔ PreAbstractSimplicialComplex.simplex t := by
  unfold TriangleColoring.cappedSide
  rw [sup_sup_sup_comm,side_union C hS,sup_idem]

omit [Finite V] in theorem cappedSide_intersection (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) :
    C.cappedSide 0 ⊓ C.cappedSide 1 = PreAbstractSimplicialComplex.simplex t := by
  apply SetLike.ext
  intro s
  rw [PreAbstractSimplicialComplex.mem_inf,TriangleColoring.cappedSide,TriangleColoring.cappedSide,mem_sup,mem_sup]
  constructor
  · rintro ⟨h0 | hs,h1 | hs'⟩
    · have hh : s ∈ C.side 0 ⊓ C.side 1 := mem_inf.mpr ⟨h0,h1⟩
      rw [side_intersection C hS h (by decide : (0 : ZMod 2) ≠ 1)] at hh
      exact simplexBoundary_le_simplex hh
    · exact hs'
    · exact hs
    · exact hs
  · exact fun hs => ⟨Or.inr hs,Or.inr hs⟩

/-- The two capped surfaces have Euler characteristics summing to four.
Both are connected closed surfaces and thus have chi ≤ 2; hence each is
an actual combinatorial 2-sphere. -/
theorem cappedSide_spheres (C : TriangleColoring S t)
    (hS : S.IsCombinatorialSphere 2) (h : MissingTriangle S t) :
    (C.cappedSide 0).IsCombinatorialSphere 2 ∧ (C.cappedSide 1).IsCombinatorialSphere 2 := by
  have ht := h.1
  have hsχ : S.eulerChar = 2 := by
    rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hS]
    norm_num
  have htχ : (PreAbstractSimplicialComplex.simplex t).eulerChar = 1 := eulerChar_simplex (card_pos.mp (by omega))
  have hbχ : (PreAbstractSimplicialComplex.simplexBoundary t).eulerChar = 0 := by
    rw [eulerChar_simplexBoundary (d := 2) ht]
    norm_num
  have hsum1 := TopComb.StrictImplications.eulerChar_sup_add_inf
    (K := S) (L := PreAbstractSimplicialComplex.simplex t) (Set.toFinite _) (Set.toFinite _)
  rw [sphere_simplex_intersection h,hsχ,htχ,hbχ] at hsum1
  have hsum2 := TopComb.StrictImplications.eulerChar_sup_add_inf
    (K := C.cappedSide 0) (L := C.cappedSide 1) (Set.toFinite _) (Set.toFinite _)
  rw [cappedSide_union C hS,cappedSide_intersection C hS h,htχ] at hsum2
  have hsur0 := cappedSide_isSurface C hS h 0
  have hsur1 := cappedSide_isSurface C hS h 1
  have hconn0 := cappedSide_connected C hS h 0
  have hconn1 := cappedSide_connected C hS h 1
  have hu0 := hsur0.eulerChar_le_two hconn0
  have hu1 := hsur1.eulerChar_le_two hconn1
  exact ⟨hsur0.isCombinatorialSphere hconn0 (by linarith),
    hsur1.isCombinatorialSphere hconn1 (by linarith)⟩

/-- An arbitrary missing triangular face of a combinatorial 2-sphere admits
an actual sphere-pair splitting, not merely an abstract cut certificate. -/
noncomputable def cappedPairOfMissing (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) : CappedPair t :=
  let C := triangleColoringOfSphere hS h
  ⟨C.cappedSide 0,C.cappedSide 1,(cappedSide_spheres C hS h).1,
    (cappedSide_spheres C hS h).2,cappedSide_intersection C hS h⟩

omit [Finite V] in theorem erase_cappedSide (C : TriangleColoring S t) (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) (a : ZMod 2) :
    sdiffFacets (C.cappedSide a) (PreAbstractSimplicialComplex.simplex t) 2 = C.side a := by
  apply eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary (by decide) (side_pure C a)
  rw [side_simplex_intersection C hS h a,pseudomanifoldBoundary_simplex (by decide) h.1]

/-- Every missing triangle bounds two combinatorial 2-balls in S; choosing
any coloring determines the sides, and the exact cut-graft equivalence
applies to either one. -/
noncomputable def splitOfMissingTriangle (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) : MarkedSplit t := by
  let C := triangleColoringOfSphere hS h
  let P := cappedPairOfMissing hS h
  let M := graftTriangle h.1 P
  have hM : M.sphere = S := by
    change sdiffFacets (C.cappedSide 0) (PreAbstractSimplicialComplex.simplex t) 2 ⊔
      sdiffFacets (C.cappedSide 1) (PreAbstractSimplicialComplex.simplex t) 2 = S
    rw [erase_cappedSide C hS h,erase_cappedSide C hS h,side_union C hS]
  exact ⟨S,M.side,hS,M.side_isBall,hM ▸ M.side_le,M.boundary,h.2.2⟩

theorem splitOfMissingTriangle_sphere (hS : S.IsCombinatorialSphere 2)
    (h : MissingTriangle S t) : (splitOfMissingTriangle hS h).sphere = S := rfl

#print axioms cappedSide_spheres
#print axioms cappedPairOfMissing
#print axioms splitOfMissingTriangle
#print axioms splitOfMissingTriangle_sphere

end RandomThresholds.PlanarEnumeration
