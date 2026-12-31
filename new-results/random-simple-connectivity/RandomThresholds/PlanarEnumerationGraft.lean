import RandomThresholds.PlanarEnumerationCap
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NewmanBall
import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-! A genuine labelled simplicial cut-and-graft equivalence along a triangular
separator. It operates on combinatorial spheres and balls of dimension two.
The existence of a side ball for every missing triangle is not assumed or
claimed by the equivalence: the chosen ball is part of the marked input. -/

namespace RandomThresholds.PlanarEnumeration

open Finset
open PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {t : Finset V}

abbrev PC (V : Type*) := PreAbstractSimplicialComplex V

/-- A marked sphere and one side of a missing triangular face. -/
structure MarkedSplit (t : Finset V) where
  sphere : PC V
  side : PC V
  sphere_isSphere : sphere.IsCombinatorialSphere 2
  side_isBall : side.IsCombinatorialBall 2
  side_le : side ≤ sphere
  boundary : side.pseudomanifoldBoundary 2 = simplexBoundary t
  missing : t ∉ sphere

/-- Two capped spheres with their common distinguished triangular face.
The common ambient vertex labels make the gluing map literal, not up to
isomorphism. -/
structure CappedPair (t : Finset V) where
  first : PC V
  second : PC V
  first_isSphere : first.IsCombinatorialSphere 2
  second_isSphere : second.IsCombinatorialSphere 2
  intersection : first ⊓ second = simplex t

omit [DecidableEq V] in theorem simplex_inf_of_boundary {B : PC V} (h : B.pseudomanifoldBoundary 2 = simplexBoundary t)
    (hn : t ∉ B) : B ⊓ simplex t = simplexBoundary t := by
  apply SetLike.ext
  intro s
  rw [mem_inf, mem_simplex, mem_simplexBoundary]
  constructor
  · rintro ⟨hs, hne, hsub⟩
    exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hn (he ▸ hs)⟩⟩
  · rintro ⟨hne, hsub⟩
    have hs : s ∈ B.pseudomanifoldBoundary 2 := by
      rw [h]
      exact mem_simplexBoundary.mpr ⟨hne, hsub⟩
    exact ⟨pseudomanifoldBoundary_le B 2 hs, hne, hsub.subset⟩

/-- Fill a triangular boundary with its missing face. -/
theorem fill_triangle_sphere {B : PC V} (ht : t.card = 3)
    (hB : B.IsCombinatorialBall 2)
    (hb : B.pseudomanifoldBoundary 2 = simplexBoundary t)
    (hn : t ∉ B) : (B ⊔ simplex t).IsCombinatorialSphere 2 :=
  IsCombinatorialSphere.of_sup_isCombinatorialBall (by decide) hB
    (isCombinatorialBall_simplex ht)
    ((simplex_inf_of_boundary hb hn).trans hb.symm)
    ((simplex_inf_of_boundary hb hn).trans (pseudomanifoldBoundary_simplex (by decide) ht).symm)

omit [DecidableEq V] in theorem simplex_le_of_triangle {K : PC V} (ht : t ∈ K) : simplex t ≤ K := by
  intro s hs
  obtain ⟨hne,hsub⟩ := mem_simplex.mp hs
  exact (K.isRelLowerSet_faces ht).2 hsub hne

omit [DecidableEq V] in theorem triangle_not_erase (K : PC V) (ht : t.card = 3) :
    t ∉ sdiffFacets K (simplex t) 2 := by
  intro h
  obtain ⟨hne,F,hF,hc,hn,hsub⟩ := mem_sdiffFacets_iff.mp h
  have he := eq_of_subset_of_card_le hsub (by omega)
  exact hn (he ▸ mem_simplex.mpr ⟨hne,Subset.rfl⟩)

theorem erase_triangle_boundary {K : PC V} (ht : t.card = 3)
    (hK : K.IsCombinatorialSphere 2) (hface : t ∈ K) :
    (sdiffFacets K (simplex t) 2).pseudomanifoldBoundary 2 = simplexBoundary t := by
  rw [pseudomanifoldBoundary_eraseFacets (by decide) hK (simplex_le_of_triangle hface),
    pseudomanifoldBoundary_simplex (by decide) ht]

/-- Exact inverse to capping a ball, at the level of all simplices. -/
theorem erase_fill_triangle {B : PC V} (ht : t.card = 3)
    (hB : B.IsCombinatorialBall 2)
    (hb : B.pseudomanifoldBoundary 2 = simplexBoundary t)
    (hn : t ∉ B) : sdiffFacets (B ⊔ simplex t) (simplex t) 2 = B := by
  apply eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary (by decide) hB.isPure
  rw [simplex_inf_of_boundary hb hn, pseudomanifoldBoundary_simplex (by decide) ht]

/-- Cutting the sphere along a marked actual side ball. -/
def splitTriangle (ht : t.card = 3) (M : MarkedSplit t) : CappedPair t := by
  let E := sdiffFacets M.sphere M.side 2
  have hE := M.sphere_isSphere.isCombinatorialBall_eraseFacets (by decide) M.side_isBall M.side_le
  have hbE : E.pseudomanifoldBoundary 2 = simplexBoundary t :=
    (pseudomanifoldBoundary_eraseFacets (by decide) M.sphere_isSphere M.side_le).trans M.boundary
  have hnE : t ∉ E := fun h => M.missing (sdiffFacets_le M.sphere M.side 2 h)
  have hnB : t ∉ M.side := fun h => M.missing (M.side_le h)
  have hI : E ⊓ M.side = simplexBoundary t :=
    (inf_eraseFacets_eq_pseudomanifoldBoundary (by decide) M.sphere_isSphere
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold M.side_isBall)
      M.side_le).trans M.boundary
  refine ⟨M.side ⊔ simplex t, E ⊔ simplex t,
    fill_triangle_sphere ht M.side_isBall M.boundary hnB,
    fill_triangle_sphere ht hE hbE hnE, ?_⟩
  apply SetLike.ext
  intro s
  rw [mem_inf, mem_sup, mem_sup]
  constructor
  · rintro ⟨hB | hs, hE' | hs'⟩
    · have hh : s ∈ E ⊓ M.side := mem_inf.mpr ⟨hE',hB⟩
      rw [hI] at hh
      exact simplexBoundary_le_simplex hh
    · exact hs'
    · exact hs
    · exact hs
  · intro hs
    exact ⟨Or.inr hs,Or.inr hs⟩

/-- Glue two actual spheres along their triangular facets after removing
those facets.  This is a combinatorial sphere with a marked side ball. -/
def graftTriangle (ht : t.card = 3) (P : CappedPair t) : MarkedSplit t := by
  let A := sdiffFacets P.first (simplex t) 2
  let B := sdiffFacets P.second (simplex t) 2
  have htmem : t ∈ P.first ⊓ P.second := by
    rw [P.intersection]
    exact mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have ht1 := (mem_inf.mp htmem).1
  have ht2 := (mem_inf.mp htmem).2
  have hA := P.first_isSphere.isCombinatorialBall_eraseFacets (by decide)
    (isCombinatorialBall_simplex ht) (simplex_le_of_triangle ht1)
  have hB := P.second_isSphere.isCombinatorialBall_eraseFacets (by decide)
    (isCombinatorialBall_simplex ht) (simplex_le_of_triangle ht2)
  have hbA := erase_triangle_boundary ht P.first_isSphere ht1
  have hbB := erase_triangle_boundary ht P.second_isSphere ht2
  have hnA := triangle_not_erase P.first ht
  have hnB := triangle_not_erase P.second ht
  have hI : A ⊓ B = simplexBoundary t := by
    apply SetLike.ext
    intro s
    rw [mem_inf, mem_simplexBoundary]
    constructor
    · rintro ⟨ha,hb⟩
      have hs : s ∈ P.first ⊓ P.second := mem_inf.mpr
        ⟨sdiffFacets_le _ _ _ ha,sdiffFacets_le _ _ _ hb⟩
      rw [P.intersection] at hs
      obtain ⟨hne,hsub⟩ := mem_simplex.mp hs
      exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hnA (show t ∈ A from he ▸ ha)⟩⟩
    · intro hs
      have hs' := mem_simplexBoundary.mpr hs
      exact ⟨pseudomanifoldBoundary_le A 2 (hbA.symm ▸ hs'),
        pseudomanifoldBoundary_le B 2 (hbB.symm ▸ hs')⟩
  exact ⟨A ⊔ B, A,
    IsCombinatorialSphere.of_sup_isCombinatorialBall (by decide) hA hB
      (hI.trans hbA.symm) (hI.trans hbB.symm),
    hA,le_sup_left,hbA,fun hm => (mem_sup.mp hm).elim hnA hnB⟩

@[ext] theorem MarkedSplit.ext' {M N : MarkedSplit t}
    (h1 : M.sphere = N.sphere) (h2 : M.side = N.side) : M = N := by
  cases M
  cases N
  cases h1
  cases h2
  rfl

@[ext] theorem CappedPair.ext' {P Q : CappedPair t}
    (h1 : P.first = Q.first) (h2 : P.second = Q.second) : P = Q := by
  cases P
  cases Q
  cases h1
  cases h2
  rfl

theorem graft_split (ht : t.card = 3) (M : MarkedSplit t) :
    graftTriangle ht (splitTriangle ht M) = M := by
  apply MarkedSplit.ext'
  · change sdiffFacets (M.side ⊔ simplex t) (simplex t) 2 ⊔
      sdiffFacets (sdiffFacets M.sphere M.side 2 ⊔ simplex t) (simplex t) 2 = M.sphere
    rw [erase_fill_triangle ht M.side_isBall M.boundary (fun h => M.missing (M.side_le h)),
      erase_fill_triangle ht
        (M.sphere_isSphere.isCombinatorialBall_eraseFacets (by decide) M.side_isBall M.side_le)
        ((pseudomanifoldBoundary_eraseFacets (by decide) M.sphere_isSphere M.side_le).trans M.boundary)
        (fun h => M.missing (sdiffFacets_le _ _ _ h)),
      sup_eraseFacets_eq_self M.sphere_isSphere.isPure M.side_le]
  · change sdiffFacets (M.side ⊔ simplex t) (simplex t) 2 = M.side
    exact erase_fill_triangle ht M.side_isBall M.boundary (fun h => M.missing (M.side_le h))

theorem split_graft (ht : t.card = 3) (P : CappedPair t) :
    splitTriangle ht (graftTriangle ht P) = P := by
  let A := sdiffFacets P.first (simplex t) 2
  let B := sdiffFacets P.second (simplex t) 2
  have htmem : t ∈ P.first ⊓ P.second := by
    rw [P.intersection]
    exact mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have ht1 := (mem_inf.mp htmem).1
  have ht2 := (mem_inf.mp htmem).2
  have h1 : A ⊔ simplex t = P.first :=
    (sup_comm _ _).trans (sup_eraseFacets_eq_self P.first_isSphere.isPure (simplex_le_of_triangle ht1))
  have h2 : B ⊔ simplex t = P.second :=
    (sup_comm _ _).trans (sup_eraseFacets_eq_self P.second_isSphere.isPure (simplex_le_of_triangle ht2))
  have hI : B ⊓ A ≤ A.pseudomanifoldBoundary 2 := by
    intro s hs
    obtain ⟨hb,ha⟩ := mem_inf.mp hs
    have hcom : s ∈ P.first ⊓ P.second := mem_inf.mpr
      ⟨sdiffFacets_le _ _ _ ha,sdiffFacets_le _ _ _ hb⟩
    rw [P.intersection] at hcom
    obtain ⟨hne,hsub⟩ := mem_simplex.mp hcom
    rw [erase_triangle_boundary ht P.first_isSphere ht1]
    exact mem_simplexBoundary.mpr ⟨hne,Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun he => triangle_not_erase (t := t) P.first ht (show t ∈ A from he ▸ ha)⟩⟩
  apply CappedPair.ext'
  · exact h1
  · change sdiffFacets (A ⊔ B) A 2 ⊔ simplex t = P.second
    rw [sup_comm A B, eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary
      (by decide) (isPure_eraseFacets _ _ _) hI]
    exact h2

/-- The labelled cut-and-graft bijection, with no enumeration hypothesis. -/
def triangleCutEquiv (ht : t.card = 3) : MarkedSplit t ≃ CappedPair t where
  toFun := splitTriangle ht
  invFun := graftTriangle ht
  left_inv := graft_split ht
  right_inv := split_graft ht

#print axioms fill_triangle_sphere
#print axioms triangleCutEquiv




omit [DecidableEq V] in theorem vertices_sup_eq (K L : PC V) :
    (K ⊔ L).vertices = K.vertices ∪ L.vertices := by
  ext v
  exact mem_sup

omit [DecidableEq V] in theorem vertices_inf_eq (K L : PC V) :
    (K ⊓ L).vertices = K.vertices ∩ L.vertices := by
  ext v
  exact mem_inf

omit [DecidableEq V] in theorem vertices_simplex_eq (t : Finset V) : (simplex t).vertices = (↑t : Set V) := by
  ext v
  simp [mem_vertices,mem_simplex]

omit [DecidableEq V] in theorem vertices_simplexBoundary_eq (ht : t.card = 3) :
    (simplexBoundary t).vertices = (↑t : Set V) := by
  ext v
  rw [mem_vertices,mem_simplexBoundary]
  constructor
  · exact fun h => h.2.subset (by simp)
  · intro hv
    refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv, ?_⟩⟩
    intro he
    have hcard := congrArg Finset.card he
    simp [ht] at hcard

/-- Erasing one triangular facet of a closed sphere does not erase vertices. -/
theorem vertices_erase_triangle {K : PC V} (ht : t.card = 3)
    (hK : K.IsCombinatorialSphere 2) (hface : t ∈ K) :
    (sdiffFacets K (simplex t) 2).vertices = K.vertices := by
  have hs := sup_eraseFacets_eq_self hK.isPure (simplex_le_of_triangle hface)
  have hsub : (simplex t).vertices ⊆ (sdiffFacets K (simplex t) 2).vertices := by
    rw [vertices_simplex_eq, ← vertices_simplexBoundary_eq ht,
      ← erase_triangle_boundary ht hK hface]
    exact vertices_mono (pseudomanifoldBoundary_le _ _)
  have h := congrArg PreAbstractSimplicialComplex.vertices hs
  rw [vertices_sup_eq, Set.union_eq_self_of_subset_left hsub] at h
  exact h

/-- The exact vertex budget of labelled grafting. -/
theorem graft_vertex_budget [Finite V] (ht : t.card = 3) (P : CappedPair t) :
    (graftTriangle ht P).sphere.vertices.ncard + 3 =
      P.first.vertices.ncard + P.second.vertices.ncard := by
  have htmem : t ∈ P.first ⊓ P.second := by
    rw [P.intersection]
    exact mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have ht1 := (mem_inf.mp htmem).1
  have ht2 := (mem_inf.mp htmem).2
  change ((sdiffFacets P.first (simplex t) 2) ⊔
    (sdiffFacets P.second (simplex t) 2)).vertices.ncard + 3 = _
  rw [vertices_sup_eq, vertices_erase_triangle ht P.first_isSphere ht1,
    vertices_erase_triangle ht P.second_isSphere ht2]
  have hi := congrArg PreAbstractSimplicialComplex.vertices P.intersection
  rw [vertices_inf_eq,vertices_simplex_eq] at hi
  have hcard := Set.ncard_union_add_ncard_inter P.first.vertices P.second.vertices
  rw [hi, Set.ncard_coe_finset,ht] at hcard
  exact hcard

/-- Excess vertex count (over the three gluing vertices) is additive. -/
theorem graft_excess_add [Finite V] (ht : t.card = 3) (P : CappedPair t) :
    (graftTriangle ht P).sphere.vertices.ncard - 3 =
      (P.first.vertices.ncard - 3) + (P.second.vertices.ncard - 3) := by
  have htmem : t ∈ P.first ⊓ P.second := by
    rw [P.intersection]
    exact mem_simplex.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩
  have h1 := Set.ncard_le_ncard (vertices_mono (simplex_le_of_triangle ((mem_inf.mp htmem).1)))
  have h2 := Set.ncard_le_ncard (vertices_mono (simplex_le_of_triangle ((mem_inf.mp htmem).2)))
  rw [vertices_simplex_eq, Set.ncard_coe_finset, ht] at h1 h2
  have h := graft_vertex_budget ht P
  omega

#print axioms graft_vertex_budget
#print axioms graft_excess_add

end RandomThresholds.PlanarEnumeration
