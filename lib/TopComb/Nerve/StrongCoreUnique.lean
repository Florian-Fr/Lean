module

public import TopComb.Nerve.StrongCore

/-!
# Uniqueness of the core under deletions of dominated vertices

A vertex `v` of a simplicial complex is *dominated* by a vertex `w ≠ v` if every face that contains
`v` stays a face after adding `w`; in a finite complex this says that every facet that contains `v`
contains `w`, or that the link of `v` is a cone with apex `w`. A complex is *irreducible* if it has
no dominated vertex. Deleting dominated vertices one after the other until none is left leads to an
irreducible complex, and all irreducible complexes that arise from a given complex are isomorphic.

J. Matoušek, *LC reductions yield isomorphic simplicial complexes*, Contrib. Discrete Math. 3
(2008), no. 2. There a dominated vertex is called LC-removable; the notion is due to Y. Civan and
E. Yalçın. The proof here is by strong homotopy equivalences (J. A. Barmak and E. G. Minian): an
irreducible complex has no simplicial self-map contiguous to the identity except the identity.
-/

@[expose] public section

open scoped Classical
open PreAbstractSimplicialComplex

namespace TopComb.FacetNerve

variable {α β : Type*} {K L M : PreAbstractSimplicialComplex α}

/-- A complex without dominated vertices: no vertex can be deleted by a strong collapse. -/
def IsIrreducible (K : PreAbstractSimplicialComplex α) : Prop := ∀ L, ¬ Deletes K L

/-- In a finite complex, `w` dominates `v` if and only if every facet that contains `v` contains
`w`. -/
theorem dominates_iff_forall_facet (hK : K.IsFinite) {v w : α} :
    (∀ s ∈ K, v ∈ s → insert w s ∈ K) ↔
      ∀ s, Maximal (fun t => t ∈ K) s → v ∈ s → w ∈ s := by
  constructor
  · intro h s hs hv
    exact hs.2 (h s hs.1 hv) (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  · intro h s hs hv
    have hfin : {t | t ∈ K}.Finite := isFinite_iff_faces_finite.mp hK
    obtain ⟨t, hst, ht⟩ := hfin.exists_le_maximal hs
    exact (K.isRelLowerSet_faces ht.1).2 (Finset.insert_subset (h t ht (hst hv)) hst)
      (Finset.insert_nonempty _ _)

/-- On the vertices of an irreducible complex, a simplicial map contiguous to the identity is the
identity. -/
theorem IsIrreducible.eqOn_of_contiguous (hK : IsIrreducible K) {f : SimplicialMap K K}
    (hc : AreContiguous (SimplicialMap.id K) f) : Set.EqOn f id K.vertices := by
  intro v hv
  by_contra hne
  refine hK _ ⟨v, f v, hv, hne, fun s hs hvs => ?_, rfl⟩
  have h := hc hs
  rw [SimplicialMap.coe_id, Finset.image_id] at h
  exact (K.isRelLowerSet_faces h).2
    (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvs))
      Finset.subset_union_left) (Finset.insert_nonempty _ _)

/-- On the vertices of an irreducible complex, a simplicial map in the contiguity class of the
identity is the identity. -/
theorem IsIrreducible.eqOn_of_sameContiguityClass (hK : IsIrreducible K) {f : SimplicialMap K K}
    (hc : SameContiguityClass (SimplicialMap.id K) f) : Set.EqOn f id K.vertices := by
  rw [sameContiguityClass_def] at hc
  induction hc with
  | refl => intro x _; simp
  | tail _ step ih =>
    refine hK.eqOn_of_contiguous (step.congr_eqOn (fun x hx => ?_) fun _ _ => rfl)
    simpa using ih hx

/-- Irreducible complexes of the same strong homotopy type are isomorphic: there is a bijection of
the vertices that maps the faces onto the faces. The complexes may be infinite. -/
theorem exists_iso_of_sameStrongHomotopyType {L : PreAbstractSimplicialComplex β}
    (hK : IsIrreducible K) (hL : IsIrreducible L) (h : SameStrongHomotopyType K L) :
    ∃ e : K.vertices ≃ L.vertices, ∀ s : Finset K.vertices,
      s.image Subtype.val ∈ K ↔ s.image (fun v => (e v : β)) ∈ L := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  have hgf : ∀ v ∈ K.vertices, g (f v) = v := fun v hv => by
    simpa using hK.eqOn_of_sameContiguityClass h₁.symm hv
  have hfg : ∀ v ∈ L.vertices, f (g v) = v := fun v hv => by
    simpa using hL.eqOn_of_sameContiguityClass h₂.symm hv
  refine ⟨⟨fun v => ⟨f v, f.map_mem_vertices v.2⟩, fun v => ⟨g v, g.map_mem_vertices v.2⟩,
    fun v => Subtype.ext (hgf v v.2), fun v => Subtype.ext (hfg v v.2)⟩, fun s => ?_⟩
  constructor
  · intro hs
    have := f.map_face' hs
    rwa [Finset.image_image] at this
  · intro hs
    have := g.map_face' hs
    rw [Finset.image_image] at this
    rwa [show s.image Subtype.val = _ from Finset.image_congr fun v _ => (hgf v v.2).symm]

/-- Main theorem of J. Matoušek, *LC reductions yield isomorphic simplicial complexes* (2008): if
the deletion of dominated vertices, one after the other, leads from a simplicial complex `K` to the
irreducible complexes `L` and `M`, then `L` and `M` are isomorphic, that is, a bijection of their
vertices maps the faces of `L` onto the faces of `M`. The complex `K` may be infinite. -/
theorem exists_iso_of_strongCollapse (hL : StrongCollapse K L) (hM : StrongCollapse K M)
    (hL' : IsIrreducible L) (hM' : IsIrreducible M) :
    ∃ e : L.vertices ≃ M.vertices, ∀ s : Finset L.vertices,
      s.image Subtype.val ∈ L ↔ s.image (fun v => (e v : α)) ∈ M :=
  exists_iso_of_sameStrongHomotopyType hL' hM'
    ((strong_type_of_strongCollapse hL).symm.trans (strong_type_of_strongCollapse hM))

/-- A finite simplicial complex can be reduced to an irreducible complex by deleting dominated
vertices. With `exists_iso_of_strongCollapse`, this complex is unique up to isomorphism. -/
theorem exists_isIrreducible_strongCollapse (hK : K.IsFinite) :
    ∃ L, StrongCollapse K L ∧ IsIrreducible L := by
  induction h : K.vertices.ncard using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    by_cases hi : IsIrreducible K
    · exact ⟨K, .refl, hi⟩
    · obtain ⟨L, hL⟩ := not_forall_not.mp hi
      have hle : L.vertices ⊂ K.vertices := by
        obtain ⟨v, w, hv, -, -, rfl⟩ := hL
        refine (Set.ssubset_iff_of_subset (vertices_mono deletion_le)).mpr ⟨v, hv, fun h => ?_⟩
        exact (mem_deletion.mp (mem_vertices.mp h)).2 (Finset.Subset.refl _)
      obtain ⟨M, hM, hM'⟩ := ih _ (h ▸ Set.ncard_lt_ncard hle hK) (hK.subset hle.subset) rfl
      exact ⟨M, .head hL hM, hM'⟩

end TopComb.FacetNerve
