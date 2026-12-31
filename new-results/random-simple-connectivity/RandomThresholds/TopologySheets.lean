import RandomThresholds.TopologyBranchCut

/-! The genuine cut-normalized sheet complex is a finite weak
pseudomanifold with boundary and connected vertex links. The edge-copy
identities make this valid for the original multigraph. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

variable {V E F : Type*} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype F]
variable (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)

include he hv in
/-- An actual free edge gives exactly one incident barycentric triangle
at each of its endpoint/edge flags. -/
theorem encard_vertexEdge_free (e : E) (b : Bool) (hd : X.degree e = 1) :
    (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b)).encard = 1 := by
  classical
  obtain ⟨f,hset⟩ := Finset.card_eq_one.mp hd
  have hfi : X.incident e f := by
    have hh : f ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  obtain ⟨i,hi⟩ := hfi
  have hEq : X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b) =
      {X.fullFlag f i b} := by
    ext s
    rw [mem_incidentFacets_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs,hsub,hc⟩
      obtain ⟨a,k,c,rfl⟩ := X.fullFlag_of_card_three he hv s hs hc
      obtain ⟨heq,hbc⟩ := (X.edgeFlag_sub_fullFlag_iff e b a k c).mp hsub
      subst c
      have hh : a ∈ Finset.univ.filter (fun a => X.incident e a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a,⟨k,heq.symm⟩⟩
      rw [hset,Finset.mem_singleton] at hh
      subst a
      have hk := X.edge_inj f (heq.symm.trans hi.symm)
      subst k
      rfl
    · rintro rfl
      exact ⟨X.fullFlag_face _ _ _,(X.edgeFlag_sub_fullFlag_iff e b f i b).mpr ⟨hi.symm,rfl⟩,
        X.fullFlag_card _ _ _⟩
  rw [hEq,Set.encard_singleton]

include he hv in
/-- Every actual ridge has either one or two incident full flags. -/
theorem barycentric_weak (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2) :
    X.barycentric.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 2 := by
  apply isWeakPseudomanifold_iff.mpr
  refine ⟨X.barycentric_pure he hv,?_⟩
  intro s hs
  obtain ⟨hmem,hcard⟩ := isRidge_iff.mp hs
  rcases X.edge_types he hv s hmem hcard with ⟨e,b,rfl⟩ | ⟨f,i,rfl⟩ | ⟨f,i,rfl⟩
  · rcases hd e with h | h
    · rw [X.encard_vertexEdge_free he hv e b h]
      decide
    · have h2 : (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b)).encard = 2 := by
        -- The proof of the degree-two ridge count only used the degree of e;
        -- localize its existing proof by choosing the two incident actual faces.
        classical
        obtain ⟨f,g,hfg,hset⟩ := Finset.card_eq_two.mp h
        have hfi : X.incident e f := by
          have hh : f ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
          exact (Finset.mem_filter.mp hh).2
        have hgi : X.incident e g := by
          have hh : g ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
          exact (Finset.mem_filter.mp hh).2
        obtain ⟨i,hi⟩ := hfi
        obtain ⟨j,hj⟩ := hgi
        have heq : X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b) =
            {X.fullFlag f i b,X.fullFlag g j b} := by
          ext s
          rw [mem_incidentFacets_iff, Set.mem_insert_iff,Set.mem_singleton_iff]
          constructor
          · rintro ⟨hs,hsub,hc⟩
            obtain ⟨a,k,c,rfl⟩ := X.fullFlag_of_card_three he hv s hs hc
            obtain ⟨heq,hbc⟩ := (X.edgeFlag_sub_fullFlag_iff e b a k c).mp hsub
            subst c
            have hh : a ∈ Finset.univ.filter (fun a => X.incident e a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ a,⟨k,heq.symm⟩⟩
            rw [hset] at hh
            simp at hh
            rcases hh with hfa | hga
            · subst a
              left
              have hk := X.edge_inj f (heq.symm.trans hi.symm)
              subst k
              rfl
            · subst a
              right
              have hk := X.edge_inj g (heq.symm.trans hj.symm)
              subst k
              rfl
          · rintro (rfl | rfl)
            · exact ⟨X.fullFlag_face _ _ _,(X.edgeFlag_sub_fullFlag_iff e b f i b).mpr ⟨hi.symm,rfl⟩,X.fullFlag_card _ _ _⟩
            · exact ⟨X.fullFlag_face _ _ _,(X.edgeFlag_sub_fullFlag_iff e b g j b).mpr ⟨hj.symm,rfl⟩,X.fullFlag_card _ _ _⟩
        rw [heq,Set.encard_pair]
        intro hh
        have hh' := X.fullFlag_injective (a₁ := (f,i,b)) (a₂ := (g,j,b)) hh
        exact hfg (congrArg Prod.fst hh')
      rw [h2]
  · rw [X.encard_edgeFace_ridge he hv f i]
  · rw [X.encard_vertexFace_ridge he hv f i]

/-- Genuine link normalization of the degree-one/two cut model
has connected links at all barycentric nodes. -/
theorem branchCut_connected_links
    [DecidableEq X.SplitEdge] [DecidableEq X.branchCut.NormalVertex] :
    ∀ c, IsConnectedComplex (X.branchCut.normalize.baryLink c) := by
  have he' (e : X.SplitEdge) : ∃ f i, (X.branchCut.boundary f i).1 = e := by
    classical
    by_contra h
    have hz : X.branchCut.degree e = 0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
      exact h ⟨f,i,hi⟩
    rcases X.branchCut_degree_one_or_two e with h | h <;> omega
  intro c
  cases c with
  | vertex v => exact X.branchCut.normalized_vertex_link_connected he' v
  | edge e =>
    exact X.branchCut.normalize.edgeCenter_link_connected (fun k => he' k) X.branchCut.normalize_every_vertex_has_edge e
  | face f =>
    exact X.branchCut.normalize.faceCenter_link_connected (fun k => he' k) X.branchCut.normalize_every_vertex_has_edge f

theorem branchCut_normalized_weak
    [DecidableEq X.SplitEdge] [DecidableEq X.branchCut.NormalVertex] :
    X.branchCut.normalize.barycentric.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 2 := by
  have he' (e : X.SplitEdge) : ∃ f i, (X.branchCut.boundary f i).1 = e := by
    classical
    by_contra h
    have hz : X.branchCut.degree e = 0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
      exact h ⟨f,i,hi⟩
    rcases X.branchCut_degree_one_or_two e with h | h <;> omega
  exact X.branchCut.normalize.barycentric_weak (fun e => he' e)
    X.branchCut.normalize_every_vertex_has_edge X.normalized_branchCut_degree

end TriComplex
end RandomThresholds
