import RandomThresholds.LocalGlobalSimplicialSphere

/-! On a closed connected triangular sphere satisfying its Euler count,
every even primal edge set is the mod-two boundary of a triangle family.
This is proved by finite cardinality and parity, without invoking a
singular homology comparison. The dual-bond lemma consequently implies
that its interface is a minimal nonempty even edge set. -/

namespace RandomThresholds.LocalGlobal
open Finset

variable {F E V : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq V]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- The incidence pair counts exactly the two possible cofaces of an edge. -/
theorem boundary_iff_incidentPair
    {e : E} (he : e ∈ D.edges) (p : D.IncidentPair e)
    {S : Finset F} (hS : S ⊆ D.faces) : e ∈ D.boundary S ↔
      (p.left.val ∈ S ∧ p.right.val ∉ S) ∨ (p.right.val ∈ S ∧ p.left.val ∉ S) := by
  classical
  have hpn : p.left.val ≠ p.right.val := fun h => p.distinct (Subtype.ext h)
  have hfilter : S.filter (fun f => e ∈ D.sides f) = S ∩ {p.left.val,p.right.val} := by
    ext f
    simp only [mem_filter,mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hf,h⟩
      exact ⟨hf,((p.complete ⟨f,hS hf⟩).mp h).elim
        (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩
    · rintro ⟨hf,h⟩
      exact ⟨hf,(p.complete ⟨f,hS hf⟩).mpr (h.elim
        (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h)))⟩
  change e ∈ D.edges.filter (fun e => D.degree S e = 1) ↔ _
  rw [mem_filter]
  simp only [he,true_and]
  change (S.filter fun f => e ∈ D.sides f).card = 1 ↔ _
  rw [hfilter]
  by_cases hl : p.left.val ∈ S <;> by_cases hr : p.right.val ∈ S
  · have h : S ∩ {p.left.val,p.right.val} = {p.left.val,p.right.val} := by ext f; aesop
    rw [h,card_pair hpn]; simp [hl,hr]
  · have h : S ∩ {p.left.val,p.right.val} = {p.left.val} := by ext f; aesop
    simp [h,hl,hr]
  · have h : S ∩ {p.left.val,p.right.val} = {p.right.val} := by ext f; aesop
    simp [h,hl,hr]
  · have h : S ∩ {p.left.val,p.right.val} = ∅ := by ext f; aesop
    simp [h,hl,hr]

/-- Mod-two boundary commutes with symmetric difference of face sets. -/
theorem boundary_xor (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {S U : Finset F} (hS : S ⊆ D.faces) (hU : U ⊆ D.faces) :
    D.boundary (edgeXor S U) = edgeXor (D.boundary S) (D.boundary U) := by
  classical
  ext e
  by_cases he : e ∈ D.edges
  · let p := D.incidentPair hclosed he
    have hsub := (edgeXor_subset_union S U).trans (union_subset hS hU)
    rw [D.boundary_iff_incidentPair he p hsub]
    simp only [mem_edgeXor,D.boundary_iff_incidentPair he p hS,D.boundary_iff_incidentPair he p hU]
    tauto
  · have hn (A : Finset F) : e ∉ D.boundary A := fun h => he (mem_filter.mp h).1
    simp [hn,mem_edgeXor]

/-- Mod-two face-boundary projected onto the non-tree primal sides.
It is injective on face families avoiding one fixed root face. -/
theorem projectedBoundary_injOn (ends : E → Finset V) (T : PrimalTree ends)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    {root : F} (hroot : root ∈ D.faces) :
    Set.InjOn (fun S => D.boundary S \ T.edges) (D.faces.erase root).powerset := by
  classical
  intro S hS U hU hEq
  have hs := (mem_powerset.mp hS).trans (erase_subset _ _)
  have hu := (mem_powerset.mp hU).trans (erase_subset _ _)
  change D.boundary S \ T.edges = D.boundary U \ T.edges at hEq
  let X := edgeXor S U
  have hx := (edgeXor_subset_union S U).trans (union_subset hs hu)
  have hb : D.boundary X ⊆ T.edges := by
    intro e he
    have he' := he
    change e ∈ D.boundary (edgeXor S U) at he'
    rw [D.boundary_xor hclosed hs hu,mem_edgeXor] at he'
    by_contra ht
    rcases he' with ⟨h,hn⟩ | ⟨h,hn⟩
    · have : e ∈ D.boundary U \ T.edges := hEq ▸ mem_sdiff.mpr ⟨h,ht⟩
      exact hn (mem_sdiff.mp this).1
    · have : e ∈ D.boundary S \ T.edges := hEq.symm ▸ mem_sdiff.mpr ⟨h,ht⟩
      exact hn (mem_sdiff.mp this).1
  have hzero := T.even_subset_empty hb (D.boundary_even ends hfaces hx)
  have hbsub : D.boundary X ⊆ D.boundary D.faces := by rw [hzero]; exact empty_subset _
  have hr : root ∉ X := by
    have hsn : root ∉ S := fun h => notMem_erase root _ (mem_powerset.mp hS h)
    have hun : root ∉ U := fun h => notMem_erase root _ (mem_powerset.mp hU h)
    simp [X,edgeXor,hsn,hun]
  rcases D.all_or_none_of_dualConnected subset_rfl hx hbsub hconn with h | h
  · exact False.elim (hr (h hroot))
  · apply xor_empty_eq
    exact eq_empty_iff_forall_notMem.mpr fun f hf => disjoint_left.mp h (hx hf) hf

/-- Euler's count makes the preceding injection a surjection onto all
subsets of the non-tree sides. Evenness then determines the tree sides
uniquely. -/
theorem exists_boundary_eq_of_even (ends : E → Finset V) (T : PrimalTree ends)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    {root : F} (hroot : root ∈ D.faces)
    (hEuler : (D.edges \ T.edges).card + 1 = D.faces.card)
    {C : Finset E} (hC : C ⊆ D.edges) (heven : EvenEdges ends C) :
    ∃ S ⊆ D.faces, D.boundary S = C := by
  classical
  let P := (D.faces.erase root).powerset
  let Q := (D.edges \ T.edges).powerset
  let map := fun S => D.boundary S \ T.edges
  have hsub : P.image map ⊆ Q := by
    intro e he
    obtain ⟨S,hS,rfl⟩ := mem_image.mp he
    exact mem_powerset.mpr (fun e he => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩)
  have hinj := D.projectedBoundary_injOn ends T hclosed hconn hfaces hroot
  have hcard : (P.image map).card = Q.card := by
    rw [card_image_of_injOn hinj]
    dsimp [P,Q]
    rw [card_powerset,card_powerset,card_erase_of_mem hroot]
    congr 1
    omega
  have hEq := eq_of_subset_of_card_le hsub hcard.ge
  have hcQ : C \ T.edges ∈ Q := mem_powerset.mpr (fun e he => mem_sdiff.mpr ⟨hC (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)
  rw [← hEq] at hcQ
  obtain ⟨S,hS,hproj⟩ := mem_image.mp hcQ
  change D.boundary S \ T.edges = C \ T.edges at hproj
  have hs := (mem_powerset.mp hS).trans (erase_subset _ _)
  refine ⟨S,hs,xor_empty_eq (T.even_subset_empty ?_ ((D.boundary_even ends hfaces hs).xor heven))⟩
  intro e he
  by_contra ht
  rcases (mem_edgeXor (D.boundary S) C e).mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have he' : e ∈ C \ T.edges := hproj ▸ mem_sdiff.mpr ⟨ha,ht⟩
    exact hb (mem_sdiff.mp he').1
  · have he' : e ∈ D.boundary S \ T.edges := hproj.symm ▸ mem_sdiff.mpr ⟨ha,ht⟩
    exact hb (mem_sdiff.mp he').1

/-- Each even subset of a dual-bond interface is either empty or the
whole interface, with no assumption about the homology of the sphere. -/
theorem even_subset_of_dual_bond (ends : E → Finset V) (T : PrimalTree ends)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces)
    (hfaces : ∀ f ∈ D.faces, EvenEdges ends (D.sides f))
    {root : F} (hroot : root ∈ D.faces)
    (hEuler : (D.edges \ T.edges).card + 1 = D.faces.card)
    {S : Finset F} (hS : S ⊆ D.faces) (hs : D.DualConnected S)
    (hc : D.DualConnected (D.faces \ S)) {C : Finset E}
    (hC : C ⊆ D.boundary S) (heven : EvenEdges ends C) : C = ∅ ∨ C = D.boundary S := by
  obtain ⟨U,hU,hEq⟩ := D.exists_boundary_eq_of_even ends T hclosed hconn hfaces hroot hEuler
    (hC.trans (filter_subset _ _)) heven
  rw [← hEq]
  exact D.boundary_minimal_of_dual_bond hclosed hS hU hs hc (hEq.symm ▸ hC)

end TriangleIncidence
end RandomThresholds.LocalGlobal
