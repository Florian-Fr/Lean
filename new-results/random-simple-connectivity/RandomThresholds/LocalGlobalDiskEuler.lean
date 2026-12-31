import RandomThresholds.LocalGlobalDiskChains

/-! Euler's count for the actual contractible triangulated disk. Project
triangle boundaries to the edges outside an actual primal spanning tree.
The map is injective by H_2=0 and surjective by the explicit fundamental
cycles and H_1=0. Counting the two finite powersets gives V-E+F=1. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

noncomputable abbrev primalTree := simplexPrimalTree D.complex D.primal_connected (D.boundaryVertex 0)
noncomputable abbrev primalRoot := simplexRootSystem D.complex D.primal_connected (D.boundaryVertex 0)
noncomputable abbrev primalDepth := simplexDepthData D.complex (hdeg:=D.degree_le_two) D.primal_connected (D.boundaryVertex 0)

/-- For every non-tree edge obtain an actual even edge family whose
non-tree part consists of precisely that edge. -/
theorem exists_fundamental_even {e : Finset (Fin D.n)} (he : e ∈ D.incidence.edges \ D.primalTree.edges) :
    ∃ C ⊆ D.incidence.edges, EvenEdges id C ∧ C \ D.primalTree.edges = {e} := by
  classical
  let T := D.primalTree
  let R := D.primalRoot
  let d := D.primalDepth
  obtain ⟨he,hnte⟩ := mem_sdiff.mp he
  obtain ⟨a,c,hac,heq⟩ := card_eq_two.mp ((mem_sizeFaces _ _).mp he).2
  obtain ⟨l⟩ := R.exists_rootPath T d.edgeDepth (simplexDepthData_tree_depth _ _ _) a (mem_univ _)
  obtain ⟨r⟩ := R.exists_rootPath T d.edgeDepth (simplexDepthData_tree_depth _ _ _) c (mem_univ _)
  let C := edgeXor (edgeXor l.path r.path) {e}
  have hsub : edgeXor l.path r.path ⊆ T.edges :=
    (edgeXor_subset_union _ _).trans (union_subset l.subset_tree r.subset_tree)
  have hC : C ⊆ D.incidence.edges := (edgeXor_subset_union _ _).trans
    (union_subset (hsub.trans (simplexPrimalTree_edges_subset _ _ _)) (singleton_subset_iff.mpr he))
  refine ⟨C,hC,?_,?_⟩
  · intro x
    change parity (fun e => e) (edgeXor (edgeXor l.path r.path) {e}) x = 0
    rw [parity_edgeXor,parity_edgeXor,l.endpoint_parity,r.endpoint_parity,parity_single_edge (fun e => e) hac heq]
    calc
      _ = (vertexDelta R.root x + vertexDelta R.root x) + (vertexDelta a x + vertexDelta a x) +
        (vertexDelta c x + vertexDelta c x) := by ring
      _ = _ := by simp only [vertexDelta_add_self,add_zero]
  · ext z
    simp only [C,mem_sdiff,mem_edgeXor,mem_singleton]
    constructor
    · rintro ⟨h,ht⟩
      rcases h with ⟨h,-⟩ | ⟨h,-⟩
      · exact False.elim (ht (hsub ((mem_edgeXor _ _ _).mpr h)))
      · exact h
    · intro h
      subst z
      exact ⟨Or.inr ⟨rfl,fun h => hnte (hsub ((mem_edgeXor _ _ _).mpr h))⟩,hnte⟩

/-- Every prescribed subset of non-tree edges is the non-tree part of
some even edge family. -/
theorem exists_even_projection (Q : Finset (Finset (Fin D.n))) (hQ : Q ⊆ D.incidence.edges \ D.primalTree.edges) :
    ∃ C ⊆ D.incidence.edges, EvenEdges id C ∧ C \ D.primalTree.edges = Q := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp [EvenEdges,parity],empty_sdiff _⟩
  | @insert e Q hn ih =>
    obtain ⟨he,hQ'⟩ := insert_subset_iff.mp hQ
    obtain ⟨C,hC,hEven,hEq⟩ := ih hQ'
    obtain ⟨P,hP,hEvenP,hEqP⟩ := D.exists_fundamental_even he
    refine ⟨edgeXor C P,(edgeXor_subset_union _ _).trans (union_subset hC hP),hEven.xor hEvenP,?_⟩
    ext z
    have hc : z ∈ C ∧ z ∉ D.primalTree.edges ↔ z ∈ Q := by rw [← hEq,mem_sdiff]
    have hp : z ∈ P ∧ z ∉ D.primalTree.edges ↔ z = e := by rw [← mem_singleton,← hEqP,mem_sdiff]
    have hne : z = e → z ∉ Q := fun h => h.symm ▸ hn
    simp only [mem_sdiff,mem_edgeXor,mem_insert]
    tauto

/-- Actual projected triangle boundary is injective. -/
theorem disk_projectedBoundary_injOn :
    Set.InjOn (fun S => D.incidence.boundary S \ D.primalTree.edges) D.incidence.faces.powerset := by
  classical
  intro S hS U hU hEq
  have hs := mem_powerset.mp hS
  have hu := mem_powerset.mp hU
  have hfaces : ∀ f ∈ D.incidence.faces, EvenEdges id (D.incidence.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces _ _).mp hf).2
  have hsub : edgeXor (D.incidence.boundary S) (D.incidence.boundary U) ⊆ D.primalTree.edges := by
    intro e he
    by_contra hn
    change D.incidence.boundary S \ D.primalTree.edges = D.incidence.boundary U \ D.primalTree.edges at hEq
    rcases (mem_edgeXor _ _ _).mp he with ⟨hs,hu⟩ | ⟨hu,hs⟩
    · have h : e ∈ D.incidence.boundary U \ D.primalTree.edges := hEq ▸ mem_sdiff.mpr ⟨hs,hn⟩
      exact hu (mem_sdiff.mp h).1
    · have h : e ∈ D.incidence.boundary S \ D.primalTree.edges := hEq.symm ▸ mem_sdiff.mpr ⟨hu,hn⟩
      exact hs (mem_sdiff.mp h).1
  have hEven := (D.incidence.boundary_even id hfaces hs).xor (D.incidence.boundary_even id hfaces hu)
  exact D.boundary_injective hs hu (xor_empty_eq (D.primalTree.even_subset_empty hsub hEven))

/-- Euler count for the original actual triangulated disk, derived from
its topological disk homeomorphism and incidence bounds. -/
theorem disk_euler : D.n + D.area = (sizeFaces D.complex 2).card + 1 := by
  classical
  let P := D.incidence.faces.powerset
  let Q := (D.incidence.edges \ D.primalTree.edges).powerset
  let f := fun S => D.incidence.boundary S \ D.primalTree.edges
  have hEq : P.image f = Q := by
    ext A
    constructor
    · intro hA
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hA
      exact mem_powerset.mpr (fun e he => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩)
    · intro hA
      obtain ⟨C,hC,hEven,hproj⟩ := D.exists_even_projection A (mem_powerset.mp hA)
      obtain ⟨S,hs,hbd⟩ := D.even_edges_fill hC hEven
      exact mem_image.mpr ⟨S,mem_powerset.mpr hs,by simp [f,hbd,hproj]⟩
  have hc := congrArg Finset.card hEq
  rw [card_image_of_injOn D.disk_projectedBoundary_injOn] at hc
  change D.incidence.faces.powerset.card = (D.incidence.edges \ D.primalTree.edges).powerset.card at hc
  rw [card_powerset,card_powerset] at hc
  have hcount : D.incidence.faces.card = (D.incidence.edges \ D.primalTree.edges).card := (Nat.pow_right_injective (by decide : 1 < 2)) hc
  have hsub : D.primalTree.edges ⊆ D.incidence.edges := simplexPrimalTree_edges_subset _ _ _
  rw [card_sdiff_of_subset hsub] at hcount
  have hle := card_le_card hsub
  have htree := simplexPrimalTree_card _ D.primal_connected (D.boundaryVertex 0)
  change D.primalTree.edges.card + 1 = D.n at htree
  change D.area = (sizeFaces D.complex 2).card - D.primalTree.edges.card at hcount
  change D.primalTree.edges.card ≤ (sizeFaces D.complex 2).card at hle
  omega

end DiskDomain
end RandomThresholds.LocalGlobal
