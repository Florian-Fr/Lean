import RandomThresholds.TopologyFanSurface
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

/-! Literal simple cell complex as an abstract simplicial complex; no
extra barycentric vertices are charged to the planar catalogue. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open PreAbstractSimplicialComplex
open TauCeti.SetLike
variable {V E F : Type} (X : TriComplex V E F)
open Classical

noncomputable def cellVertices : Cell V E F → Finset V
  | .vertex v => {v}
  | .edge e => {X.endpoint e false,X.endpoint e true}
  | .face f => X.faceVertexSet f

theorem faceVertexSet_card (f : F) : (X.faceVertexSet f).card = 3 := by
  classical
  unfold faceVertexSet
  have H : Function.Injective (X.corner f) := X.corner_inj f
  rw [Finset.card_image_of_injective _ H]
  simp

theorem cellVertices_card_vertex (v : V) : (X.cellVertices (.vertex v)).card = 1 := by
  simp [cellVertices]

theorem cellVertices_card_edge (e : E) : (X.cellVertices (.edge e)).card = 2 := by
  simp [cellVertices,X.endpoint_ne e]

theorem cellVertices_card_face (f : F) : (X.cellVertices (.face f)).card = 3 :=
  X.faceVertexSet_card f

theorem cellVertices_nonempty (c : Cell V E F) : (X.cellVertices c).Nonempty := by
  cases c with
  | vertex v => exact ⟨v,by simp [cellVertices]⟩
  | edge e => exact ⟨X.endpoint e false,by simp [cellVertices]⟩
  | face f => exact Finset.card_pos.mp (by rw [X.cellVertices_card_face]; decide)

/-- For a triangle, the vertex set of each actual side is the pair of
its cyclically adjacent corners. -/
theorem sideVertexSet (f : F) (i : Fin 3) :
    X.cellVertices (.edge (X.boundary f i).1) = {X.corner f i,X.corner f (i+1)} := by
  classical
  have H : X.finish (X.boundary f i) = X.corner f (i+1) := X.cyclic f i
  have H' : X.start (X.boundary f i) = X.corner f i := rfl
  rw [← H,← H']
  rcases h : X.boundary f i with ⟨e,b⟩
  cases b
  · rfl
  · simp [cellVertices,start,finish,Dart.rev,Finset.pair_comm]

/-- Every pair of distinct original corners of one triangular face is
the vertex set of one actual side, with no geometric assumption. -/
theorem corner_pair_is_side (f : F) (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, X.cellVertices (.edge (X.boundary f k).1) = {X.corner f i,X.corner f j} := by
  have H : i+1 = j ∨ j+1 = i := by fin_cases i <;> fin_cases j <;> simp_all
  rcases H with H|H
  · exact ⟨i,by rw [X.sideVertexSet,H]⟩
  · exact ⟨j,by rw [X.sideVertexSet,H,Finset.pair_comm]⟩

/-- Nonempty subfaces of an actual regular triangle are all genuine
original vertex, edge, or face cells. -/
theorem cellVertices_lower (c : Cell V E F) (s : Finset V)
    (hs : s ⊆ X.cellVertices c) (hn : s.Nonempty) :
    ∃ d : Cell V E F, X.cellVertices d = s := by
  classical
  have hc := Finset.card_le_card hs
  have hp := Finset.card_pos.mpr hn
  cases c with
  | vertex v =>
    rw [X.cellVertices_card_vertex] at hc
    exact ⟨.vertex v,(Finset.eq_of_subset_of_card_le hs (by rw [X.cellVertices_card_vertex]; omega)).symm⟩
  | edge e =>
    rw [X.cellVertices_card_edge] at hc
    by_cases h : s.card = 1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h
      exact ⟨.vertex v,rfl⟩
    · exact ⟨.edge e,(Finset.eq_of_subset_of_card_le hs (by rw [X.cellVertices_card_edge]; omega)).symm⟩
  | face f =>
    rw [X.cellVertices_card_face] at hc
    by_cases h1 : s.card = 1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨.vertex v,rfl⟩
    · by_cases h2 : s.card = 2
      · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h2
        have hu : u ∈ X.faceVertexSet f := hs (by simp)
        have hv : v ∈ X.faceVertexSet f := hs (by simp)
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hu
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
        have hij : i ≠ j := fun h => huv (hi.symm.trans (h ▸ hj))
        obtain ⟨k,hk⟩ := X.corner_pair_is_side f i j hij
        exact ⟨.edge (X.boundary f k).1,by rw [hk,hi,hj]⟩
      · exact ⟨.face f,(Finset.eq_of_subset_of_card_le hs (by rw [X.cellVertices_card_face]; omega)).symm⟩

/-- Genuine abstract simplicial model of a simple triangular complex.
All cells are the actual vertex sets, not a barycentric enlargement. -/
noncomputable def simplePrecomplex : PreAbstractSimplicialComplex V where
  faces := Set.range X.cellVertices
  isRelLowerSet_faces := by
    rintro _ ⟨c,rfl⟩
    exact ⟨X.cellVertices_nonempty c,fun s hs hn => X.cellVertices_lower c s hs hn⟩

noncomputable def simpleComplex : AbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex V X.simplePrecomplex (fun v => ⟨.vertex v,rfl⟩)

theorem cellVertices_injective (he : X.SimpleEdges) (hf : X.SimpleFaces) :
    Function.Injective X.cellVertices := by
  classical
  intro a b H
  have hc := congrArg Finset.card H
  rcases a with a|a|a <;> rcases b with b|b|b
  · exact congrArg Cell.vertex (Finset.singleton_inj.mp H)
  · rw [X.cellVertices_card_vertex,X.cellVertices_card_edge] at hc; omega
  · rw [X.cellVertices_card_vertex,X.cellVertices_card_face] at hc; omega
  · rw [X.cellVertices_card_edge,X.cellVertices_card_vertex] at hc; omega
  · apply congrArg Cell.edge
    apply he
    have h1 : X.endpoint a false ∈ ({X.endpoint b false,X.endpoint b true} : Finset V) := by
      change X.endpoint a false ∈ X.cellVertices (.edge b)
      rw [← H]; simp [cellVertices]
    have h2 : X.endpoint a true ∈ ({X.endpoint b false,X.endpoint b true} : Finset V) := by
      change X.endpoint a true ∈ X.cellVertices (.edge b)
      rw [← H]; simp [cellVertices]
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact (X.endpoint_ne a (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
    · exact (X.endpoint_ne a (h1.trans h2.symm)).elim
  · rw [X.cellVertices_card_edge,X.cellVertices_card_face] at hc; omega
  · rw [X.cellVertices_card_face,X.cellVertices_card_vertex] at hc; omega
  · rw [X.cellVertices_card_face,X.cellVertices_card_edge] at hc; omega
  · exact congrArg Cell.face (hf H)

/-- Actual cell identities and abstract simplicial faces coincide
bijectively once parallel edges and duplicate triangles are repaired. -/
noncomputable def simpleCellEquiv (he : X.SimpleEdges) (hf : X.SimpleFaces) :
    Cell V E F ≃ Face X.simplePrecomplex :=
  Equiv.ofBijective (fun c => ⟨X.cellVertices c,⟨c,rfl⟩⟩)
    ⟨fun a b H => X.cellVertices_injective he hf (congrArg Subtype.val H),
      fun f => by obtain ⟨c,hc⟩ := f.2; exact ⟨c,Subtype.ext hc⟩⟩

/-- Inclusion of an actual edge vertex set into a triangle vertex set
is exactly literal incidence after the simplicity repairs. -/
theorem cell_edge_subset_face_iff (he : X.SimpleEdges) (e : E) (f : F) :
    X.cellVertices (.edge e) ⊆ X.cellVertices (.face f) ↔ X.incident e f := by
  classical
  constructor
  · intro h
    have hu : X.endpoint e false ∈ X.faceVertexSet f := h (by simp [cellVertices])
    have hv : X.endpoint e true ∈ X.faceVertexSet f := h (by simp [cellVertices])
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun H => X.endpoint_ne e (hi.symm.trans (H ▸ hj))
    obtain ⟨k,hk⟩ := X.corner_pair_is_side f i j hij
    have H : X.cellVertices (.edge (X.boundary f k).1) = X.cellVertices (.edge e) := by
      rw [hk,hi,hj]; rfl
    have h' : (X.boundary f k).1 = e := by
      have h1 : X.endpoint (X.boundary f k).1 false ∈ ({X.endpoint e false,X.endpoint e true} : Finset V) := by
        change X.endpoint (X.boundary f k).1 false ∈ X.cellVertices (.edge e)
        rw [← H]; simp [cellVertices]
      have h2 : X.endpoint (X.boundary f k).1 true ∈ ({X.endpoint e false,X.endpoint e true} : Finset V) := by
        change X.endpoint (X.boundary f k).1 true ∈ X.cellVertices (.edge e)
        rw [← H]; simp [cellVertices]
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
      apply he
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · exact (X.endpoint_ne _ (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact (X.endpoint_ne _ (h1.trans h2.symm)).elim
    exact ⟨k,h'⟩
  · rintro ⟨k,rfl⟩
    rw [X.sideVertexSet]
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

end TriComplex
end RandomThresholds
