import RandomThresholds.TopologyLiteralAtlas
import RandomThresholds.PlanarEnumerationAlphabet

/-! Actual sphere count from literal vertex and face roles, for the
sharp catalogue's ordered sheet overhead. -/
namespace RandomThresholds
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.TriangulatedSurfaces TopComb.FaceNumbers
namespace TriComplex
variable {V E F : Type} [Finite V] [Finite F] [DecidableEq V] (X : TriComplex V E F)
omit [Finite F] in
theorem simple_sphere_face_count (_he : X.SimpleEdges) (hf : X.SimpleFaces)
    (hs : X.simplePrecomplex.IsCombinatorialSphere 2) :
    Nat.card F+4=2*Nat.card V := by
  classical
  let K := X.simplePrecomplex
  have ht : IsTriangulatedSurface K := by
    apply isTriangulatedSurface_iff.mpr
    refine ⟨Set.toFinite _,hs.isClosedWeakPseudomanifold,?_⟩
    intro v hv
    have hl : (link K {v}).IsCombinatorialSphere 1 := by
      simpa using hs.link_isCombinatorialSphere hv (by simp)
    exact TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex (by decide) hl
  have hχ : K.eulerChar=2 := by
    rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hs]
    norm_num
  have hV : K.vertices=Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact mem_vertices_of_mem (show {v}∈K from ⟨.vertex v,rfl⟩) (by simp)
  have hv : K.faceCount 0=Nat.card V := by
    rw [← card_vertices_eq_faceCount_zero]
    change K.vertices.ncard=_
    rw [hV,Set.ncard_univ]
  let U : Set (Finset V) := {f | f∈K ∧ f.card=3}
  have hU : U.ncard=K.faceCount 2 := by
    rw [AlgebraicShifting.faceCount_eq_ncard_faces]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq,SetChain.faces,mem_augFaces]
    constructor
    · exact fun h => ⟨Or.inr h.1,h.2⟩
    · rintro ⟨he' | hm,hc⟩
      · simp [he'] at hc
      · exact ⟨hm,hc⟩
  let eq : F ≃ U := Equiv.ofBijective
    (fun f => ⟨X.faceVertexSet f,⟨⟨.face f,rfl⟩,X.faceVertexSet_card f⟩⟩)
    ⟨fun a b h=>hf (congrArg Subtype.val h),by
      intro f
      obtain ⟨c,hc⟩ := f.2.1
      have hcard := f.2.2
      rw [← hc] at hcard
      cases c with
      | vertex v => rw [X.cellVertices_card_vertex] at hcard; omega
      | edge e => rw [X.cellVertices_card_edge] at hcard; omega
      | face g => exact ⟨g,Subtype.ext hc⟩⟩
  have hfcount : K.faceCount 2=Nat.card F := by
    rw [← hU,← Nat.card_coe_set_eq]
    exact (Nat.card_congr eq).symm
  have h := ht.faceCount_two_eq
  rw [hv,hχ,hfcount] at h
  omega
end TriComplex

namespace LiteralSphereAtlas
variable {L A : Type} [DecidableEq L] (test : A→Finset L) (T : LiteralSphereAtlas test)
theorem sphere_atlas_euler : T.faceCount test+4*Nat.card T.Index=2*T.vertexCount test := by
  classical
  let : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
  let : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
  let : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
  have h (i : T.Index) : Nat.card (T.Face i)+4=2*Nat.card (T.Vertex i) := by
    let : DecidableEq (T.Vertex i) := Classical.decEq _
    exact (T.cells i).simple_sphere_face_count (T.simpleEdges i) (T.simpleFaces i) (T.sphere i)
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>h i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at hh
  unfold faceCount vertexCount
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card] at hh
  change (∑ i, Fintype.card (T.Face i)) + Fintype.card T.Index * 4 = 2 * ∑ i, Fintype.card (T.Vertex i) at hh
  omega
end LiteralSphereAtlas
end RandomThresholds
