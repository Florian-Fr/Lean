import RandomThresholds.TopologyFanSimple
import RandomThresholds.TopologyCap
namespace RandomThresholds
namespace TriComplex
open Finset Classical
noncomputable section
variable {V E F : Type} (X : TriComplex V E F) [Fintype F]

/-- Capping a simple-edged sheet preserves simple edges: a radial is
uniquely determined by its boundary endpoint, and its cap center is a
new disjoint vertex role. -/
theorem capped_simple_edges (hE : X.SimpleEdges) : X.capped.SimpleEdges := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · apply congrArg Sum.inl
    apply hE
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨Sum.inl.inj h1,Sum.inl.inj h2⟩
    · exact Or.inr ⟨Sum.inl.inj h1,Sum.inl.inj h2⟩
  · rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · cases h2
    · cases h1
  · rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · cases h2
    · cases h2
  · rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj h1))
    · cases h1

theorem capped_old_face_set (f : F) :
    X.capped.faceVertexSet (.inl f)=(X.faceVertexSet f).image Sum.inl := by
  classical
  ext v
  simp only [faceVertexSet,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨X.corner f i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨u,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem capped_new_face_set (e : X.BoundaryEdge) :
    X.capped.faceVertexSet (.inr e)=
      {Sum.inl (X.endpoint e.val false),Sum.inl (X.endpoint e.val true),
        Sum.inr (X.component (X.boundaryEndpoint e false))} := by
  classical
  ext v
  simp only [faceVertexSet,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

/-- Capping a simple triangular-cell sheet preserves distinct faces.
Two cap triangles could coincide only over parallel boundary edges. -/
theorem capped_simple_faces (hE : X.SimpleEdges) (hF : X.SimpleFaces) :
    X.capped.SimpleFaces := by
  classical
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · rw [X.capped_old_face_set a,X.capped_old_face_set b] at h
    exact congrArg Sum.inl (hF (image_injective Sum.inl_injective h))
  · rw [X.capped_old_face_set a,X.capped_new_face_set b] at h
    have hx : (Sum.inr (X.component (X.boundaryEndpoint b false)) : X.CappedVertex)∈
        (X.faceVertexSet a).image Sum.inl := by rw [h]; simp
    obtain ⟨_,_,he⟩ := mem_image.mp hx
    cases he
  · rw [X.capped_new_face_set a,X.capped_old_face_set b] at h
    have hx : (Sum.inr (X.component (X.boundaryEndpoint a false)) : X.CappedVertex)∈
        (X.faceVertexSet b).image Sum.inl := by rw [← h]; simp
    obtain ⟨_,_,he⟩ := mem_image.mp hx
    cases he
  · rw [X.capped_new_face_set a,X.capped_new_face_set b] at h
    have h1 : X.endpoint a.val false=X.endpoint b.val false ∨ X.endpoint a.val false=X.endpoint b.val true := by
      have hh : (Sum.inl (X.endpoint a.val false):X.CappedVertex)∈
          ({Sum.inl (X.endpoint b.val false),Sum.inl (X.endpoint b.val true),
            Sum.inr (X.component (X.boundaryEndpoint b false))}:Finset X.CappedVertex) := by rw [← h]; simp
      simpa using hh
    have h2 : X.endpoint a.val true=X.endpoint b.val false ∨ X.endpoint a.val true=X.endpoint b.val true := by
      have hh : (Sum.inl (X.endpoint a.val true):X.CappedVertex)∈
          ({Sum.inl (X.endpoint b.val false),Sum.inl (X.endpoint b.val true),
            Sum.inr (X.component (X.boundaryEndpoint b false))}:Finset X.CappedVertex) := by rw [← h]; simp
      simpa using hh
    apply congrArg Sum.inr
    apply Subtype.ext
    apply hE
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact False.elim (X.endpoint_ne a.val (h1.trans h2.symm))
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
    · exact False.elim (X.endpoint_ne a.val (h1.trans h2.symm))

theorem capped_simple (hE : X.SimpleEdges) (hF : X.SimpleFaces) :
    X.capped.SimpleEdges ∧ X.capped.SimpleFaces :=
  ⟨X.capped_simple_edges hE,X.capped_simple_faces hE hF⟩

#print axioms capped_simple
end
end TriComplex
end RandomThresholds
