import RandomThresholds.LocalGlobalArcDrawing
import Mathlib.Data.List.Rotate

/-! Cyclic list words, their actual disk drawings, and rotation of
the marked boundary indices. Rotation leaves area unchanged. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Fin.NatCast
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

def rotate (a : Fin (b+3)) : DiskDomain b where
  n := D.n
  complex := D.complex
  dimension_two := D.dimension_two
  diskHomeo := D.diskHomeo
  degree_le_two := D.degree_le_two
  edge_in_triangle := D.edge_in_triangle
  boundaryVertex i := D.boundaryVertex (i+a)
  boundary_inj := D.boundary_inj.comp (fun _ _ h => add_right_cancel h)
  boundarySide_inj := by
    intro i j h
    have h' : ({D.boundaryVertex (i+a),D.boundaryVertex ((i+a)+1)}:Finset _) =
      {D.boundaryVertex (j+a),D.boundaryVertex ((j+a)+1)} := by convert h using 3 <;> abel
    exact add_right_cancel (D.boundarySide_inj h')
  boundary_exact := by
    rw [D.boundary_exact]
    ext s
    constructor
    · intro hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨i-a,mem_univ _,by
        congr 2 <;> abel⟩
    · intro hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨i+a,mem_univ _,by congr 2; abel⟩

@[simp] theorem rotate_area (a : Fin (b+3)) : (D.rotate a).area=D.area := rfl

end DiskDomain

namespace WeakDrawnCircle
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ} (γ : WeakDrawnCircle K b)

def rotate (a : Fin (b+3)) : WeakDrawnCircle K b :=
  ⟨fun i => γ.vertex (i+a),fun i => by
    convert γ.edge (i+a) using 2; abel⟩

theorem rotate_word (n : ℕ) : (γ.rotate (n:Fin (b+3))).word=γ.word.rotate n := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hj'' : j < b+3 := by simpa using hj
    rw [(γ.rotate (n:Fin (b+3))).word_get ⟨j,hj''⟩,List.getElem_rotate]
    have he : ((j+n)%γ.word.length)<b+3 := by rw [γ.word_length]; exact Nat.mod_lt _ (by omega)
    rw [γ.word_get ⟨(j+n)%γ.word.length,he⟩]
    change γ.vertex (⟨j,hj''⟩+(n:Fin (b+3)))=γ.vertex ⟨(j+n)%γ.word.length,he⟩
    congr 1
    apply Fin.ext
    rw [Fin.val_add,Fin.val_natCast]
    change (j+n%(b+3))%(b+3)=(j+n)%γ.word.length
    rw [γ.word_length,Nat.add_mod_mod]

end WeakDrawnCircle

namespace WeakDrawnDisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ} {γ : WeakDrawnCircle K b}
  (d : WeakDrawnDisk γ)

def rotate (a : Fin (b+3)) : WeakDrawnDisk (γ.rotate a) :=
  ⟨d.domain.rotate a,d.vertexMap,d.simplicial,fun i => d.boundary_agrees (i+a)⟩

@[simp] theorem rotate_area (a : Fin (b+3)) : (d.rotate a).domain.area=d.domain.area := rfl

end WeakDrawnDisk

/-- A cyclic list word has an actual weak drawing with the specified
upper area bound. Words of length less than three are intentionally
excluded by the disk-domain definition. -/
def WordDrawing {ι : Type*} (K : AbstractSimplicialComplex ι) (w : List ι) (A : ℕ) : Prop :=
  ∃ b : ℕ, ∃ γ : WeakDrawnCircle K b, ∃ d : WeakDrawnDisk γ, γ.word=w ∧ d.domain.area≤A

namespace WordDrawing
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {w : List ι} {A B : ℕ}

theorem mono (h : WordDrawing K w A) (hAB : A≤B) : WordDrawing K w B := by
  obtain ⟨b,γ,d,hγ,hd⟩ := h
  exact ⟨b,γ,d,hγ,hd.trans hAB⟩

theorem length_ge (h : WordDrawing K w A) : 3≤w.length := by
  obtain ⟨b,γ,d,rfl,hd⟩ := h
  simp

theorem rotate (h : WordDrawing K w A) (n : ℕ) : WordDrawing K (w.rotate n) A := by
  obtain ⟨b,γ,d,rfl,hd⟩ := h
  exact ⟨b,γ.rotate n,d.rotate n,γ.rotate_word n,hd⟩

theorem append_swap {l r : List ι} (h : WordDrawing K (l++r) A) : WordDrawing K (r++l) A := by
  have h' := h.rotate l.length
  rwa [List.rotate_append_length_eq] at h'

/-- If a weak cyclic word has a short fan filling, it has a genuine
drawing of area at most the word's length. -/
theorem of_fan {b : ℕ} (γ : WeakDrawnCircle K b) (a : ι)
    (h : ∀ i, K.IsTriangle (γ.vertex i) (γ.vertex (i+1)) a) :
    WordDrawing K γ.word (b+3) :=
  ⟨b,γ,fanDrawing γ a h,rfl,by rw [fanDrawing_area]⟩

end WordDrawing
end
end RandomThresholds.LocalGlobal
