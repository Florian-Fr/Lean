import RandomThresholds.LocalGlobalWordDrawing

/-! Actual local primitive transformations of cyclic image words:
one-edge expansion by a three-triangle fan, and two-edge contraction
by a five-triangle fan (using one adjacent edge and a fresh copy of
one endpoint). This avoids chords already in the old disk and gives
a uniform cost of at most five actual triangles per elementary move. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace WeakDrawnCircle
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b c k : ℕ}
  (γ : WeakDrawnCircle K b) (η : WeakDrawnCircle K c)

theorem take_agrees (hD : k<b+3) (hE : k<c+3)
    (h : γ.word.take (k+1)=η.word.take (k+1)) (i : Fin (k+1)) :
    γ.vertex ⟨i.val,by omega⟩=η.vertex ⟨i.val,by omega⟩ := by
  have he := congrArg (fun l : List ι => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by rw [List.length_take,γ.word_length]; omega),
    List.getElem?_eq_getElem (by rw [List.length_take,η.word_length]; omega),
    List.getElem_take,List.getElem_take,Option.some.injEq] at he
  exact (γ.word_get ⟨i.val,by omega⟩).symm.trans (he.trans (η.word_get ⟨i.val,by omega⟩))

end WeakDrawnCircle

namespace WordDrawing
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {w : List ι} {A : ℕ}

/-- Attach an arbitrary protected-rim patch along a specified
initial word arc, with additive area and the exact output list. -/
theorem attach_patch (hw : WordDrawing K w A) {c k : ℕ} (η : WeakDrawnCircle K c)
    (e : WeakDrawnDisk η) (hk : 0<k) (hD : k<w.length) (hE : k<c+3)
    (hcomp : k+2≤c+3)
    (hrim : ∀ s∈e.domain.complex,(∀ v∈s,∃ i,v=e.domain.boundaryVertex i) → ∃ i,s⊆e.domain.rim i)
    (hprefix : w.take (k+1)=η.word.take (k+1)) :
    WordDrawing K (w.drop k ++ η.word.take 1 ++ (η.word.drop (k+1)).reverse) (A+e.domain.area) := by
  obtain ⟨b,γ,f,rfl,hf⟩ := hw
  have hD' : k<b+3 := by simpa only [γ.word_length] using hD
  have h (j : Fin (k+1)) : f.vertexMap (f.domain.arcVertex k hD' j) = e.vertexMap (e.domain.arcVertex k hE j) := by
    rw [DiskDomain.arcVertex,DiskDomain.arcVertex,f.boundary_agrees,e.boundary_agrees]
    exact γ.take_agrees η hD' hE hprefix j
  refine ⟨_,PrivatePatch.outCircle f e hk hD' hE hcomp hrim h,
    PrivatePatch.gluedDrawing f e hk hD' hE hcomp hrim h,
    PrivatePatch.outCircle_word f e hk hD' hE hcomp hrim h,?_⟩
  rw [PrivatePatch.gluedDrawing_area]
  omega

private def threeCircle (a b c : ι) (h : K.IsTriangle a b c) : WeakDrawnCircle K 0 where
  vertex := ![a,c,b]
  edge i := by
    fin_cases i
    · exact h.isEdge₁₃
    · exact h.isEdge₂₃.symm
    · exact h.isEdge₁₂.symm

private theorem threeCircle_word (a b c : ι) (h : K.IsTriangle a b c) :
    (threeCircle a b c h).word=[a,c,b] := by rfl

private theorem threeCircle_fan (a b c : ι) (h : K.IsTriangle a b c) (i : Fin 3) :
    K.IsTriangle ((threeCircle a b c h).vertex i) ((threeCircle a b c h).vertex (i+1)) b := by
  obtain ⟨t,ht,ha,hb,hc⟩ := K.isTriangle_iff.mp h
  fin_cases i
  · exact K.isTriangle_iff.mpr ⟨t,ht,ha,hc,hb⟩
  · exact K.isTriangle_iff.mpr ⟨t,ht,hc,hb,hb⟩
  · exact K.isTriangle_iff.mpr ⟨t,ht,hb,ha,hb⟩

private def fiveCircle (a b c z : ι) (h : K.IsTriangle a b c) (hz : K.IsEdge c z) : WeakDrawnCircle K 2 where
  vertex := ![a,b,c,z,c]
  edge i := by
    fin_cases i
    · exact h.isEdge₁₂
    · exact h.isEdge₂₃
    · exact hz
    · exact hz.symm
    · exact h.isEdge₁₃.symm

private theorem fiveCircle_word (a b c z : ι) (h : K.IsTriangle a b c) (hz : K.IsEdge c z) :
    (fiveCircle a b c z h hz).word=[a,b,c,z,c] := by rfl

private theorem fiveCircle_fan (a b c z : ι) (h : K.IsTriangle a b c) (hz : K.IsEdge c z) (i : Fin 5) :
    K.IsTriangle ((fiveCircle a b c z h hz).vertex i) ((fiveCircle a b c z h hz).vertex (i+1)) c := by
  obtain ⟨t,ht,ha,hb,hc⟩ := K.isTriangle_iff.mp h
  obtain ⟨s,hs,hc',hz'⟩ := K.isEdge_iff.mp hz
  fin_cases i
  · exact K.isTriangle_iff.mpr ⟨t,ht,ha,hb,hc⟩
  · exact K.isTriangle_iff.mpr ⟨t,ht,hb,hc,hc⟩
  · exact K.isTriangle_iff.mpr ⟨s,hs,hc',hz',hc'⟩
  · exact K.isTriangle_iff.mpr ⟨s,hs,hz',hc',hc'⟩
  · exact K.isTriangle_iff.mpr ⟨t,ht,hc,ha,hc⟩

/-- Expand a single edge across a triangle, with only three added
domain triangles. -/
theorem primitive_expand (a b c : ι) (l : List ι) (h : K.IsTriangle a b c)
    (hw : WordDrawing K (a::c::l) A) : WordDrawing K (a::b::c::l) (A+3) := by
  let η := threeCircle a b c h
  let e := fanDrawing η b (threeCircle_fan a b c h)
  have he := attach_patch hw η e (k:=1) (by decide)
    (by simp) (by decide) (by decide) (DiskDomain.indexedFanDisk_inducedRim 0) (by simp [η,threeCircle_word])
  have hea : e.domain.area=3 := fanDrawing_area _ _ _
  rw [hea] at he
  have hword : (a::c::l).drop 1 ++ η.word.take 1 ++ (η.word.drop (1+1)).reverse = (c::l)++[a,b] := by
    simp [η,threeCircle_word]
  rw [hword] at he
  exact he.append_swap

/-- Contract a two-edge arc across a triangle, using one more original
edge and a fresh copy of the surviving endpoint. The complement
of the patch has two edges, so the construction does not identify
an old chord. Its cost is five actual triangles. -/
theorem primitive_contract (a b c z : ι) (l : List ι) (h : K.IsTriangle a b c) (hz : K.IsEdge c z)
    (hw : WordDrawing K (a::b::c::z::l) A) : WordDrawing K (a::c::z::l) (A+5) := by
  let η := fiveCircle a b c z h hz
  let e := fanDrawing η c (fiveCircle_fan a b c z h hz)
  have he := attach_patch hw η e (k:=3) (by decide)
    (by simp) (by decide) (by decide) (DiskDomain.indexedFanDisk_inducedRim 2) (by simp [η,fiveCircle_word])
  have hea : e.domain.area=5 := fanDrawing_area _ _ _
  rw [hea] at he
  have hword : (a::b::c::z::l).drop 3 ++ η.word.take 1 ++ (η.word.drop (3+1)).reverse =
      (z::l)++[a,c] := by simp [η,fiveCircle_word]
  rw [hword] at he
  exact he.append_swap

theorem primitive_insert_loop (a b : ι) (l : List ι) (h : K.IsEdge a b)
    (hw : WordDrawing K (a::b::l) A) : WordDrawing K (a::a::b::l) (A+3) :=
  primitive_expand a a b l h.isTriangle_left hw

theorem primitive_delete_loop (a b z : ι) (l : List ι) (h : K.IsEdge a b) (hz : K.IsEdge b z)
    (hw : WordDrawing K (a::a::b::z::l) A) : WordDrawing K (a::b::z::l) (A+5) :=
  primitive_contract a a b z l h.isTriangle_left hz hw

/-- Three positions in one target simplex have an actual fan drawing
with three triangles, including repeated labels. -/
theorem triangle_word (a b c : ι) (h : K.IsTriangle a b c) : WordDrawing K [a,b,c] 3 := by
  have h' := K.isTriangle_iff.mpr (by
    obtain ⟨t,ht,ha,hb,hc⟩ := K.isTriangle_iff.mp h
    exact ⟨t,ht,ha,hc,hb⟩ : ∃ t∈K,a∈t ∧ c∈t ∧ b∈t)
  exact of_fan (threeCircle a c b h') c (threeCircle_fan a c b h')

end WordDrawing
end
end RandomThresholds.LocalGlobal
