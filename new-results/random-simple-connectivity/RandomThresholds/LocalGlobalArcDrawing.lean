import RandomThresholds.LocalGlobalFanPatch

/-! Glue genuine weak drawings along equal target labels on a proper
initial arc. The domain has private patch vertices, additive actual
area, and precisely the concatenated complementary word. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace WeakDrawnCircle
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}

def word (γ : WeakDrawnCircle K b) : List ι := List.ofFn γ.vertex

@[simp] theorem word_length (γ : WeakDrawnCircle K b) : γ.word.length=b+3 := by simp [word]

theorem word_get (γ : WeakDrawnCircle K b) (i : Fin (b+3)) : γ.word[i.val]'(by rw [γ.word_length]; exact i.isLt)=γ.vertex i := by
  exact List.getElem_ofFn _

end WeakDrawnCircle

namespace PrivatePatch
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b c k : ℕ}
  {γ : WeakDrawnCircle K b} {η : WeakDrawnCircle K c}
  (f : WeakDrawnDisk γ) (e : WeakDrawnDisk η)
  (hk : 0<k) (hD : k<b+3) (hE : k<c+3) (hcomp : k+2≤c+3)
  (hrim : ∀ s∈e.domain.complex,(∀ v∈s,∃ i,v=e.domain.boundaryVertex i) → ∃ i,s⊆e.domain.rim i)

abbrev G := gluing f.domain e.domain hk hD hE hcomp hrim

def map : Vertex f.domain e.domain hE → ι := Sum.elim f.vertexMap (e.vertexMap ∘ Subtype.val)

theorem map_left (v : Fin f.domain.n) :
    map f e hE (Sum.inl v)=f.vertexMap v := rfl

theorem map_right
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j))
    (v : Fin e.domain.n) :
    map f e hE (rightVertex f.domain e.domain hD hE v)=e.vertexMap v := by
  by_cases hv : v∈e.domain.arcVertices k hE
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [rightVertex_arc,map_left,h]
  · rw [rightVertex_private _ _ _ _ _ hv]
    rfl

theorem map_simplicial
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j)) :
    IsSimplicialVertexMap (G f e hk hD hE hcomp hrim).complex K (map f e hE) := by
  let g := G f e hk hD hE hcomp hrim
  intro s hs
  rcases g.mem_complex.mp hs with hs|hs
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨u,hu,hm⟩ := f.simplicial t ht
    refine ⟨u,hu,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hm w hw
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨u,hu,hm⟩ := e.simplicial t ht
    refine ⟨u,hu,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    change map f e hE (rightVertex f.domain e.domain hD hE w)∈u
    rw [map_right f e hD hE h]
    exact hm w hw

def gluedDomain : DiskDomain (ArcGlue.outB (b:=b) (c:=c) (k:=k)) :=
  (G f e hk hD hE hcomp hrim).diskDomain hcomp

def gluedVertexMap : Fin (gluedDomain f e hk hD hE hcomp hrim).n → ι :=
  map f e hE ∘ FiniteRelabel.equivFin (V:=Vertex f.domain e.domain hE)

theorem gluedVertexMap_simplicial
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j)) :
    IsSimplicialVertexMap (gluedDomain f e hk hD hE hcomp hrim).complex K
      (gluedVertexMap f e hk hD hE hcomp hrim) := by
  intro s hs
  let g := G f e hk hD hE hcomp hrim
  have hs' := (FiniteRelabel.mem_relabel g.complex).mp hs
  obtain ⟨t,ht,hm⟩ := map_simplicial f e hk hD hE hcomp hrim h _ hs'
  exact ⟨t,ht,fun v hv => hm _ (mem_map_of_mem _ hv)⟩

def outCircle
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j)) :
    WeakDrawnCircle K (ArcGlue.outB (b:=b) (c:=c) (k:=k)) where
  vertex i := gluedVertexMap f e hk hD hE hcomp hrim ((gluedDomain f e hk hD hE hcomp hrim).boundaryVertex i)
  edge i := by
    let N := gluedDomain f e hk hD hE hcomp hrim
    obtain ⟨t,ht,hm⟩ := gluedVertexMap_simplicial f e hk hD hE hcomp hrim h (N.rim i) (N.rim_face i)
    exact K.isEdge_iff.mpr ⟨t,ht,hm _ (show N.boundaryVertex i∈N.rim i from by simp [DiskDomain.rim]),hm _ (show N.boundaryVertex (i+1)∈N.rim i from by simp [DiskDomain.rim])⟩

def gluedDrawing
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j)) :
    WeakDrawnDisk (outCircle f e hk hD hE hcomp hrim h) :=
  ⟨gluedDomain f e hk hD hE hcomp hrim,gluedVertexMap f e hk hD hE hcomp hrim,
    gluedVertexMap_simplicial f e hk hD hE hcomp hrim h,fun _ => rfl⟩

theorem gluedDrawing_area
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j)) :
    (gluedDrawing f e hk hD hE hcomp hrim h).domain.area=f.domain.area+e.domain.area :=
  (G f e hk hD hE hcomp hrim).diskDomain_area hcomp

theorem outCircle_vertex
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j))
    (i : Fin (ArcGlue.outB (b:=b) (c:=c) (k:=k)+3)) :
    (outCircle f e hk hD hE hcomp hrim h).vertex i =
      map f e hE ((G f e hk hD hE hcomp hrim).outerWord hcomp i) := by
  change map f e hE (FiniteRelabel.equivFin (V:=Vertex f.domain e.domain hE)
    ((FiniteRelabel.equivFin (V:=Vertex f.domain e.domain hE)).symm ((G f e hk hD hE hcomp hrim).outerWord hcomp i)))=_
  rw [Equiv.apply_symm_apply]

/-- The actual outgoing cyclic word, not just its perimeter: the
left complementary arc, then the start vertex of the right arc,
then the reversed remaining right complementary arc. -/
theorem outCircle_word
    (h : ∀ j : Fin (k+1), f.vertexMap (f.domain.arcVertex k hD j)=e.vertexMap (e.domain.arcVertex k hE j)) :
    (outCircle f e hk hD hE hcomp hrim h).word =
      γ.word.drop k ++ η.word.take 1 ++ (η.word.drop (k+1)).reverse := by
  let g := G f e hk hD hE hcomp hrim
  have hlen := g.outB_length hcomp
  have hL : k<b+3 := hD
  have hR : k<c+3 := hE
  apply List.ext_getElem
  · simp only [WeakDrawnCircle.word_length,List.length_append,List.length_drop,List.length_take,List.length_reverse]
    rw [hlen]
    unfold ArcGlue.outLength ArcGlue.leftLength ArcGlue.rightLength
    omega
  · intro j hj hj'
    let i : Fin (ArcGlue.outB (b:=b) (c:=c) (k:=k)+3) := ⟨j,by
      rw [(outCircle f e hk hD hE hcomp hrim h).word_length] at hj
      exact hj⟩
    have hji : (outCircle f e hk hD hE hcomp hrim h).word[j] =
        (outCircle f e hk hD hE hcomp hrim h).vertex i := (outCircle f e hk hD hE hcomp hrim h).word_get i
    rw [hji,outCircle_vertex]
    let L := ArcGlue.leftLength (b:=b) (k:=k)
    have hlenL : (γ.word.drop k).length=L := by simp [L,ArcGlue.leftLength]
    have hlenR : (η.word.take 1).length=1 := by simp
    rcases lt_trichotomy j L with hjl|hjl|hjl
    · have hi : i.val<ArcGlue.leftLength (b:=b) (k:=k) := hjl
      rw [g.outerWord_left hcomp i hi]
      change f.vertexMap (f.domain.boundaryVertex ⟨k+j,by dsimp [L,ArcGlue.leftLength] at hjl; omega⟩)=_
      rw [f.boundary_agrees,List.getElem_append_left (by rw [List.length_append,hlenL,hlenR]; omega),
        List.getElem_append_left (by rwa [hlenL]),List.getElem_drop]
      exact (γ.word_get ⟨k+j,by dsimp [L,ArcGlue.leftLength] at hjl; omega⟩).symm
    · have hi : i.val=ArcGlue.leftLength (b:=b) (k:=k) := hjl
      rw [g.outerWord_joint hcomp i hi]
      change map f e hE (rightVertex f.domain e.domain hD hE (e.domain.boundaryVertex 0))=_
      rw [map_right f e hD hE h,e.boundary_agrees,
        List.getElem_append_left (by rw [List.length_append,hlenL,hlenR]; omega),
        List.getElem_append_right (by rw [hlenL,hjl]),List.getElem_take]
      have he : j-(γ.word.drop k).length=0 := by rw [hlenL,hjl,Nat.sub_self]
      convert (η.word_get 0).symm using 1
      congr 1
    · have hi : ArcGlue.leftLength (b:=b) (k:=k) < i.val := hjl
      rw [g.outerWord_right hcomp i hi]
      change map f e hE (rightVertex f.domain e.domain hD hE (e.domain.boundaryVertex ⟨c+3-(j-L),by have hpos : 0<j-L := Nat.sub_pos_of_lt hjl; omega⟩))=_
      rw [map_right f e hD hE h,e.boundary_agrees,
        List.getElem_append_right (by rw [List.length_append,hlenL,hlenR]; omega),
        List.getElem_reverse,List.getElem_drop]
      have hj'' : j<ArcGlue.outLength (b:=b) (c:=c) (k:=k) := i.isLt.trans_le hlen.le
      change j<L+(c+3-k) at hj''
      have hb : c+3-(j-L)<c+3 := by have hpos : 0<j-L := Nat.sub_pos_of_lt hjl; omega
      convert (η.word_get ⟨c+3-(j-L),hb⟩).symm using 1
      congr 1
      simp only [List.length_append,hlenL,hlenR,List.length_drop,η.word_length]
      omega

end PrivatePatch
end
end RandomThresholds.LocalGlobal
