import RandomThresholds.LocalGlobalArcGlueDisk

/-! Canonical private-vertex gluing of a fan patch along a proper old
boundary arc. Every new complementary interior vertex is fresh; this
prevents an existing target chord from identifying unrelated domain
simplices. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

def arcVertices (k : ℕ) (hk : k<b+3) : Finset (Fin D.n) :=
  univ.image (D.arcVertex k hk)

theorem arcVertex_mem (k : ℕ) (hk : k<b+3) (i : Fin (k+1)) :
    D.arcVertex k hk i∈D.arcVertices k hk := mem_image_of_mem _ (mem_univ i)

theorem indexedFanDisk_inducedRim (b : ℕ) (s : Finset (Fin (indexedFanDisk b).n))
    (hs : s∈(indexedFanDisk b).complex)
    (h : ∀ v∈s, ∃ i, v=(indexedFanDisk b).boundaryVertex i) :
    ∃ i, s⊆(indexedFanDisk b).rim i := by
  let e := FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ PUnit.{1})
  have hs' := (FiniteRelabel.mem_relabel (fanComplex b)).mp hs
  obtain ⟨i,hi⟩ := fan_face_subtriangle hs'
  refine ⟨i,?_⟩
  intro v hv
  obtain ⟨j,rfl⟩ := h v hv
  have hlabel (j : Fin (b+3)) : e ((indexedFanDisk b).boundaryVertex j)=Sum.inl j :=
    e.apply_symm_apply _
  have hm : Sum.inl j∈fanTriangle i := by
    rw [← hlabel j]
    exact hi (mem_map_of_mem e.toEmbedding hv)
  have hj : j∈indexEdge i := by rw [← fanTriangle_left i,mem_toLeft]; exact hm
  simp only [indexEdge,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl <;> simp [rim]

/-- A proper initial arc of a complex with no rim chords has no
unintended common faces if at least two complementary edges remain. -/
theorem shared_face_of_inducedRim (k : ℕ) (hk : 0<k) (hk' : k<b+3) (hcomp : k+2≤b+3)
    (hrim : ∀ s∈D.complex, (∀ v∈s,∃ i, v=D.boundaryVertex i) → ∃ i,s⊆D.rim i)
    (s : Finset (Fin D.n)) (hs : s∈D.complex) (hsub : s⊆D.arcVertices k hk') :
    ∃ i : Fin k, s⊆D.arcSide k hk' i := by
  obtain ⟨j,hj⟩ := hrim s hs (by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hsub hv)
    exact ⟨⟨i.val,by omega⟩,rfl⟩)
  have hne := (D.complex.isRelLowerSet_faces hs).1
  have hle := card_le_card hj
  have hcard : (D.rim j).card=2 := ((mem_sizeFaces _ _).mp (mem_filter.mp (D.rim_in_boundary j)).1).2
  rw [hcard] at hle
  by_cases hone : s.card=1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp hone
    obtain ⟨i,_,he⟩ := mem_image.mp (hsub (mem_singleton_self _))
    by_cases hlast : i.val=k
    · let q : Fin k := ⟨k-1,by omega⟩
      refine ⟨q, singleton_subset_iff.mpr ?_⟩
      rw [← he,D.arcSide_eq]
      have hi : q.succ=i := Fin.ext (by change k-1+1=i.val; omega)
      rw [hi]
      exact mem_insert_of_mem (mem_singleton_self _)
    · let q : Fin k := ⟨i.val,by omega⟩
      refine ⟨q,singleton_subset_iff.mpr ?_⟩
      rw [← he,D.arcSide_eq]
      have hi : q.castSucc=i := Fin.ext rfl
      rw [hi]
      exact mem_insert_self _ _
  · have h2 : s.card=2 := by
      have := card_pos.mpr hne
      omega
    have he : s=D.rim j := eq_of_subset_of_card_le hj (by rw [hcard,h2])
    rw [he] at hsub
    obtain ⟨i,_,hi⟩ := mem_image.mp (hsub (show D.boundaryVertex j∈D.rim j from by simp [rim]))
    obtain ⟨i',_,hi'⟩ := mem_image.mp (hsub (show D.boundaryVertex (j+1)∈D.rim j from by simp [rim]))
    have hv : i.val=j.val := congrArg Fin.val (D.boundary_inj hi)
    have hv' : i'.val=(j+1).val := congrArg Fin.val (D.boundary_inj hi')
    have hj' : j≠Fin.last (b+2) := by
      intro h
      rw [h,Fin.val_last] at hv
      omega
    rw [Fin.val_add_one,ite_eq_right hj'] at hv'
    have hjk : j.val<k := by omega
    exact ⟨⟨j.val,hjk⟩,he.subset⟩

end DiskDomain

namespace PrivatePatch
variable {b c k : ℕ} (D : DiskDomain b) (E : DiskDomain c)
  (hk : 0<k) (hD : k<b+3) (hE : k<c+3)

abbrev Vertex := Fin D.n ⊕ ↥((E.arcVertices k hE)ᶜ : Finset (Fin E.n))

def rightVertex (v : Fin E.n) : Vertex D E hE :=
  if h : v∈E.arcVertices k hE then
    Sum.inl (D.arcVertex k hD (Classical.choose (mem_image.mp h)))
  else Sum.inr ⟨v,mem_compl.mpr h⟩

theorem rightVertex_arc (i : Fin (k+1)) :
    rightVertex D E hD hE (E.arcVertex k hE i)=Sum.inl (D.arcVertex k hD i) := by
  unfold rightVertex
  rw [dite_eq_left (E.arcVertex_mem k hE i)]
  congr 2
  exact (E.arcVertex_injective k hE) (Classical.choose_spec (mem_image.mp (E.arcVertex_mem k hE i))).2

theorem rightVertex_private (v : Fin E.n) (hn : v∉E.arcVertices k hE) :
    rightVertex D E hD hE v=Sum.inr ⟨v,mem_compl.mpr hn⟩ := by simp [rightVertex,hn]

theorem rightVertex_injective : Function.Injective (rightVertex D E hD hE) := by
  intro v w h
  by_cases hv : v∈E.arcVertices k hE <;> by_cases hw : w∈E.arcVertices k hE
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [rightVertex_arc,rightVertex_arc] at h
    exact congrArg (E.arcVertex k hE) (D.arcVertex_injective k hD (Sum.inl_injective h))
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [rightVertex_arc,rightVertex_private _ _ _ _ _ hw] at h
    contradiction
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    rw [rightVertex_private _ _ _ _ _ hv,rightVertex_arc] at h
    contradiction
  · rw [rightVertex_private _ _ _ _ _ hv,rightVertex_private _ _ _ _ _ hw] at h
    exact congrArg Subtype.val (Sum.inr_injective h)

theorem common_iff (v : Fin D.n) (w : Fin E.n) :
    Sum.inl v=rightVertex D E hD hE w ↔ ∃ j : Fin (k+1), v=D.arcVertex k hD j ∧ w=E.arcVertex k hE j := by
  constructor
  · intro h
    by_cases hw : w∈E.arcVertices k hE
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      rw [rightVertex_arc] at h
      exact ⟨i,Sum.inl_injective h,rfl⟩
    · rw [rightVertex_private _ _ _ _ _ hw] at h
      contradiction
  · rintro ⟨i,rfl,rfl⟩
    rw [rightVertex_arc]

/-- A canonical actual arc gluing into private vertices. -/
def gluing (hcomp : k+2≤c+3)
    (hrim : ∀ s∈E.complex,(∀ v∈s,∃ i, v=E.boundaryVertex i) → ∃ i,s⊆E.rim i) :
    ArcGlue D E (Vertex D E hE) k :=
  ⟨hk,hD,hE,⟨Sum.inl,Sum.inl_injective⟩,⟨rightVertex D E hD hE,rightVertex_injective D E hD hE⟩,
    (fun v => by cases v with
      | inl v => exact Or.inl ⟨v,rfl⟩
      | inr v => exact Or.inr ⟨v.val,rightVertex_private D E hD hE v.val (mem_compl.mp v.property)⟩),
    common_iff D E hD hE,
    (fun s hs h => E.shared_face_of_inducedRim k hk hE hcomp hrim s hs (by
      intro v hv
      obtain ⟨w,he⟩ := h v hv
      obtain ⟨i,_,rfl⟩ := (common_iff D E hD hE w v).mp he
      exact E.arcVertex_mem k hE i))⟩

end PrivatePatch
end
end RandomThresholds.LocalGlobal
