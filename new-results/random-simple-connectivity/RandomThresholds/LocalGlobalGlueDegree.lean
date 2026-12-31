import RandomThresholds.LocalGlobalCollarDegree

/-! Actual coface cardinality in the glued complex: the disjoint
old and private collar triangle families are counted separately. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

/-- Number of actual three-vertex faces containing a given set. -/
def cofaceDegree {α : Type*} [Fintype α] [DecidableEq α]
    (A : AbstractSimplicialComplex α) (s : Finset α) : ℕ :=
  ((RimGluing.finiteFaces A 3).filter (s ⊆ ·)).card

theorem cofaceDegree_sizeFaces {n : ℕ} (A : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n))
    (hs : s.card=2) : cofaceDegree A s = ((sizeFaces A 3).filter fun t => s∈t.powersetCard 2).card := by
  unfold cofaceDegree
  congr 1
  ext t
  simp only [mem_filter,RimGluing.mem_finiteFaces,mem_sizeFaces,mem_powersetCard,hs,and_true]

namespace RimGluing
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
variable {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
variable {K : AbstractSimplicialComplex ι} {b : ℕ} (G : RimGluing A B K b)

def leftTriangles (_G : RimGluing A B K b) : Finset (Finset (α ⊕ β)) :=
  (finiteFaces A 3).image (fun s => s.image (Sum.inl : α → α ⊕ β))
def rightTriangles (_G : RimGluing A B K b) : Finset (Finset (α ⊕ β)) :=
  (finiteFaces B 3).image (fun s => s.image (Sum.inr : β → α ⊕ β))
def collarTriangles : Finset (Finset (α ⊕ β)) :=
  univ.image G.orderedTriangle

theorem leftTriangles_disjoint_right : Disjoint G.leftTriangles G.rightTriangles := by
  rw [disjoint_left]
  intro s hs ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,_,heq⟩ := mem_image.mp ht
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [(mem_finiteFaces _ _ _).mp ha |>.2]; decide)
  have hm : Sum.inl v ∈ a.image (Sum.inl : α → α ⊕ β) := mem_image_of_mem _ hv
  rw [← heq] at hm
  simp at hm

omit [Fintype β] in
theorem leftTriangles_disjoint_collar : Disjoint G.leftTriangles G.collarTriangles := by
  rw [disjoint_left]
  intro s hs ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨r,_,heq⟩ := mem_image.mp ht
  have hm := G.orderedTriangle_has_right r
  rw [heq] at hm
  simp at hm

omit [Fintype α] in
theorem rightTriangles_disjoint_collar : Disjoint G.rightTriangles G.collarTriangles := by
  rw [disjoint_left]
  intro s hs ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨r,_,heq⟩ := mem_image.mp ht
  have hm := G.orderedTriangle_has_left r
  rw [heq] at hm
  simp at hm

theorem cofaceDegree_formula (s : Finset (α ⊕ β)) :
    cofaceDegree G.orderedGlue s =
    (G.leftTriangles.filter (s ⊆ ·)).card + (G.rightTriangles.filter (s ⊆ ·)).card +
      (G.collarTriangles.filter (s ⊆ ·)).card := by
  unfold cofaceDegree
  rw [G.orderedGlue_triangles]
  change ((G.leftTriangles ∪ G.rightTriangles ∪ G.collarTriangles).filter (s ⊆ ·)).card = _
  rw [filter_union,filter_union,card_union_of_disjoint,card_union_of_disjoint]
  · exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) G.leftTriangles_disjoint_right
  · apply disjoint_union_left.mpr
    exact ⟨Disjoint.mono (filter_subset _ _) (filter_subset _ _) G.leftTriangles_disjoint_collar,
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) G.rightTriangles_disjoint_collar⟩

theorem card_filter_image {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (S : Finset V) (p : W → Prop) [DecidablePred p] :
    ((S.image f).filter p).card = (S.filter (p ∘ f)).card := by
  classical
  have he : (S.image f).filter p = (S.filter (p ∘ f)).image f := by
    ext x
    simp only [mem_filter,mem_image,Function.comp_apply]
    constructor
    · rintro ⟨⟨y,hy,hxy⟩,hp⟩
      exact ⟨y,⟨hy,hxy.symm ▸ hp⟩,hxy⟩
    · rintro ⟨y,⟨hy,hp⟩,hxy⟩
      exact ⟨⟨y,hy,hxy⟩,hxy ▸ hp⟩
  rw [he,card_image_of_injective _ hf]

omit [Fintype β] in
theorem leftTriangles_cofaces (s : Finset α) :
    (G.leftTriangles.filter (s.image Sum.inl ⊆ ·)).card = cofaceDegree A s := by
  rw [leftTriangles,card_filter_image _ (image_injective Sum.inl_injective)]
  unfold cofaceDegree
  congr 1
  ext t
  simp only [mem_filter,Function.comp_apply,image_subset_image_iff Sum.inl_injective]

omit [Fintype α] in
theorem rightTriangles_cofaces (s : Finset β) :
    (G.rightTriangles.filter (s.image Sum.inr ⊆ ·)).card = cofaceDegree B s := by
  rw [rightTriangles,card_filter_image _ (image_injective Sum.inr_injective)]
  unfold cofaceDegree
  congr 1
  ext t
  simp only [mem_filter,Function.comp_apply,image_subset_image_iff Sum.inr_injective]

omit [Fintype α] in
theorem rightTriangles_no_left {s : Finset (α ⊕ β)} {a : α} (ha : Sum.inl a ∈ s) :
    (G.rightTriangles.filter (s ⊆ ·)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨⟨u,hu,rfl⟩,hsub⟩ := (show (∃ u ∈ finiteFaces B 3,u.image Sum.inr=t) ∧ s⊆t from
    ⟨mem_image.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
  have hm := hsub ha
  simp at hm

omit [Fintype β] in
theorem leftTriangles_no_right {s : Finset (α ⊕ β)} {a : β} (ha : Sum.inr a ∈ s) :
    (G.leftTriangles.filter (s ⊆ ·)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨⟨u,hu,rfl⟩,hsub⟩ := (show (∃ u ∈ finiteFaces A 3,u.image Sum.inl=t) ∧ s⊆t from
    ⟨mem_image.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
  have hm := hsub ha
  simp at hm

omit [Fintype α] [Fintype β] in
theorem collarTriangles_cofaces (s : Finset (Fin (b+3) × Fin 2)) :
    (G.collarTriangles.filter (s.image G.annulusVertex ⊆ ·)).card = (cylinderCofaceIndices s).card := by
  rw [collarTriangles,card_filter_image _ G.orderedTriangle_injective]
  congr 1
  ext r
  simp only [mem_filter,Function.comp_apply,orderedTriangle,image_subset_image_iff G.annulusVertex.injective,
    mem_cylinderCofaceIndices,mem_univ,true_and]

omit [Fintype α] [Fintype β] in
/-- Same-level edges in the collar are exactly old indexed rim sides. -/
theorem leftEdge_collar_iff {s : Finset α} (hs : s.card=2) :
    s.image (Sum.inl : α → α ⊕ β) ∈ G.collarPre ↔ ∃ i, s={G.leftRim i,G.leftRim (i+1)} := by
  constructor
  · intro h
    obtain ⟨t,ht,heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    have hzero (p : Fin (b+3) × Fin 2) (hp : p∈t) : p.2=0 := by
      have h' := mem_image_of_mem G.annulusVertex hp
      rw [heq] at h'
      rcases p with ⟨i,k⟩
      rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
      · rfl
      · simp at h'
    have ht2 : t.card=2 := by
      have h := congrArg Finset.card heq
      rw [card_image_of_injective _ G.annulusVertex.injective,card_image_of_injective _ Sum.inl_injective,hs] at h
      exact h
    obtain ⟨⟨i,k⟩,⟨j,l⟩,hij,rfl⟩ := card_eq_two.mp ht2
    have hk := hzero (i,k) (mem_insert_self _ _)
    have hl := hzero (j,l) (mem_insert_of_mem (mem_singleton_self _))
    change k=0 at hk
    change l=0 at hl
    subst k
    subst l
    have hij' : i≠j := fun h => hij (by rw [h])
    obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
    have hi := (mem_cylinderStaircase.mp (hr (mem_insert_self _ _))).1
    have hj := (mem_cylinderStaircase.mp (hr (mem_insert_of_mem (mem_singleton_self _)))).1
    have hidx := indexEdge_eq_of_contains hij' hi hj
    refine ⟨r.2,image_injective (show Function.Injective (Sum.inl : α → α ⊕ β) from Sum.inl_injective) ?_⟩
    rw [← heq]
    have he : ({G.leftRim r.2,G.leftRim (r.2+1)}:Finset α) = (indexEdge r.2).image G.leftRim := by simp [indexEdge]
    rw [he,hidx]
    simp
  · rintro ⟨i,rfl⟩
    have hmem : ({(i,(0:Fin 2)),(i+1,0)} : Finset _) ∈ (indexCycleComplex b).orderedCylinder := by
      apply AbstractSimplicialComplex.mem_orderedCylinder_iff_exists_subset_cylinderStaircase.mpr
      refine ⟨⟨_,mem_insert_self _ _⟩,indexEdge i,indexEdge_mem i,max i (i+1),?_,?_⟩
      · rcases le_total i (i+1) with h|h
        · simp [indexEdge,max_eq_right h]
        · simp [indexEdge,max_eq_left h]
      · intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact mem_cylinderStaircase.mpr ⟨by simp [indexEdge],Or.inl ⟨rfl,le_max_left _ _⟩⟩
        · exact mem_cylinderStaircase.mpr ⟨by simp [indexEdge],Or.inl ⟨rfl,le_max_right _ _⟩⟩
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,hmem,by simp⟩

omit [Fintype α] [Fintype β] in
theorem rightEdge_collar_iff {s : Finset β} (hs : s.card=2) :
    s.image (Sum.inr : β → α ⊕ β) ∈ G.collarPre ↔ ∃ i, s={G.rightRim i,G.rightRim (i+1)} := by
  constructor
  · intro h
    obtain ⟨t,ht,heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    have hone (p : Fin (b+3) × Fin 2) (hp : p∈t) : p.2=1 := by
      have h' := mem_image_of_mem G.annulusVertex hp
      rw [heq] at h'
      rcases p with ⟨i,k⟩
      rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
      · simp at h'
      · rfl
    have ht2 : t.card=2 := by
      have h := congrArg Finset.card heq
      rw [card_image_of_injective _ G.annulusVertex.injective,card_image_of_injective _ Sum.inr_injective,hs] at h
      exact h
    obtain ⟨⟨i,k⟩,⟨j,l⟩,hij,rfl⟩ := card_eq_two.mp ht2
    have hk := hone (i,k) (mem_insert_self _ _)
    have hl := hone (j,l) (mem_insert_of_mem (mem_singleton_self _))
    change k=1 at hk
    change l=1 at hl
    subst k
    subst l
    have hij' : i≠j := fun h => hij (by rw [h])
    obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
    have hi := (mem_cylinderStaircase.mp (hr (mem_insert_self _ _))).1
    have hj := (mem_cylinderStaircase.mp (hr (mem_insert_of_mem (mem_singleton_self _)))).1
    have hidx := indexEdge_eq_of_contains hij' hi hj
    refine ⟨r.2,image_injective (show Function.Injective (Sum.inr : β → α ⊕ β) from Sum.inr_injective) ?_⟩
    rw [← heq]
    have he : ({G.rightRim r.2,G.rightRim (r.2+1)}:Finset β) = (indexEdge r.2).image G.rightRim := by simp [indexEdge]
    rw [he,hidx]
    simp
  · rintro ⟨i,rfl⟩
    have hmem : ({(i,(1:Fin 2)),(i+1,1)} : Finset _) ∈ (indexCycleComplex b).orderedCylinder := by
      apply AbstractSimplicialComplex.mem_orderedCylinder_iff_exists_subset_cylinderStaircase.mpr
      refine ⟨⟨_,mem_insert_self _ _⟩,indexEdge i,indexEdge_mem i,min i (i+1),?_,?_⟩
      · rcases le_total i (i+1) with h|h
        · simp [indexEdge,min_eq_left h]
        · simp [indexEdge,min_eq_right h]
      · intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact mem_cylinderStaircase.mpr ⟨by simp [indexEdge],Or.inr ⟨rfl,min_le_left _ _⟩⟩
        · exact mem_cylinderStaircase.mpr ⟨by simp [indexEdge],Or.inr ⟨rfl,min_le_right _ _⟩⟩
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨_,hmem,by simp⟩

omit [Fintype α] [Fintype β] in
theorem collar_coface_zero_of_not_mem {s : Finset (α ⊕ β)} (hs : s.Nonempty)
    (hn : s ∉ G.collarPre) : (G.collarTriangles.filter (s ⊆ ·)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨r,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  have hmem : G.orderedTriangle r ∈ G.collarPre :=
    PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨staircaseTriangle r,staircaseTriangle_mem r,rfl⟩
  exact hn ((G.collarPre.isRelLowerSet_faces hmem).2 (mem_filter.mp ht).2 hs)

theorem cofaceDegree_inl (s : Finset α) (hs : s.card=2) :
    cofaceDegree G.orderedGlue (s.image Sum.inl) = cofaceDegree A s +
      if ∃ i, s={G.leftRim i,G.leftRim (i+1)} then 1 else 0 := by
  classical
  rw [G.cofaceDegree_formula,G.leftTriangles_cofaces]
  obtain ⟨a,ha⟩ : s.Nonempty := card_pos.mp (by omega)
  rw [G.rightTriangles_no_left (mem_image_of_mem _ ha),add_zero]
  by_cases h : ∃ i, s={G.leftRim i,G.leftRim (i+1)}
  · rw [ite_eq_left h]
    obtain ⟨i,rfl⟩ := h
    have hc := (G.leftEdge_collar_iff hs).mpr ⟨i,rfl⟩
    let t : Finset (Fin (b+3) × Fin 2) := {(i,0),(i+1,0)}
    have he : t.image G.annulusVertex = ({G.leftRim i,G.leftRim (i+1)}:Finset α).image Sum.inl := by simp [t]
    obtain ⟨u,hu,heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hc
    have hut : u=t := image_injective G.annulusVertex.injective (heq.trans he.symm)
    subst u
    rw [← he,G.collarTriangles_cofaces]
    rw [same_level_coface_count i (i+1) (index_ne_next i) 0 hu]
  · rw [ite_eq_right h,G.collar_coface_zero_of_not_mem ((show s.Nonempty from ⟨a,ha⟩).image _) (fun hc =>
      h ((G.leftEdge_collar_iff hs).mp hc))]

theorem cofaceDegree_inr (s : Finset β) (hs : s.card=2) :
    cofaceDegree G.orderedGlue (s.image Sum.inr) = cofaceDegree B s +
      if ∃ i, s={G.rightRim i,G.rightRim (i+1)} then 1 else 0 := by
  classical
  rw [G.cofaceDegree_formula,G.rightTriangles_cofaces]
  obtain ⟨a,ha⟩ : s.Nonempty := card_pos.mp (by omega)
  rw [G.leftTriangles_no_right (mem_image_of_mem _ ha),zero_add]
  by_cases h : ∃ i, s={G.rightRim i,G.rightRim (i+1)}
  · rw [ite_eq_left h]
    obtain ⟨i,rfl⟩ := h
    have hc := (G.rightEdge_collar_iff hs).mpr ⟨i,rfl⟩
    let t : Finset (Fin (b+3) × Fin 2) := {(i,1),(i+1,1)}
    have he : t.image G.annulusVertex = ({G.rightRim i,G.rightRim (i+1)}:Finset β).image Sum.inr := by simp [t]
    obtain ⟨u,hu,heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hc
    have hut : u=t := image_injective G.annulusVertex.injective (heq.trans he.symm)
    subst u
    rw [← he,G.collarTriangles_cofaces]
    rw [same_level_coface_count i (i+1) (index_ne_next i) 1 hu]
  · rw [ite_eq_right h,G.collar_coface_zero_of_not_mem ((show s.Nonempty from ⟨a,ha⟩).image _) (fun hc =>
      h ((G.rightEdge_collar_iff hs).mp hc))]

theorem cofaceDegree_cross (i j : Fin (b+3))
    (hs : ({(i,(0:Fin 2)),(j,1)}:Finset _) ∈ (indexCycleComplex b).orderedCylinder) :
    cofaceDegree G.orderedGlue {Sum.inl (G.leftRim i),Sum.inr (G.rightRim j)} = 2 := by
  rw [G.cofaceDegree_formula,G.leftTriangles_no_right (mem_insert_of_mem (mem_singleton_self _)),
    G.rightTriangles_no_left (mem_insert_self _ _),zero_add,zero_add]
  rw [← show ({(i,(0:Fin 2)),(j,1)}:Finset _).image G.annulusVertex =
    {Sum.inl (G.leftRim i),Sum.inr (G.rightRim j)} by simp,
    G.collarTriangles_cofaces,cross_level_coface_count i j hs]

end RimGluing
end
end RandomThresholds.LocalGlobal
