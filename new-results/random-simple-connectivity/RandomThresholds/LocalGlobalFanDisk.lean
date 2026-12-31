import RandomThresholds.LocalGlobalFanChart

/-! Actual finite fan disks, their exact degree-one rims, and
linear-area simplicial drawings through a common apex. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

def fanTriangle {b : ℕ} (i : Fin (b+3)) : Finset (Fin (b+3) ⊕ PUnit.{1}) :=
  insert (fanApex b) ((indexEdge i).image Sum.inl)

theorem fanTriangle_card {b : ℕ} (i : Fin (b+3)) : (fanTriangle i).card=3 := by
  rw [fanTriangle,card_insert_of_notMem,card_image_of_injective _ Sum.inl_injective,indexEdge_card]
  simp [fanApex]

theorem fanTriangle_mem {b : ℕ} (i : Fin (b+3)) : fanTriangle i∈fanComplex b := by
  have h := AbstractSimplicialComplex.map_inl_mem_cone_iff.mpr (indexEdge_mem i)
  have hm : (indexEdge i).image (Sum.inl : Fin (b+3) → Fin (b+3) ⊕ PUnit.{1})∈fanComplex b := by
    rw [← show (indexEdge i).map (Function.Embedding.inl : Fin (b+3) ↪ Fin (b+3) ⊕ PUnit.{1}) = (indexEdge i).image Sum.inl from by rw [map_eq_image]; rfl]
    exact h
  exact (isCone_cone (indexCycleComplex b)).insert_mem hm

theorem fanTriangle_left {b : ℕ} (i : Fin (b+3)) : (fanTriangle i).toLeft=indexEdge i := by
  ext x
  simp [fanTriangle,fanApex,indexEdge]

theorem fanTriangle_injective (b : ℕ) : Function.Injective (@fanTriangle b) := by
  intro i j h
  apply cycle_pair_inj
  have he := congrArg Finset.toLeft h
  rwa [fanTriangle_left,fanTriangle_left] at he

theorem fan_face_subtriangle {b : ℕ} {s : Finset (Fin (b+3) ⊕ PUnit.{1})} (hs : s∈fanComplex b) :
    ∃ i, s⊆fanTriangle i := by
  have h := (AbstractSimplicialComplex.mem_cone_iff.mp hs).2
  obtain ⟨i,hi⟩ : ∃ i : Fin (b+3),s.toLeft ⊆ indexEdge i := by
    rcases h with h|h
    · exact ⟨0,by rw [h]; simp⟩
    · obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp h
      exact ⟨i,hi⟩
  refine ⟨i,?_⟩
  intro x hx
  cases x with
  | inl a =>
    have ha := hi (Finset.mem_toLeft.mpr hx)
    exact mem_insert_of_mem (mem_image_of_mem _ ha)
  | inr a =>
    cases a
    exact mem_insert_self _ _

theorem fan_dimension_two (b : ℕ) : ∀ s∈fanComplex b,s.card≤3 := by
  intro s hs
  obtain ⟨i,hi⟩ := fan_face_subtriangle hs
  simpa only [fanTriangle_card] using card_le_card hi

theorem fan_triangles (b : ℕ) : RimGluing.finiteFaces (fanComplex b) 3 = univ.image fanTriangle := by
  ext s
  rw [RimGluing.mem_finiteFaces]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,hi⟩ := fan_face_subtriangle hs
    exact mem_image.mpr ⟨i,mem_univ _,(eq_of_subset_of_card_le hi (by rw [hc,fanTriangle_card])).symm⟩
  · intro hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact ⟨fanTriangle_mem i, fanTriangle_card i⟩

theorem fan_triangle_count (b : ℕ) : (RimGluing.finiteFaces (fanComplex b) 3).card=b+3 := by
  rw [fan_triangles,card_image_of_injective _ (fanTriangle_injective b),card_univ,Fintype.card_fin]

theorem fan_coface_count {b : ℕ} {s : Finset (Fin (b+3) ⊕ PUnit.{1})} (hs : s∈RimGluing.finiteFaces (fanComplex b) 2) :
    cofaceDegree (fanComplex b) s=if fanApex b∈s then 2 else 1 := by
  unfold cofaceDegree
  rw [fan_triangles,RimGluing.card_filter_image _ (fanTriangle_injective b)]
  obtain ⟨hmem,hcard⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
  have hleft (a : Fin (b+3)) (i : Fin (b+3)) : Sum.inl a∈fanTriangle i ↔ a∈indexEdge i := by
    rw [← fanTriangle_left i,Finset.mem_toLeft]
  have hright (a : PUnit.{1}) (i : Fin (b+3)) : Sum.inr a∈fanTriangle i := by cases a; exact mem_insert_self _ _
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [ite_eq_right (by simp [fanApex])]
      have hxy' : x≠y := fun h => hxy (by rw [h])
      obtain ⟨i,hi⟩ := fan_face_subtriangle hmem
      have he := indexEdge_eq_of_contains hxy' ((hleft x i).mp (hi (mem_insert_self _ _)))
        ((hleft y i).mp (hi (mem_insert_of_mem (mem_singleton_self _))))
      have hfilter : (univ.filter ((fun t => ({Sum.inl x,Sum.inl y}:Finset _)⊆t) ∘ fanTriangle))={i} := by
        ext j
        simp only [mem_filter,mem_univ,true_and,Function.comp_apply,mem_singleton]
        constructor
        · intro h
          exact cycle_pair_inj ((indexEdge_eq_of_contains hxy' ((hleft x j).mp (h (mem_insert_self _ _)))
            ((hleft y j).mp (h (mem_insert_of_mem (mem_singleton_self _))))).trans he.symm)
        · rintro rfl
          exact hi
      rw [hfilter,card_singleton]
    | inr y =>
      rw [ite_eq_left (by cases y; simp [fanApex])]
      have he : univ.filter ((fun t => ({Sum.inl x,Sum.inr y}:Finset _)⊆t) ∘ fanTriangle)={x,x-1} := by
        ext i
        simp only [mem_filter,mem_univ,true_and,Function.comp_apply,mem_insert,mem_singleton]
        constructor
        · intro hi
          have hm := (hleft x i).mp (hi (mem_insert_self _ _))
          simp only [indexEdge,mem_insert,mem_singleton] at hm
          exact hm.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rw [h,add_sub_cancel_right]))
        · intro hi
          have hm : x∈indexEdge i := by
            rcases hi with rfl|rfl <;> simp [indexEdge]
          intro a ha
          simp only [mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact (hleft _ _).mpr hm
          · exact hright _ _
      rw [he,card_pair (fun h => index_ne_next (x-1) (h.symm.trans (sub_add_cancel x 1).symm))]
  | inr x =>
    cases y with
    | inl y =>
      rw [ite_eq_left (by cases x; simp [fanApex])]
      have he : univ.filter ((fun t => ({Sum.inr x,Sum.inl y}:Finset _)⊆t) ∘ fanTriangle)={y,y-1} := by
        ext i
        simp only [mem_filter,mem_univ,true_and,Function.comp_apply,mem_insert,mem_singleton]
        constructor
        · intro hi
          have hm := (hleft y i).mp (hi (mem_insert_of_mem (mem_singleton_self _)))
          simp only [indexEdge,mem_insert,mem_singleton] at hm
          exact hm.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rw [h,add_sub_cancel_right]))
        · intro hi
          have hm : y∈indexEdge i := by
            rcases hi with rfl|rfl <;> simp [indexEdge]
          intro a ha
          simp only [mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact hright _ _
          · exact (hleft _ _).mpr hm
      rw [he,card_pair (fun h => index_ne_next (y-1) (h.symm.trans (sub_add_cancel y 1).symm))]
    | inr y => exact False.elim (hxy (by cases x; cases y; rfl))

theorem fan_boundary_exact (b : ℕ) (s : Finset (Fin (b+3) ⊕ PUnit.{1})) :
    s∈(RimGluing.finiteFaces (fanComplex b) 2).filter (fun s => cofaceDegree (fanComplex b) s=1) ↔
      ∃ i : Fin (b+3), s = (indexEdge i).image Sum.inl := by
  constructor
  · intro hs
    obtain ⟨hs,hdeg⟩ := mem_filter.mp hs
    rw [fan_coface_count hs] at hdeg
    have hnot : fanApex b∉s := fun h => by rw [ite_eq_left h] at hdeg; contradiction
    obtain ⟨hm,hc⟩ := (RimGluing.mem_finiteFaces _ _ _).mp hs
    obtain ⟨i,hi⟩ := fan_face_subtriangle hm
    refine ⟨i,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ Sum.inl_injective,indexEdge_card,hc])⟩
    intro x hx
    exact (mem_insert.mp (hi hx)).resolve_left (fun he => hnot (he ▸ hx))
  · rintro ⟨i,rfl⟩
    have hs : (indexEdge i).image (Sum.inl : Fin (b+3) → Fin (b+3) ⊕ PUnit.{1})∈RimGluing.finiteFaces (fanComplex b) 2 := by
      refine (RimGluing.mem_finiteFaces _ _ _).mpr ⟨?_,by rw [card_image_of_injective _ Sum.inl_injective,indexEdge_card]⟩
      exact (fanComplex b).isRelLowerSet_faces (fanTriangle_mem i) |>.2 (subset_insert _ _) ((show (indexEdge i).Nonempty from ⟨i,by simp [indexEdge]⟩).image _)
    exact mem_filter.mpr ⟨hs,by rw [fan_coface_count hs,ite_eq_right (by simp [fanApex])]⟩

/-- A genuine triangulated fan disk of any prescribed perimeter, with
one triangle per rim edge, relabeled onto a Fin type. -/
def indexedFanDisk (b : ℕ) : DiskDomain b := by
  let V := Fin (b+3) ⊕ PUnit.{1}
  let C := FiniteRelabel.relabel (fanComplex b)
  let E := FiniteRelabel.equivFin (V:=V)
  let w : Fin (b+3) → Fin (Fintype.card V) := fun i => E.symm (Sum.inl i)
  have hw : Function.Injective w := E.symm.injective.comp Sum.inl_injective
  have hside : Function.Injective (fun i => ({w i,w (i+1)}:Finset _)) := by
    intro i j h
    apply cycle_pair_inj
    exact image_injective hw (by simpa using h)
  have hface (s : Finset (Fin (Fintype.card V))) (n : ℕ) :
      s∈sizeFaces C n ↔ FiniteRelabel.faceLabel s∈RimGluing.finiteFaces (fanComplex b) n := by
    rw [mem_sizeFaces,RimGluing.mem_finiteFaces,FiniteRelabel.faceLabel_card]
    exact and_congr (FiniteRelabel.mem_relabel _) Iff.rfl
  have hdeg (s : Finset (Fin (Fintype.card V))) (hs : s∈sizeFaces C 2) :
      0 < ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card ∧
      ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card≤2 := by
    rw [FiniteRelabel.relabel_degree (fanComplex b) s ((mem_sizeFaces _ _).mp hs).2,
      fan_coface_count ((hface s 2).mp hs)]
    split <;> decide
  let I := simplexIncidence C (fun s hs => (hdeg s hs).2)
  have hb : I.boundary I.faces=univ.image fun i => ({w i,w (i+1)}:Finset _) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs,hd⟩ := mem_filter.mp hs
      change s∈sizeFaces C 2 at hs
      change ((sizeFaces C 3).filter fun t => s∈t.powersetCard 2).card=1 at hd
      rw [FiniteRelabel.relabel_degree (fanComplex b) s ((mem_sizeFaces _ _).mp hs).2] at hd
      obtain ⟨i,hi⟩ := (fan_boundary_exact b _).mp (mem_filter.mpr ⟨(hface s 2).mp hs,hd⟩)
      refine mem_image.mpr ⟨i,mem_univ _,FiniteRelabel.faceLabel_injective ?_⟩
      rw [hi]
      simp [FiniteRelabel.faceLabel,w,E,indexEdge]
    · intro hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      have heq : FiniteRelabel.faceLabel ({w i,w (i+1)}:Finset _)=(indexEdge i).image Sum.inl := by
        simp [FiniteRelabel.faceLabel,w,E,indexEdge]
      have hm := (fan_boundary_exact b _).mpr ⟨i,heq⟩
      obtain ⟨hm,hd⟩ := mem_filter.mp hm
      have hs := (hface _ 2).mpr hm
      refine mem_filter.mpr ⟨hs,?_⟩
      change ((sizeFaces C 3).filter fun t => ({w i,w (i+1)}:Finset _)∈t.powersetCard 2).card=1
      rwa [FiniteRelabel.relabel_degree (fanComplex b) _ ((mem_sizeFaces _ _).mp hs).2]
  exact ⟨Fintype.card V,C,FiniteRelabel.relabel_dimension _ (fan_dimension_two b),
    ⟨(FiniteRelabel.realizationHomeo _).trans (fanDiskHomeo b)⟩,fun s hs => (hdeg s hs).2,
    fun s hs => (hdeg s hs).1,w,hw,hside,hb⟩

theorem indexedFanDisk_area (b : ℕ) : (indexedFanDisk b).area=b+3 := by
  exact (FiniteRelabel.relabel_area _).trans (fan_triangle_count b)

/-- Linear-area drawing of a genuine fan when the cyclic word has
a common apex making every adjacent target pair into a triangle. -/
def fanDrawing {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
    (γ : WeakDrawnCircle K b) (a : ι)
    (h : ∀ i, K.IsTriangle (γ.vertex i) (γ.vertex (i+1)) a) : WeakDrawnDisk γ := by
  let E := FiniteRelabel.equivFin (V:=Fin (b+3) ⊕ PUnit.{1})
  let g := Sum.elim γ.vertex (fun _ : PUnit.{1} => a)
  refine ⟨indexedFanDisk b,g ∘ E,?_,?_⟩
  · intro s hs
    have hs' := (FiniteRelabel.mem_relabel (fanComplex b)).mp hs
    obtain ⟨i,hi⟩ := fan_face_subtriangle hs'
    obtain ⟨t,ht,h₁,h₂,h₃⟩ := K.isTriangle_iff.mp (h i)
    refine ⟨t,ht,?_⟩
    intro v hv
    have hm := hi (mem_map_of_mem E.toEmbedding hv)
    simp only [fanTriangle,indexEdge,image_insert,image_singleton,mem_insert,mem_singleton] at hm
    rcases hm with hm|hm|hm
    · change g (E v)∈t
      rw [show E v=fanApex b from hm]
      exact h₃
    · change g (E v)∈t
      rw [show E v=Sum.inl i from hm]
      exact h₁
    · change g (E v)∈t
      rw [show E v=Sum.inl (i+1) from hm]
      exact h₂
  · intro i
    change g (E (E.symm (Sum.inl i)))=γ.vertex i
    rw [E.apply_symm_apply]
    rfl

theorem fanDrawing_area {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ}
    (γ : WeakDrawnCircle K b) (a : ι)
    (h : ∀ i, K.IsTriangle (γ.vertex i) (γ.vertex (i+1)) a) : (fanDrawing γ a h).domain.area=b+3 :=
  indexedFanDisk_area b

end
end RandomThresholds.LocalGlobal
