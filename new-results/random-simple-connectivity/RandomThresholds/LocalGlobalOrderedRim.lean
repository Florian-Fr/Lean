import RandomThresholds.LocalGlobalOrderedAnnulus
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

/-! The private, ordered annulus is embedded into the disjoint union
of the two complexes. Exact face and area formulas hold, and the
embedded annulus has its marked product parametrization. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex

noncomputable section

namespace RimGluing
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]
variable {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
variable {K : AbstractSimplicialComplex ι} {b : ℕ} (G : RimGluing A B K b)

def annulusVertexFun (p : Fin (b+3) × Fin 2) : α ⊕ β :=
  if p.2 = 0 then Sum.inl (G.leftRim p.1) else Sum.inr (G.rightRim p.1)

omit [DecidableEq α] [DecidableEq β] in
theorem annulusVertexFun_injective : Function.Injective G.annulusVertexFun := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl | rfl <;>
    simp [annulusVertexFun] at h ⊢
  · exact G.left_inj h
  · exact G.right_inj h

def annulusVertex : Fin (b+3) × Fin 2 ↪ α ⊕ β :=
  ⟨G.annulusVertexFun,G.annulusVertexFun_injective⟩

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem annulusVertex_zero (i : Fin (b+3)) : G.annulusVertex (i,0) = Sum.inl (G.leftRim i) := by
  simp [annulusVertex,annulusVertexFun]

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem annulusVertex_one (i : Fin (b+3)) : G.annulusVertex (i,1) = Sum.inr (G.rightRim i) := by
  simp [annulusVertex,annulusVertexFun]

def leftPre (_G : RimGluing A B K b) : PreAbstractSimplicialComplex (α ⊕ β) :=
  A.toPreAbstractSimplicialComplex.map Sum.inl

def rightPre (_G : RimGluing A B K b) : PreAbstractSimplicialComplex (α ⊕ β) :=
  B.toPreAbstractSimplicialComplex.map Sum.inr

def collarPre : PreAbstractSimplicialComplex (α ⊕ β) :=
  (indexCycleComplex b).orderedCylinder.toPreAbstractSimplicialComplex.map G.annulusVertex

/-- Glue using the actual ordered cylinder, not a cyclic choice of
diagonal on the wrap edge. -/
def orderedGlue : AbstractSimplicialComplex (α ⊕ β) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {s | s ∈ G.leftPre ∨ s ∈ G.rightPre ∨ s ∈ G.collarPre}
    (fun v => by
      cases v with
      | inl a =>
        refine ⟨{Sum.inl a},Or.inl ?_,mem_singleton_self _⟩
        exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{a},A.singleton_mem a,by simp⟩
      | inr a =>
        refine ⟨{Sum.inr a},Or.inr (Or.inl ?_),mem_singleton_self _⟩
        exact PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{a},B.singleton_mem a,by simp⟩)

theorem mem_orderedGlue {s : Finset (α ⊕ β)} :
    s ∈ G.orderedGlue ↔ s ∈ G.leftPre ∨ s ∈ G.rightPre ∨ s ∈ G.collarPre := by
  constructor
  · intro h
    obtain ⟨hne,t,ht,hsub⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp h
    rcases ht with ht|ht|ht
    · exact Or.inl ((G.leftPre.isRelLowerSet_faces ht).2 hsub hne)
    · exact Or.inr (Or.inl ((G.rightPre.isRelLowerSet_faces ht).2 hsub hne))
    · exact Or.inr (Or.inr ((G.collarPre.isRelLowerSet_faces ht).2 hsub hne))
  · intro h
    apply TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem h
    rcases h with h|h|h
    · exact (G.leftPre.isRelLowerSet_faces h).1
    · exact (G.rightPre.isRelLowerSet_faces h).1
    · exact (G.collarPre.isRelLowerSet_faces h).1

theorem leftPre_le : G.leftPre ≤ G.orderedGlue.toPreAbstractSimplicialComplex :=
  fun _ h => G.mem_orderedGlue.mpr (Or.inl h)
theorem rightPre_le : G.rightPre ≤ G.orderedGlue.toPreAbstractSimplicialComplex :=
  fun _ h => G.mem_orderedGlue.mpr (Or.inr (Or.inl h))
theorem collarPre_le : G.collarPre ≤ G.orderedGlue.toPreAbstractSimplicialComplex :=
  fun _ h => G.mem_orderedGlue.mpr (Or.inr (Or.inr h))

theorem orderedGlue_dimension_two (hA : ∀ s ∈ A, s.card ≤ 3) (hB : ∀ s ∈ B, s.card ≤ 3) :
    ∀ s ∈ G.orderedGlue, s.card ≤ 3 := by
  intro s hs
  rcases G.mem_orderedGlue.mp hs with hs|hs|hs
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    rw [card_image_of_injective _ Sum.inl_injective]
    exact hA t ht
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    rw [card_image_of_injective _ Sum.inr_injective]
    exact hB t ht
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    rw [card_image_of_injective _ G.annulusVertex.injective]
    obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
    simpa only [staircaseTriangle_card] using card_le_card hr

theorem orderedGlueMap_simplicial : IsSimplicialVertexMap G.orderedGlue K G.gluedMap := by
  intro s hs
  rcases G.mem_orderedGlue.mp hs with hs|hs|hs
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨τ,hτ,hf⟩ := G.left_simplicial t ht
    refine ⟨τ,hτ,?_⟩
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hf a ha
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨τ,hτ,hf⟩ := G.right_simplicial t ht
    refine ⟨τ,hτ,?_⟩
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hf a ha
  · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
    obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
    obtain ⟨τ,hτ,ha,hb⟩ := A.isEdge_iff.mp (G.left_edge r.2)
    obtain ⟨ρ,hρ,hf⟩ := G.left_simplicial τ hτ
    refine ⟨ρ,hρ,?_⟩
    intro v hv
    obtain ⟨⟨i,k⟩,hp,rfl⟩ := mem_image.mp hv
    have hi := (mem_cylinderStaircase.mp (hr hp)).1
    have hi' : G.leftMap (G.leftRim i) ∈ ρ := by
      simp only [indexEdge,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact hf _ ha
      · exact hf _ hb
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
    · simpa only [annulusVertex_zero,gluedMap,Sum.elim_inl] using hi'
    · simpa only [annulusVertex_one,gluedMap,Sum.elim_inr,← G.agreement] using hi'

def orderedTriangle (r : Bool × Fin (b+3)) : Finset (α ⊕ β) :=
  (staircaseTriangle r).image G.annulusVertex

theorem orderedTriangle_card (r : Bool × Fin (b+3)) : (G.orderedTriangle r).card = 3 := by
  rw [orderedTriangle,card_image_of_injective _ G.annulusVertex.injective,staircaseTriangle_card]

theorem orderedTriangle_injective : Function.Injective G.orderedTriangle :=
  (image_injective G.annulusVertex.injective).comp (staircaseTriangle_injective b)

theorem orderedTriangle_has_left (r : Bool × Fin (b+3)) :
    Sum.inl (G.leftRim (indexSwitch r)) ∈ G.orderedTriangle r := by
  rw [← G.annulusVertex_zero]
  exact mem_image_of_mem _ (mem_cylinderStaircase.mpr ⟨indexSwitch_mem r,Or.inl ⟨rfl,le_rfl⟩⟩)

theorem orderedTriangle_has_right (r : Bool × Fin (b+3)) :
    Sum.inr (G.rightRim (indexSwitch r)) ∈ G.orderedTriangle r := by
  rw [← G.annulusVertex_one]
  exact mem_image_of_mem _ (mem_cylinderStaircase.mpr ⟨indexSwitch_mem r,Or.inr ⟨rfl,le_rfl⟩⟩)

theorem orderedTriangle_mem (r : Bool × Fin (b+3)) : G.orderedTriangle r ∈ G.orderedGlue :=
  G.mem_orderedGlue.mpr (Or.inr (Or.inr (PreAbstractSimplicialComplex.mem_map_iff.mpr
    ⟨staircaseTriangle r,staircaseTriangle_mem r,rfl⟩)))

variable [Fintype α] [Fintype β]

theorem orderedGlue_triangles :
    finiteFaces G.orderedGlue 3 = (finiteFaces A 3).image (fun s => s.image Sum.inl) ∪
      (finiteFaces B 3).image (fun s => s.image Sum.inr) ∪ univ.image G.orderedTriangle := by
  classical
  ext s
  rw [mem_finiteFaces]
  constructor
  · rintro ⟨hs,hc⟩
    rcases G.mem_orderedGlue.mp hs with hs|hs|hs
    · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
      rw [card_image_of_injective _ Sum.inl_injective] at hc
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨t,(mem_finiteFaces _ _ _).mpr ⟨ht,hc⟩,rfl⟩))
    · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
      rw [card_image_of_injective _ Sum.inr_injective] at hc
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t,(mem_finiteFaces _ _ _).mpr ⟨ht,hc⟩,rfl⟩))
    · obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
      rw [card_image_of_injective _ G.annulusVertex.injective] at hc
      obtain ⟨r,hr⟩ := cylinder_face_subtriangle ht
      have he := eq_of_subset_of_card_le hr (by rw [hc,staircaseTriangle_card])
      exact mem_union_right _ (mem_image.mpr ⟨r,mem_univ _,by rw [orderedTriangle,← he]⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨ht,hc⟩ := (mem_finiteFaces _ _ _).mp ht
        exact ⟨G.mem_orderedGlue.mpr (Or.inl (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t,ht,rfl⟩)),
          by rw [card_image_of_injective _ Sum.inl_injective,hc]⟩
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨ht,hc⟩ := (mem_finiteFaces _ _ _).mp ht
        exact ⟨G.mem_orderedGlue.mpr (Or.inr (Or.inl (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨t,ht,rfl⟩))),
          by rw [card_image_of_injective _ Sum.inr_injective,hc]⟩
    · obtain ⟨r,_,rfl⟩ := mem_image.mp h
      exact ⟨G.orderedTriangle_mem r,G.orderedTriangle_card r⟩

theorem orderedGlue_triangle_count :
    (finiteFaces G.orderedGlue 3).card = (finiteFaces A 3).card + (finiteFaces B 3).card + 2*(b+3) := by
  classical
  let L : Finset (Finset (α ⊕ β)) := (finiteFaces A 3).image (fun s => s.image (Sum.inl : α → α ⊕ β))
  let R := (finiteFaces B 3).image (fun s => s.image (Sum.inr : β → α ⊕ β))
  let N := univ.image G.orderedTriangle
  have hLR : Disjoint L R := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨b,_,heq⟩ := mem_image.mp ht
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(mem_finiteFaces _ _ _).mp ha |>.2]; decide)
    have hm : Sum.inl v ∈ a.image (Sum.inl : α → α ⊕ β) := mem_image_of_mem _ hv
    rw [← heq] at hm
    simp at hm
  have hNL : Disjoint L N := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    obtain ⟨r,_,heq⟩ := mem_image.mp ht
    have hm := G.orderedTriangle_has_right r
    rw [heq] at hm
    simp at hm
  have hNR : Disjoint R N := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    obtain ⟨r,_,heq⟩ := mem_image.mp ht
    have hm := G.orderedTriangle_has_left r
    rw [heq] at hm
    simp at hm
  rw [G.orderedGlue_triangles]
  change (L ∪ R ∪ N).card = _
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hNL,hNR⟩),card_union_of_disjoint hLR]
  rw [card_image_of_injective _ (image_injective Sum.inl_injective),card_image_of_injective _ (image_injective Sum.inr_injective)]
  rw [card_image_of_injective _ G.orderedTriangle_injective,card_univ,Fintype.card_prod]
  simp

omit [Fintype α] [Fintype β] in
/-- The actual left realization embedded in the union. -/
def leftHomeo : A.Realization ≃ₜ {x : G.orderedGlue.Realization // x.val.support ∈ G.leftPre} :=
  A.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    ⟨Sum.inl,Sum.inl_injective⟩ rfl rfl G.leftPre_le

omit [Fintype α] [Fintype β] in
def rightHomeo : B.Realization ≃ₜ {x : G.orderedGlue.Realization // x.val.support ∈ G.rightPre} :=
  B.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    ⟨Sum.inr,Sum.inr_injective⟩ rfl rfl G.rightPre_le

omit [Fintype α] [Fintype β] in
def collarHomeo : (indexCycleComplex b).orderedCylinder.Realization ≃ₜ
    {x : G.orderedGlue.Realization // x.val.support ∈ G.collarPre} :=
  (indexCycleComplex b).orderedCylinder.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    G.annulusVertex rfl rfl G.collarPre_le

omit [Fintype α] [Fintype β] in
def collarProductHomeo : ((indexCycleComplex b).Realization × unitInterval) ≃ₜ
    {x : G.orderedGlue.Realization // x.val.support ∈ G.collarPre} :=
  (indexCylinderHomeo b).symm.trans G.collarHomeo

end RimGluing
end
end RandomThresholds.LocalGlobal
