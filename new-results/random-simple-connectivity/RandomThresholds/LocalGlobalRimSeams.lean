import RandomThresholds.LocalGlobalOrderedRim

/-! Exact seam identifications in the private ordered cylinder, obtained
from the actual barycentric coordinates and product chart. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex

noncomputable section

namespace RimGluing
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]
variable {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
variable {K : AbstractSimplicialComplex ι} {b : ℕ} (G : RimGluing A B K b)

def leftRimEmbed : Fin (b+3) ↪ α := ⟨G.leftRim,G.left_inj⟩
def rightRimEmbed : Fin (b+3) ↪ β := ⟨G.rightRim,G.right_inj⟩

def leftRimPre : PreAbstractSimplicialComplex α :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.map G.leftRimEmbed
def rightRimPre : PreAbstractSimplicialComplex β :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.map G.rightRimEmbed

omit [DecidableEq β] in
theorem leftRimPre_le : G.leftRimPre ≤ A.toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
  obtain ⟨hne,i,hi⟩ := mem_indexCycleComplex.mp ht
  obtain ⟨τ,hτ,h₁,h₂⟩ := A.isEdge_iff.mp (G.left_edge i)
  apply (A.isRelLowerSet_faces hτ).2 _ (hne.image _)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have h := hi hj
  simp only [indexEdge,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact h₁
  · exact h₂

omit [DecidableEq α] in
theorem rightRimPre_le : G.rightRimPre ≤ B.toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
  obtain ⟨hne,i,hi⟩ := mem_indexCycleComplex.mp ht
  obtain ⟨τ,hτ,h₁,h₂⟩ := B.isEdge_iff.mp (G.right_edge i)
  apply (B.isRelLowerSet_faces hτ).2 _ (hne.image _)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have h := hi hj
  simp only [indexEdge,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact h₁
  · exact h₂

def leftRimHomeo : (indexCycleComplex b).Realization ≃ₜ {x : A.Realization // x.val.support ∈ G.leftRimPre} :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    G.leftRimEmbed rfl rfl G.leftRimPre_le

def rightRimHomeo : (indexCycleComplex b).Realization ≃ₜ {x : B.Realization // x.val.support ∈ G.rightRimPre} :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    G.rightRimEmbed rfl rfl G.rightRimPre_le

theorem leftHomeo_val (x : A.Realization) : (G.leftHomeo x).val.val = Finsupp.mapDomain Sum.inl x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ x
theorem rightHomeo_val (x : B.Realization) : (G.rightHomeo x).val.val = Finsupp.mapDomain Sum.inr x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ x
theorem collarHomeo_val (x : (indexCycleComplex b).orderedCylinder.Realization) :
    (G.collarHomeo x).val.val = Finsupp.mapDomain G.annulusVertex x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ x
omit [DecidableEq β] in
theorem leftRimHomeo_val (x : (indexCycleComplex b).Realization) :
    (G.leftRimHomeo x).val.val = Finsupp.mapDomain G.leftRimEmbed x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ x
omit [DecidableEq α] in
theorem rightRimHomeo_val (x : (indexCycleComplex b).Realization) :
    (G.rightRimHomeo x).val.val = Finsupp.mapDomain G.rightRimEmbed x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ _ _ x

theorem collarProductHomeo_zero (x : (indexCycleComplex b).Realization) :
    (G.collarProductHomeo (x,0)).val = (G.leftHomeo (G.leftRimHomeo x).val).val := by
  apply Subtype.ext
  change (G.collarHomeo ((indexCylinderHomeo b).symm (x,0))).val.val = _
  rw [indexCylinderHomeo_symm_zero,G.collarHomeo_val,G.leftHomeo_val,G.leftRimHomeo_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
  rfl

theorem collarProductHomeo_one (x : (indexCycleComplex b).Realization) :
    (G.collarProductHomeo (x,1)).val = (G.rightHomeo (G.rightRimHomeo x).val).val := by
  apply Subtype.ext
  change (G.collarHomeo ((indexCylinderHomeo b).symm (x,1))).val.val = _
  rw [indexCylinderHomeo_symm_one,G.collarHomeo_val,G.rightHomeo_val,G.rightRimHomeo_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
  rfl

theorem leftPre_rightPre_disjoint (x : G.orderedGlue.Realization) :
    ¬ (x.val.support ∈ G.leftPre ∧ x.val.support ∈ G.rightPre) := by
  rintro ⟨hl,hr⟩
  obtain ⟨l,hl,heq⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hl
  obtain ⟨r,_,heq'⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hr
  obtain ⟨a,ha⟩ := (A.isRelLowerSet_faces hl).1
  have h : Sum.inl a ∈ x.val.support := heq ▸ mem_image_of_mem _ ha
  rw [← heq'] at h
  simp at h

theorem collarProductHomeo_left_iff (p : (indexCycleComplex b).Realization × unitInterval) :
    (G.collarProductHomeo p).val.val.support ∈ G.leftPre ↔ p.2 = 0 := by
  constructor
  · intro h
    let z := (indexCylinderHomeo b).symm p
    have hsupp : (G.collarProductHomeo p).val.val.support = z.val.support.image G.annulusVertex := by
      change (G.collarHomeo z).val.val.support = _
      rw [G.collarHomeo_val,Finsupp.mapDomain_support_of_injective G.annulusVertex.injective]
    obtain ⟨t,_,ht⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    have hzero : ∀ x ∈ z.val.support, x.2 = 0 := by
      rintro ⟨i,k⟩ hx
      rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
      · rfl
      · have hv := mem_image_of_mem G.annulusVertex hx
        rw [← hsupp,← ht,G.annulusVertex_one] at hv
        simp at hv
    have hz : z = (orderedCylinderZero (indexCycleComplex b)).realizationMap p.1 := by
      apply Subtype.ext
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,coe_orderedCylinderZero]
      have hfst : p.1.val = Finsupp.mapDomain Prod.fst z.val := by
        rw [← show indexCylinderHomeo b z = p from (indexCylinderHomeo b).apply_symm_apply p]
        exact orderedCylinderRealizationHomeomorph_fst_val _ _ _
      rw [hfst,← Finsupp.mapDomain_comp]
      conv_lhs => rw [← Finsupp.mapDomain_id (v:=z.val)]
      apply Finsupp.mapDomain_congr
      intro x hx
      exact Prod.ext rfl (hzero x hx)
    have hp := congrArg (indexCylinderHomeo b) hz
    rw [show indexCylinderHomeo b z = p from (indexCylinderHomeo b).apply_symm_apply p] at hp
    change p = (indexCycleComplex b).orderedCylinderRealizationHomeomorph (Set.toFinite _)
      ((orderedCylinderZero _).realizationMap p.1) at hp
    rw [orderedCylinderRealizationHomeomorph_zero] at hp
    exact congrArg Prod.snd hp
  · rintro h
    rcases p with ⟨x,t⟩
    simp only at h
    subst t
    rw [G.collarProductHomeo_zero]
    exact (G.leftHomeo (G.leftRimHomeo x).val).property

theorem collarProductHomeo_right_iff (p : (indexCycleComplex b).Realization × unitInterval) :
    (G.collarProductHomeo p).val.val.support ∈ G.rightPre ↔ p.2 = 1 := by
  constructor
  · intro h
    let z := (indexCylinderHomeo b).symm p
    have hsupp : (G.collarProductHomeo p).val.val.support = z.val.support.image G.annulusVertex := by
      change (G.collarHomeo z).val.val.support = _
      rw [G.collarHomeo_val,Finsupp.mapDomain_support_of_injective G.annulusVertex.injective]
    obtain ⟨t,_,ht⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
    have hone : ∀ x ∈ z.val.support, x.2 = 1 := by
      rintro ⟨i,k⟩ hx
      rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
      · have hv := mem_image_of_mem G.annulusVertex hx
        rw [← hsupp,← ht,G.annulusVertex_zero] at hv
        simp at hv
      · rfl
    have hz : z = (orderedCylinderOne (indexCycleComplex b)).realizationMap p.1 := by
      apply Subtype.ext
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,coe_orderedCylinderOne]
      have hfst : p.1.val = Finsupp.mapDomain Prod.fst z.val := by
        rw [← show indexCylinderHomeo b z = p from (indexCylinderHomeo b).apply_symm_apply p]
        exact orderedCylinderRealizationHomeomorph_fst_val _ _ _
      rw [hfst,← Finsupp.mapDomain_comp]
      conv_lhs => rw [← Finsupp.mapDomain_id (v:=z.val)]
      apply Finsupp.mapDomain_congr
      intro x hx
      exact Prod.ext rfl (hone x hx)
    have hp := congrArg (indexCylinderHomeo b) hz
    rw [show indexCylinderHomeo b z = p from (indexCylinderHomeo b).apply_symm_apply p] at hp
    change p = (indexCycleComplex b).orderedCylinderRealizationHomeomorph (Set.toFinite _)
      ((orderedCylinderOne _).realizationMap p.1) at hp
    rw [orderedCylinderRealizationHomeomorph_one] at hp
    exact congrArg Prod.snd hp
  · rintro h
    rcases p with ⟨x,t⟩
    simp only at h
    subst t
    rw [G.collarProductHomeo_one]
    exact (G.rightHomeo (G.rightRimHomeo x).val).property

end RimGluing
end
end RandomThresholds.LocalGlobal
