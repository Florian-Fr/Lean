import RandomThresholds.LocalGlobalRimGluing
import RandomThresholds.LocalGlobalCycleRealization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Cylinder

/-! The exact ordered cylinder on a cyclic triangulation, with two
triangles per boundary edge and the wrap edge ordered by its vertices. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

noncomputable section

def indexEdge {b : ℕ} (i : Fin (b+3)) : Finset (Fin (b+3)) := {i,i+1}

theorem index_ne_next {b : ℕ} (i : Fin (b+3)) : i ≠ i+1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add_one] at hv
  by_cases hlast : i = Fin.last (b+2)
  · simp [hlast,Fin.val_last] at hv
  · simp [hlast] at hv

theorem indexEdge_card {b : ℕ} (i : Fin (b+3)) : (indexEdge i).card = 2 :=
  card_pair (index_ne_next i)

def indexCycleComplex (b : ℕ) : AbstractSimplicialComplex (Fin (b+3)) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {s | ∃ i, s = indexEdge i}
    (fun i => ⟨indexEdge i,⟨i,rfl⟩,by simp [indexEdge]⟩)

@[simp] theorem mem_indexCycleComplex {b : ℕ} {s : Finset (Fin (b+3))} :
    s ∈ indexCycleComplex b ↔ s.Nonempty ∧ ∃ i, s ⊆ indexEdge i := by
  constructor
  · intro h
    obtain ⟨hs,t,⟨i,rfl⟩,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp h
    exact ⟨hs,i,hst⟩
  · rintro ⟨hs,i,hi⟩
    exact (TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mpr ⟨hs,indexEdge i,⟨i,rfl⟩,hi⟩)

theorem indexEdge_mem {b : ℕ} (i : Fin (b+3)) : indexEdge i ∈ indexCycleComplex b :=
  mem_indexCycleComplex.mpr ⟨⟨i,by simp [indexEdge]⟩,i,Subset.rfl⟩

def indexSwitch {b : ℕ} (r : Bool × Fin (b+3)) : Fin (b+3) :=
  if r.1 then r.2+1 else r.2

def staircaseTriangle {b : ℕ} (r : Bool × Fin (b+3)) : Finset (Fin (b+3) × Fin 2) :=
  (indexEdge r.2).cylinderStaircase (indexSwitch r)

theorem indexSwitch_mem {b : ℕ} (r : Bool × Fin (b+3)) : indexSwitch r ∈ indexEdge r.2 := by
  rcases r with ⟨k,i⟩
  cases k <;> simp [indexSwitch,indexEdge]

theorem staircaseTriangle_mem {b : ℕ} (r : Bool × Fin (b+3)) :
    staircaseTriangle r ∈ (indexCycleComplex b).orderedCylinder :=
  AbstractSimplicialComplex.cylinderStaircase_mem_orderedCylinder (indexEdge_mem r.2) (indexSwitch_mem r)

theorem staircase_card {α : Type*} [LinearOrder α] (V : Finset α) {k : α} (hk : k ∈ V) :
    (V.cylinderStaircase k).card = V.card+1 := by
  rw [cylinderStaircase,card_union_of_disjoint,card_product,card_product,card_singleton,card_singleton,
    Nat.mul_one,Nat.mul_one]
  · have hpart : V.filter (· ≤ k) ∪ V.filter (k ≤ ·) = V := by
      ext x
      simp only [mem_union,mem_filter]
      exact ⟨fun h => h.elim And.left And.left,fun h => (le_total x k).elim
        (fun h' => Or.inl ⟨h,h'⟩) (fun h' => Or.inr ⟨h,h'⟩)⟩
    have hint : V.filter (· ≤ k) ∩ V.filter (k ≤ ·) = {k} := by
      ext x
      simp only [mem_inter,mem_filter,mem_singleton]
      refine ⟨fun h => le_antisymm h.1.2 h.2.2,?_⟩
      rintro rfl
      exact ⟨⟨hk,le_rfl⟩,⟨hk,le_rfl⟩⟩
    have h := card_union_add_card_inter (V.filter (· ≤ k)) (V.filter (k ≤ ·))
    rw [hpart,hint,card_singleton] at h
    omega
  · rw [disjoint_left]
    intro x hx hy
    have h0 := (mem_product.mp hx).2
    have h1 := (mem_product.mp hy).2
    simp only [mem_singleton] at h0 h1
    exact (by decide : (0:Fin 2) ≠ 1) (h0.symm.trans h1)

theorem staircaseTriangle_card {b : ℕ} (r : Bool × Fin (b+3)) :
    (staircaseTriangle r).card = 3 := by
  rw [staircaseTriangle,staircase_card _ (indexSwitch_mem r),indexEdge_card]

theorem image_fst_staircase {α : Type*} [LinearOrder α] (V : Finset α) (k : α) :
    (V.cylinderStaircase k).image Prod.fst = V := by
  ext x
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_cylinderStaircase.mp hp).1
  · intro h
    rcases le_total x k with hx | hx
    · exact mem_image.mpr ⟨(x,0),mem_cylinderStaircase.mpr ⟨h,Or.inl ⟨rfl,hx⟩⟩,rfl⟩
    · exact mem_image.mpr ⟨(x,1),mem_cylinderStaircase.mpr ⟨h,Or.inr ⟨rfl,hx⟩⟩,rfl⟩

theorem staircase_switch_unique {α : Type*} [LinearOrder α] (V : Finset α) {k x : α}
    (h0 : (x,0) ∈ V.cylinderStaircase k) (h1 : (x,1) ∈ V.cylinderStaircase k) : x=k := by
  have h := (mem_cylinderStaircase.mp h0).2
  have h' := (mem_cylinderStaircase.mp h1).2
  simp at h h'
  exact le_antisymm h h'

theorem staircaseTriangle_injective (b : ℕ) :
    Function.Injective (@staircaseTriangle b) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  have he := congrArg (fun s => s.image Prod.fst) h
  simp only [staircaseTriangle,image_fst_staircase] at he
  have hij : i = j := cycle_pair_inj he
  subst j
  have hs : indexSwitch (k,i) = indexSwitch (l,i) := by
    apply staircase_switch_unique (indexEdge i)
    · change (indexSwitch (k,i),0) ∈ staircaseTriangle (l,i)
      rw [← h]
      exact mem_cylinderStaircase.mpr ⟨indexSwitch_mem (k,i),Or.inl ⟨rfl,le_rfl⟩⟩
    · change (indexSwitch (k,i),1) ∈ staircaseTriangle (l,i)
      rw [← h]
      exact mem_cylinderStaircase.mpr ⟨indexSwitch_mem (k,i),Or.inr ⟨rfl,le_rfl⟩⟩
  cases k <;> cases l <;> simp [indexSwitch,Ne.symm (index_ne_next i)] at hs ⊢

theorem cylinder_face_subtriangle {b : ℕ} {s : Finset (Fin (b+3) × Fin 2)}
    (hs : s ∈ (indexCycleComplex b).orderedCylinder) :
    ∃ r, s ⊆ staircaseTriangle r := by
  obtain ⟨_,V,hV,k,hk,hsub⟩ := AbstractSimplicialComplex.mem_orderedCylinder_iff_exists_subset_cylinderStaircase.mp hs
  obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp hV
  have hk' := hi hk
  simp only [indexEdge,mem_insert,mem_singleton] at hk'
  rcases hk' with hki | hki
  · subst k
    exact ⟨(false,i),hsub.trans (cylinderStaircase_mono hi _)⟩
  · subst k
    exact ⟨(true,i),hsub.trans (cylinderStaircase_mono hi _)⟩

theorem cylinder_faces_three (b : ℕ) :
    RimGluing.finiteFaces (indexCycleComplex b).orderedCylinder 3 = univ.image staircaseTriangle := by
  ext s
  rw [RimGluing.mem_finiteFaces]
  constructor
  · rintro ⟨hs,hcard⟩
    obtain ⟨r,hr⟩ := cylinder_face_subtriangle hs
    exact mem_image.mpr ⟨r,mem_univ _,(eq_of_subset_of_card_le hr (by rw [hcard,staircaseTriangle_card])).symm⟩
  · intro hs
    obtain ⟨r,_,rfl⟩ := mem_image.mp hs
    exact ⟨staircaseTriangle_mem r,staircaseTriangle_card r⟩

theorem cylinder_triangle_count (b : ℕ) :
    (RimGluing.finiteFaces (indexCycleComplex b).orderedCylinder 3).card = 2*(b+3) := by
  rw [cylinder_faces_three,card_image_of_injective _ (staircaseTriangle_injective b),card_univ,Fintype.card_prod]
  simp

/-- The two-level cylinder carries an exact product chart, preserving
both end inclusions; the wrap diagonal is chosen by the same total order. -/
def indexCylinderHomeo (b : ℕ) :
    (indexCycleComplex b).orderedCylinder.Realization ≃ₜ (indexCycleComplex b).Realization × unitInterval :=
  (indexCycleComplex b).orderedCylinderRealizationHomeomorph (Set.toFinite _)

@[simp] theorem indexCylinderHomeo_symm_zero (b : ℕ) (x : (indexCycleComplex b).Realization) :
    (indexCylinderHomeo b).symm (x,0) = (AbstractSimplicialComplex.orderedCylinderZero _).realizationMap x := by
  exact AbstractSimplicialComplex.orderedCylinderRealizationHomeomorph_symm_zero _ _ _

@[simp] theorem indexCylinderHomeo_symm_one (b : ℕ) (x : (indexCycleComplex b).Realization) :
    (indexCylinderHomeo b).symm (x,1) = (AbstractSimplicialComplex.orderedCylinderOne _).realizationMap x := by
  exact AbstractSimplicialComplex.orderedCylinderRealizationHomeomorph_symm_one _ _ _

end
end RandomThresholds.LocalGlobal
