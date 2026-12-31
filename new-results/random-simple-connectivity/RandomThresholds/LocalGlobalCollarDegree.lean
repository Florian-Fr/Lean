import RandomThresholds.LocalGlobalReplacementHomeo

/-! Exact coface counts of the actual ordered annulus. Same-level
edges have one triangle. Every cross-level edge has two, including
the vertical edges and diagonals of the wrap prism. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

def cylinderCofaceIndices {b : ℕ} (s : Finset (Fin (b+3) × Fin 2)) :
    Finset (Bool × Fin (b+3)) := univ.filter fun r => s ⊆ staircaseTriangle r

@[simp] theorem mem_cylinderCofaceIndices {b : ℕ} {s : Finset (Fin (b+3) × Fin 2)} {r : Bool × Fin (b+3)} :
    r ∈ cylinderCofaceIndices s ↔ s ⊆ staircaseTriangle r := by simp [cylinderCofaceIndices]

theorem cylinderCofaceIndices_nonempty {b : ℕ} {s : Finset (Fin (b+3) × Fin 2)}
    (hs : s ∈ (indexCycleComplex b).orderedCylinder) : (cylinderCofaceIndices s).Nonempty := by
  obtain ⟨r,hr⟩ := cylinder_face_subtriangle hs
  exact ⟨r,mem_cylinderCofaceIndices.mpr hr⟩

theorem indexEdge_eq_of_contains {b : ℕ} {i : Fin (b+3)} {x y : Fin (b+3)}
    (hxy : x ≠ y) (hx : x ∈ indexEdge i) (hy : y ∈ indexEdge i) :
    indexEdge i = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy
  · rw [indexEdge_card,card_pair hxy]

theorem indexSwitch_inj_of_index {b : ℕ} {r s : Bool × Fin (b+3)}
    (hi : r.2=s.2) (hk : indexSwitch r=indexSwitch s) : r=s := by
  rcases r with ⟨k,i⟩
  rcases s with ⟨l,j⟩
  change i=j at hi
  subst j
  cases k <;> cases l <;> simp [indexSwitch,Ne.symm (index_ne_next i)] at hk ⊢

theorem same_level_coface_count {b : ℕ} (x y : Fin (b+3)) (hxy : x≠y) (k : Fin 2)
    (hs : ({(x,k),(y,k)}:Finset _) ∈ (indexCycleComplex b).orderedCylinder) :
    (cylinderCofaceIndices {(x,k),(y,k)}).card = 1 := by
  obtain ⟨r,hr⟩ := cylinderCofaceIndices_nonempty hs
  have hEq (s : Bool × Fin (b+3)) (hs : s∈cylinderCofaceIndices {(x,k),(y,k)}) :
      s = r := by
    have hx := mem_cylinderStaircase.mp (mem_cylinderCofaceIndices.mp hs (mem_insert_self _ _))
    have hy := mem_cylinderStaircase.mp (mem_cylinderCofaceIndices.mp hs (mem_insert_of_mem (mem_singleton_self _)))
    have hx' := mem_cylinderStaircase.mp (mem_cylinderCofaceIndices.mp hr (mem_insert_self _ _))
    have hy' := mem_cylinderStaircase.mp (mem_cylinderCofaceIndices.mp hr (mem_insert_of_mem (mem_singleton_self _)))
    have he := indexEdge_eq_of_contains hxy hx.1 hy.1
    have he' := indexEdge_eq_of_contains hxy hx'.1 hy'.1
    have hi : s.2=r.2 := cycle_pair_inj (he.trans he'.symm)
    have hk := indexSwitch_mem s
    have hk' := indexSwitch_mem r
    rw [he] at hk
    rw [he'] at hk'
    apply indexSwitch_inj_of_index hi
    simp only [mem_insert,mem_singleton] at hk hk'
    rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl
    · simp at hx hy hx' hy'
      have hsmax : indexSwitch s = max x y := by
        rcases hk with h|h
        · rw [h,max_eq_left (by simpa [h] using hy.2)]
        · rw [h,max_eq_right (by simpa [h] using hx.2)]
      have hrmax : indexSwitch r = max x y := by
        rcases hk' with h|h
        · rw [h,max_eq_left (by simpa [h] using hy'.2)]
        · rw [h,max_eq_right (by simpa [h] using hx'.2)]
      exact hsmax.trans hrmax.symm
    · simp at hx hy hx' hy'
      have hsmin : indexSwitch s = min x y := by
        rcases hk with h|h
        · rw [h,min_eq_left (by simpa [h] using hy.2)]
        · rw [h,min_eq_right (by simpa [h] using hx.2)]
      have hrmin : indexSwitch r = min x y := by
        rcases hk' with h|h
        · rw [h,min_eq_left (by simpa [h] using hy'.2)]
        · rw [h,min_eq_right (by simpa [h] using hx'.2)]
      exact hsmin.trans hrmin.symm
  have hfin : cylinderCofaceIndices {(x,k),(y,k)} = {r} := by
    ext s
    rw [mem_singleton]
    exact ⟨hEq s,fun h => h.symm ▸ hr⟩
  rw [hfin,card_singleton]

theorem vertical_coface_count {b : ℕ} (x : Fin (b+3)) :
    (cylinderCofaceIndices {(x,(0:Fin 2)),(x,1)}).card = 2 := by
  have heq : cylinderCofaceIndices {(x,(0:Fin 2)),(x,1)} =
      {(false,x),(true,x-1)} := by
    ext r
    rw [mem_cylinderCofaceIndices]
    constructor
    · intro hr
      have hswitch := staircase_switch_unique (indexEdge r.2)
        (hr (mem_insert_self _ _)) (hr (mem_insert_of_mem (mem_singleton_self _)))
      rcases r with ⟨k,i⟩
      cases k
      · change x=i at hswitch
        subst i
        simp
      · change x=i+1 at hswitch
        have hi : i=x-1 := by rw [hswitch,add_sub_cancel_right]
        subst i
        simp
    · intro hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · have h : indexSwitch (false,x)=x := rfl
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact mem_cylinderStaircase.mpr ⟨by simp [indexEdge],Or.inl ⟨rfl,h.ge⟩⟩
        · exact mem_cylinderStaircase.mpr ⟨by simp [indexEdge],Or.inr ⟨rfl,h.le⟩⟩
      · have h : indexSwitch (true,x-1)=x := by simp [indexSwitch]
        have hx : x ∈ indexEdge (x-1) := by
          have hm := indexSwitch_mem (true,x-1)
          rw [h] at hm
          exact hm
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact mem_cylinderStaircase.mpr ⟨hx,Or.inl ⟨rfl,h.ge⟩⟩
        · exact mem_cylinderStaircase.mpr ⟨hx,Or.inr ⟨rfl,h.le⟩⟩
  rw [heq,card_pair]
  simp

theorem diagonal_coface_count {b : ℕ} (x y : Fin (b+3)) (hxy : x≠y)
    (hs : ({(x,(0:Fin 2)),(y,1)}:Finset _) ∈ (indexCycleComplex b).orderedCylinder) :
    (cylinderCofaceIndices {(x,(0:Fin 2)),(y,1)}).card = 2 := by
  obtain ⟨r,hr⟩ := cylinderCofaceIndices_nonempty hs
  have hx := mem_cylinderStaircase.mp (mem_cylinderCofaceIndices.mp hr (mem_insert_self _ _))
  have hy := mem_cylinderStaircase.mp (mem_cylinderCofaceIndices.mp hr (mem_insert_of_mem (mem_singleton_self _)))
  have he := indexEdge_eq_of_contains hxy hx.1 hy.1
  have hle : x≤y := by
    have hx' : x≤ indexSwitch r := by simpa using hx.2
    have hy' : indexSwitch r ≤ y := by simpa using hy.2
    exact hx'.trans hy'
  have heq : cylinderCofaceIndices {(x,(0:Fin 2)),(y,1)} = {(false,r.2),(true,r.2)} := by
    ext s
    rw [mem_cylinderCofaceIndices]
    constructor
    · intro hs
      have hx' := mem_cylinderStaircase.mp (hs (mem_insert_self _ _))
      have hy' := mem_cylinderStaircase.mp (hs (mem_insert_of_mem (mem_singleton_self _)))
      have hi : s.2=r.2 := cycle_pair_inj ((indexEdge_eq_of_contains hxy hx'.1 hy'.1).trans he.symm)
      rcases s with ⟨k,i⟩
      change i=r.2 at hi
      cases k <;> simp [hi]
    · intro hs
      have hi : s.2=r.2 := by
        simp only [mem_insert,mem_singleton] at hs
        rcases hs with rfl|rfl <;> rfl
      have hm := indexSwitch_mem s
      rw [hi,he] at hm
      simp only [mem_insert,mem_singleton] at hm
      have h₁ : x ≤ indexSwitch s := hm.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hle)
      have h₂ : indexSwitch s ≤ y := hm.elim (fun h => h ▸ hle) (fun h => h ▸ le_rfl)
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact mem_cylinderStaircase.mpr ⟨hi.symm ▸ hx.1,Or.inl ⟨rfl,h₁⟩⟩
      · exact mem_cylinderStaircase.mpr ⟨hi.symm ▸ hy.1,Or.inr ⟨rfl,h₂⟩⟩
  rw [heq,card_pair]
  simp

theorem cross_level_coface_count {b : ℕ} (x y : Fin (b+3))
    (hs : ({(x,(0:Fin 2)),(y,1)}:Finset _) ∈ (indexCycleComplex b).orderedCylinder) :
    (cylinderCofaceIndices {(x,(0:Fin 2)),(y,1)}).card = 2 := by
  by_cases h : x=y
  · subst y
    exact vertical_coface_count x
  · exact diagonal_coface_count x y h hs

theorem cylinder_coface_count {b : ℕ} (p q : Fin (b+3) × Fin 2) (hpq : p≠q)
    (hs : ({p,q}:Finset _) ∈ (indexCycleComplex b).orderedCylinder) :
    (cylinderCofaceIndices {p,q}).card = if p.2=q.2 then 1 else 2 := by
  rcases p with ⟨x,k⟩
  rcases q with ⟨y,l⟩
  rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl <;>
    rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl|rfl
  · have hxy : x≠y := fun h => hpq (by rw [h])
    simpa using same_level_coface_count x y hxy 0 hs
  · simpa using cross_level_coface_count x y hs
  · rw [show ({(x,(1:Fin 2)),(y,0)}:Finset (Fin (b+3) × Fin 2)) = {(y,0),(x,1)} from pair_comm _ _] at hs ⊢
    simpa using cross_level_coface_count y x hs
  · have hxy : x≠y := fun h => hpq (by rw [h])
    simpa using same_level_coface_count x y hxy 1 hs

end
end RandomThresholds.LocalGlobal
