import RandomThresholds.PlanarEnumerationSlotDisk
import RandomThresholds.ActualRootDecoration
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def SlotDiskGeometry (t : Finset V) (fam : RootFamily V) (D : OrderedDisk V 0) : Prop :=
  List.ofFn D.order=t.sort (·≤·) ∧
    ((D.interiorCount=0 ∧ ¬ ∃ p∈fam,p.1=t) ∨ (0<D.interiorCount ∧ (t,capTriangle D)∈fam))

theorem family_slotDisk_exists (b : IrredBlock V) (fam : RootFamily V)
    (hv : ValidRootFamily b fam) (t : Finset V) (ht : t.card=3) :
    ∃ D : OrderedDisk V 0, SlotDiskGeometry t fam D := by
  by_cases h : ∃ p∈fam,p.1=t
  · obtain ⟨p,hp,he⟩ := h
    have hh := valid_family_member_all b fam hv p hp
    obtain ⟨D,hO,hC,_,hpos⟩ := sphere_slot_disk p.2 hh.2.2.2.1 t ht (he ▸ hh.2.2.2.2.1)
    refine ⟨D,hO,Or.inr ⟨hpos,?_⟩⟩
    rw [hC,← he]
    exact hp
  · obtain ⟨D,hO,_,h0⟩ := bare_slot_disk t ht
    exact ⟨D,hO,Or.inl ⟨h0,h⟩⟩

omit [Finite V] in theorem SlotDiskGeometry.root {t : Finset V} {fam : RootFamily V}
    {D : OrderedDisk V 0} (h : SlotDiskGeometry t fam D) : triangleRoot D=t := by
  rw [← order_list_root,h.1]
  simp

theorem slotDiskGeometry_unique (b : IrredBlock V) (fam : RootFamily V)
    (hv : ValidRootFamily b fam) {t : Finset V} {D E : OrderedDisk V 0}
    (hD : SlotDiskGeometry t fam D) (hE : SlotDiskGeometry t fam E) : D=E := by
  have hO := orderedDisk_order_eq_of_list (hD.1.trans hE.1.symm)
  have hR : triangleRoot D=triangleRoot E := hD.root.trans hE.root.symm
  have hEq : D.disk=E.disk := by
    rcases hD.2 with ⟨h0,hN⟩|⟨hpos,hM⟩
    · rcases hE.2 with ⟨h0',_⟩|⟨_,hM'⟩
      · rw [zeroInterior_disk_simplex D h0,zeroInterior_disk_simplex E h0',hR]
      · exact False.elim (hN ⟨_,hM',rfl⟩)
    · rcases hE.2 with ⟨_,hN⟩|⟨hpos',hM'⟩
      · exact False.elim (hN ⟨_,hM,rfl⟩)
      · have hh := valid_family_slot_inj b fam hv hM hM' rfl
        have hC : capTriangle D=capTriangle E := congrArg Prod.snd hh
        rw [← uncapTriangle_inverse D hpos,← uncapTriangle_inverse E hpos',hC,hR]
  apply orderedDisk_data_injective
  unfold OrderedDisk.data
  rw [hEq,hO]

omit [Finite V] in theorem slotDiskGeometry_count (b : IrredBlock V) (fam : RootFamily V)
    (hv : ValidRootFamily b fam) {t : Finset V} {D : OrderedDisk V 0}
    (hD : SlotDiskGeometry t fam D) {p : Finset V × PC V} (hp : p∈fam) (he : p.1=t) :
    D.interiorCount=p.2.vertices.ncard-3 := by
  rcases hD.2 with ⟨_,hn⟩|⟨_,hm⟩
  · exact False.elim (hn ⟨p,hp,he⟩)
  · have hh := valid_family_slot_inj b fam hv hm hp he.symm
    have hcap : capTriangle D=p.2 := congrArg Prod.snd hh
    unfold OrderedDisk.interiorCount
    rw [← hcap,capTriangle_vertices]

theorem family_slotWeight_sum (q : OrderedShape V) (fam : RootFamily V)
    (hv : ValidRootFamily (shapeRepresentative q).block fam)
    (D : RootSlot V q → OrderedDisk V 0)
    (hD : ∀ t,SlotDiskGeometry t.val fam (D t)) :
    (∑ t, (D t).interiorCount)=familyWeight fam := by
  classical
  let F := fam.toFinset
  have hn : fam.Nodup := List.Nodup.of_map Prod.fst (valid_family_slot_unique _ _ hv)
  have hmap : ∀ p∈F, shapeValidExit (q,p.1) := by
    intro p hp
    have hh := valid_family_member_all (shapeRepresentative q).block fam hv p (List.mem_toFinset.mp hp)
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  let f : F → RootSlot V q := fun p => ⟨p.val.1,hmap _ p.property⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact valid_family_slot_inj _ _ hv (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
      (congrArg Subtype.val he)
  let E := F.attach.image f
  have hE : ∀ t : RootSlot V q,t∉E → (D t).interiorCount=0 := by
    intro t ht
    rcases (hD t).2 with ⟨h0,_⟩|⟨_,hm⟩
    · exact h0
    · exfalso
      apply ht
      have hp : (t.val,capTriangle (D t))∈F := List.mem_toFinset.mpr hm
      exact mem_image.mpr ⟨⟨_,hp⟩,mem_attach _ _,Subtype.ext rfl⟩
  have hsum : (∑ t : RootSlot V q,(D t).interiorCount)=∑ t∈E,(D t).interiorCount := by
    symm
    apply sum_subset (subset_univ E)
    intro t _ ht
    exact hE t ht
  rw [hsum]
  change (∑ t∈F.attach.image f,(D t).interiorCount)=_
  rw [sum_image (fun _ _ _ _ he => hf he)]
  have heq : (∑ p ∈ F.attach,(D (f p)).interiorCount)=∑ p ∈ F.attach,(p.val.2.vertices.ncard-3) := by
    apply sum_congr rfl
    intro p _
    exact slotDiskGeometry_count _ _ hv (hD (f p)) (List.mem_toFinset.mp p.property) rfl
  rw [heq]
  calc
    _ = ∑ p ∈ F, (p.2.vertices.ncard-3) := sum_attach F (fun p : Finset V × PC V => p.2.vertices.ncard-3)
    _ = _ := List.sum_toFinset _ hn

#print axioms family_slotWeight_sum
end RandomThresholds.PlanarEnumeration
