import RandomThresholds.PlanarEnumerationSlotExtraction
import RandomThresholds.ActualRootAllocation
import RandomThresholds.PlanarEnumerationFamilyParentRel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.IrredAmbientStability RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

def DecorationCorresponds {n : ℕ} (parent : RootedDiskSizeClass V 0 n) (d : RootDecoration V n) : Prop :=
  ∃ (K : OrderedDisk V 0) (fam : RootFamily V),
    parent.val=diskShape K ∧ List.ofFn K.order=(shapeRepresentative d.val.1).order ∧
    ValidRootFamily (shapeRepresentative d.val.1).block fam ∧
    RealizesRootFamily (shapeRepresentative d.val.1).block fam (capTriangle K) ∧
    (∀ t : RootSlot V d.val.1, MatchesSlot (d.val.2 t) t.val fam)

omit [Finite V] in theorem orderedBlock_eq_of_sphere_order {B C : OrderedBlock V}
    (hs : B.block.sphere=C.block.sphere) (ho : B.order=C.order) : B=C := by
  have hr : B.block.root=C.block.root := by rw [← B.order_set,← C.order_set,ho]
  cases B with
  | mk b o hl hset =>
    cases C with
    | mk c o' hl' hset' =>
      cases b; cases c; cases hs; cases hr; cases ho; rfl

omit [Finite V] in theorem orderedBlock_order_triple (B : OrderedBlock V) :
    ∃ x y z : V, B.order=[x,y,z] ∧ B.block.root={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z := by
  have hn : B.order.Nodup := by
    apply List.nodup_iff_length_dedup_eq.mpr
    rw [← List.card_toFinset,B.order_set,B.block.root_card,B.order_length]
  obtain ⟨x,y,z,h⟩ : ∃ x y z : V,B.order=[x,y,z] := by
    have hl := B.order_length
    generalize hh : B.order=l at hl
    cases l with
    | nil => simp at hl
    | cons x l =>
      cases l with
      | nil => simp at hl
      | cons y l =>
        cases l with
        | nil => simp at hl
        | cons z l =>
          have hnil : l=[] := List.length_eq_zero_iff.mp (by simpa using hl)
          subst l
          exact ⟨x,y,z,rfl⟩
  rw [h] at hn
  simp at hn
  have hset := B.order_set
  rw [h] at hset
  simp at hset
  exact ⟨x,y,z,h,hset.symm,hn.1.1,hn.1.2,hn.2⟩

omit [Finite V] in theorem rootDisk_order_map (K : OrderedDisk V 0) (p : Equiv.Perm V) :
    List.ofFn (K.relabel p).order=(List.ofFn K.order).map p := by
  change List.ofFn (p∘K.order)=(List.ofFn K.order).map p
  rw [List.map_ofFn]

theorem decoration_has_parent {n : ℕ} (d : RootDecoration V n) (hsize : n+5≤Nat.card V) :
    ∃ parent,DecorationCorresponds parent d := by
  obtain ⟨fam,hf,hmatch,hweight⟩ := allocate_rootDecoration n d hsize
  let B := shapeRepresentative d.val.1
  obtain ⟨S,hS⟩ := realize_root_family B.block fam hf
  have hr : B.block.root∈S :=
    (family_root_facet_present_iff B.block fam hf hS B.block.root_mem B.block.root_card).mpr
      (by rintro ⟨p,hp,h⟩; exact (valid_family_member_all B.block fam hf p hp).2.2.1 h)
  obtain ⟨x,y,z,hO,hroot,hxy,hxz,hyz⟩ := orderedBlock_order_triple B
  obtain ⟨K,_,h0,h1,h2,hcap,hV⟩ := rootedSphere_ordered_puncture hS.sphere hxy hxz hyz (hroot ▸ hr)
  have hk : K.interiorCount=n := by
    unfold OrderedDisk.interiorCount
    rw [hV,hS.weight,hweight]
    have hn := d.property
    change (B.block.sphere.vertices.ncard-3)+(∑ t,diskClassInterior (d.val.2 t))=n at hn
    have hge := block_vertices_ge_four B.block
    omega
  let parent : RootedDiskSizeClass V 0 n := ⟨diskShape K,hk⟩
  exact ⟨parent,K,fam,rfl,(order_list_eq h0 h1 h2).trans hO.symm,hf,hcap.symm ▸ hS,hmatch⟩

theorem parent_has_decoration {n : ℕ} (hn : 0<n) (parent : RootedDiskSizeClass V 0 n) :
    ∃ d,DecorationCorresponds parent d := by
  let K := parent.val.out
  have hK : diskShape K=parent.val := Quotient.out_eq _
  have hcount := parent.property
  rw [← hK] at hcount
  change K.interiorCount=n at hcount
  have hKpos : 0<K.interiorCount := by omega
  let S := capTriangle K
  have hS := capTriangle_sphere K hKpos
  have hr : triangleRoot K∈S := mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨card_pos.mp (by rw [triangleRoot_card]; omega),Subset.rfl⟩))
  have hr3 := triangleRoot_card K
  obtain ⟨T,hT⟩ := exists_blockTree S hS (triangleRoot K) hr hr3
  cases T with
  | node b mark ch =>
    have hb : b.root=triangleRoot K := hT.root
    have hn' := represented_introduction_nodup hS hr hr3 hT
    have hf : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
      simpa [introducedWithRoot,treeRoot,treeIntroduced,List.append_assoc] using hn'
    have hx (f : Finset V) : forestExitCount f ch≤1 := by
      have hh := hT.exits f
      change forestExitCount f ch=missingIndicator S f at hh
      rw [hh]; unfold missingIndicator; split_ifs <;> omega
    have hv : ValidForest b ch := hT.valid
    obtain ⟨A,hA⟩ := realize_forest b ch hv hf hx
    have hEq : A=S := by
      apply sphere_eq_of_faceIndicator hA.sphere hS
      intro f
      change faceIndicator A f=faceIndicator S f
      have hh := hA.facets f
      have hT1 := hT.facets f
      have hT2 := hT.exits f
      change faceIndicator b.sphere f+forestFacetCount f ch=faceIndicator S f+2*missingIndicator S f at hT1
      change forestExitCount f ch=missingIndicator S f at hT2
      omega
    have hAS : RealizesForest b ch S := hEq ▸ hA
    obtain ⟨fam,hfam,hSf⟩ := family_from_forest b ch hv hf hx hAS
    let B : OrderedBlock V := ⟨b,List.ofFn K.order,by simp,(order_list_root K).trans hb.symm⟩
    let q := shapeOf B
    obtain ⟨p,hps,hpo⟩ := shape_has_chart B
    have hps' : (mapOrdered B p.symm.toEmbedding).block.sphere=(shapeRepresentative q).block.sphere := by
      change B.block.sphere.map p.symm=_
      rw [← hps,PreAbstractSimplicialComplex.map_map]
      have hId : (p.symm : V→V)∘p=id := by funext v; simp
      rw [hId,PreAbstractSimplicialComplex.map_id]
    have hpo' : (mapOrdered B p.symm.toEmbedding).order=(shapeRepresentative q).order := by
      change B.order.map p.symm=_
      rw [← hpo,List.map_map]
      simp
      rfl
    have hB := orderedBlock_eq_of_sphere_order hps' hpo'
    let L := K.relabel p.symm
    let gam := mapFamily p.symm fam
    have hgam := validFamily_map B fam hfam p.symm
    rw [hB] at hgam
    have hLS := realizesFamily_map B fam hSf p.symm
    rw [hB,← capTriangle_relabel K p.symm] at hLS
    have horder : List.ofFn L.order=(shapeRepresentative q).order := by
      rw [show L=K.relabel p.symm from rfl,rootDisk_order_map]
      exact hpo'
    have hLc : L.interiorCount=n := (disk_chart_count_eq (K.relabel_rel p.symm)).symm.trans hcount
    have hslot (t : RootSlot V q) : ∃ D : OrderedDisk V 0, SlotDiskGeometry t.val gam D :=
      family_slotDisk_exists _ gam hgam t.val t.property.2.1
    let D (t : RootSlot V q) := Classical.choose (hslot t)
    have hD (t : RootSlot V q) := Classical.choose_spec (hslot t)
    let data : Σ q : OrderedShape V,RootSlot V q → RootedDiskClass V 0 := ⟨q,fun t=>diskShape (D t)⟩
    have hw : shapeWeight q + (∑ t,(D t).interiorCount)=n := by
      rw [family_slotWeight_sum q gam hgam D hD]
      have h := hLS.weight
      rw [capTriangle_vertices] at h
      change L.disk.vertices.ncard=(shapeRepresentative q).block.sphere.vertices.ncard+familyWeight gam at h
      have hvn := ordered_triangle_vertex_count L
      rw [hLc] at hvn
      change (shapeRepresentative q).block.sphere.vertices.ncard-3+familyWeight gam=n
      have hge := block_vertices_ge_four (shapeRepresentative q).block
      omega
    let d : RootDecoration V n := ⟨data,hw⟩
    have hL : diskShape L=parent.val := (Quotient.sound (K.relabel_rel p.symm)).symm.trans hK
    exact ⟨d,L,gam,hL.symm,horder,hgam,hLS,fun t=>⟨D t,rfl,(hD t).1,(hD t).2⟩⟩

#print axioms decoration_has_parent
#print axioms parent_has_decoration
end RandomThresholds.PlanarEnumeration
