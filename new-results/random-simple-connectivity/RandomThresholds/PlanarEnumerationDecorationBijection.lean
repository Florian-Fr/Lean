import RandomThresholds.PlanarEnumerationDecorationRelation
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.IrredAmbientStability
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] [LinearOrder V] in theorem perm_fixes_list {p : Equiv.Perm V} {l : List V}
    (h : l.map p=l) : ∀ v∈l,p v=v := by
  have hh : l.map p=l.map id := by simpa using h
  exact List.map_inj_left.mp hh

omit [Finite V] in theorem perm_fixes_finset_of_sort {p : Equiv.Perm V} {t : Finset V}
    (h : (t.sort (·≤·)).map p=t.sort (·≤·)) : ∀ v∈t,p v=v := by
  intro v hv
  exact perm_fixes_list h v (by simpa using hv)

omit [Finite V] in theorem rootOrder_map_fixed {D E : OrderedDisk V 0}
    {t : Finset V} (hD : List.ofFn D.order=t.sort (·≤·)) (hE : List.ofFn E.order=t.sort (·≤·))
    (he : OrderedDisk.Rel D E) : ∃ g : Equiv.Perm V, D.relabel g=E ∧ ∀ v∈t,g v=v := by
  obtain ⟨g,hg,hgo⟩ := he
  have hEq := OrderedDisk.rel_extensional g hg hgo
  have hh := rootDisk_order_map D g
  rw [hEq,hD,hE] at hh
  exact ⟨g,hEq,perm_fixes_finset_of_sort hh.symm⟩

theorem decoration_parent_unique {n : ℕ} (hn : 0<n)
    {a b : RootedDiskSizeClass V 0 n} {d : RootDecoration V n}
    (ha : DecorationCorresponds a d) (hb : DecorationCorresponds b d) : a=b := by
  obtain ⟨K,fam,hK,hKO,hf,hS,hD⟩ := ha
  obtain ⟨L,gam,hL,hLO,hg,hR,hE⟩ := hb
  let B := shapeRepresentative d.val.1
  have hmatch : ∀ p∈fam,∃ q∈gam,p.1=q.1 ∧ ∃ g : Equiv.Perm V,p.2.map g=q.2 ∧ ∀ v∈p.1,g v=v := by
    intro p hp
    have hh := valid_family_member_all B.block fam hf p hp
    let t : RootSlot V d.val.1 := ⟨p.1,⟨hh.1,hh.2.1,hh.2.2.1⟩⟩
    obtain ⟨D,hDc,hDO,hDm⟩ := hD t
    obtain ⟨E,hEc,hEO,hEm⟩ := hE t
    have he : OrderedDisk.Rel D E := Quotient.exact (hDc.trans hEc.symm)
    have hc := disk_chart_count_eq he
    rcases hDm with ⟨h0,hno⟩|⟨hpos,hpD⟩
    · exact False.elim (hno ⟨p,hp,rfl⟩)
    · have hP : (t.val,capTriangle D)=p := valid_family_slot_inj _ _ hf hpD hp rfl
      rcases hEm with ⟨h0',_⟩|⟨_,hpE⟩
      · exact False.elim (by omega)
      · obtain ⟨g,hDE,hfix⟩ := rootOrder_map_fixed hDO hEO he
        refine ⟨(t.val,capTriangle E),hpE,rfl,g,?_,hfix⟩
        have heq := congrArg Prod.snd hP
        change capTriangle D=p.2 at heq
        rw [← heq,← capTriangle_relabel,hDE]
  have hrev : ∀ p∈gam,∃ q∈fam,q.1=p.1 := by
    intro p hp
    have hh := valid_family_member_all B.block gam hg p hp
    let t : RootSlot V d.val.1 := ⟨p.1,⟨hh.1,hh.2.1,hh.2.2.1⟩⟩
    obtain ⟨D,hDc,_,hDm⟩ := hD t
    obtain ⟨E,hEc,_,hEm⟩ := hE t
    have hc := disk_chart_count_eq (Quotient.exact (hDc.trans hEc.symm))
    rcases hEm with ⟨_,hno⟩|⟨hpos,_⟩
    · exact False.elim (hno ⟨p,hp,rfl⟩)
    · rcases hDm with ⟨h0,_⟩|⟨_,hpD⟩
      · exact False.elim (by omega)
      · exact ⟨(t.val,capTriangle D),hpD,rfl⟩
  obtain ⟨p,hp,hfix⟩ := family_parent_rel B.block fam gam hf hg hS hR hmatch hrev
  have hroot : triangleRoot K=B.block.root := by rw [← order_list_root,hKO,B.order_set]
  have hroot' : triangleRoot L=B.block.root := by rw [← order_list_root,hLO,B.order_set]
  have hLorder : List.ofFn (K.relabel p).order=List.ofFn L.order := by
    rw [rootDisk_order_map,hKO,hLO]
    have hm : ∀ v∈B.order,p v=v := by
      intro v hv
      apply hfix
      apply mem_vertices_of_mem B.block.root_mem
      rw [← B.order_set,List.mem_toFinset]
      exact hv
    calc
      _ = B.order.map id := List.map_inj_left.mpr hm
      _ = _ := by simp; rfl
  have hO := orderedDisk_order_eq_of_list hLorder
  have hrootEq : triangleRoot (K.relabel p)=triangleRoot L := by rw [← order_list_root,hLorder,order_list_root]
  have hcK : K.interiorCount=n := by change diskClassInterior (diskShape K)=n; rw [← hK]; exact a.property
  have hcL : L.interiorCount=n := by change diskClassInterior (diskShape L)=n; rw [← hL]; exact b.property
  have hcK' := disk_chart_count_eq (K.relabel_rel p)
  have hmap : (K.relabel p).disk=L.disk := by
    rw [← uncapTriangle_inverse (K.relabel p) (by omega),← uncapTriangle_inverse L (by omega),
      capTriangle_relabel,hp,hrootEq]
  have hrel : OrderedDisk.Rel K L := ⟨p,hmap,fun i=>congrFun hO i⟩
  apply Subtype.ext
  rw [hK,hL]
  exact Quotient.sound hrel

theorem parent_decoration_unique {n : ℕ}
    {parent : RootedDiskSizeClass V 0 n} {d d' : RootDecoration V n}
    (ha : DecorationCorresponds parent d) (hb : DecorationCorresponds parent d') : d=d' := by
  obtain ⟨K,fam,hK,hKO,hf,hS,hD⟩ := ha
  obtain ⟨L,gam,hL,hLO,hg,hR,hE⟩ := hb
  obtain ⟨p,hp,hpo⟩ := Quotient.exact (hK.symm.trans hL)
  have hKL := OrderedDisk.rel_extensional p hp hpo
  let B := shapeRepresentative d.val.1
  let C := shapeRepresentative d'.val.1
  let B' := mapOrdered B p.toEmbedding
  have hOrder : B'.order=C.order := by
    change B.order.map p=C.order
    rw [← hKO,← hLO,← rootDisk_order_map,hKL]
  have hRoot : B'.block.root=C.block.root := by rw [← B'.order_set,← C.order_set,hOrder]
  have hFam := validFamily_map B fam hf p
  have hMap := realizesFamily_map B fam hS p
  rw [← capTriangle_relabel,hKL] at hMap
  have hSphere : B'.block.sphere=C.block.sphere :=
    familyRoot_unique B'.block C.block (mapFamily p fam) gam hFam hg hMap hR hRoot
  have hBC : B'=C := orderedBlock_eq_of_sphere_order hSphere hOrder
  have hq : d.val.1=d'.val.1 := by
    have hrel : OrderedBlock.Rel B C := ⟨p,hSphere,hOrder⟩
    exact (Quotient.out_eq d.val.1).symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq d'.val.1))
  -- Unpack the two dependent records so their identical root alphabets
  -- can be identified without changing any chosen representative.
  rcases d with ⟨⟨q,f⟩,hd⟩
  rcases d' with ⟨⟨q',f'⟩,hd'⟩
  change q=q' at hq
  subst q'
  have hpB : (shapeRepresentative q).block.sphere.map p=(shapeRepresentative q).block.sphere := hSphere
  have hpO : (shapeRepresentative q).order.map p=(shapeRepresentative q).order := hOrder
  have hpR : ∀ v∈(shapeRepresentative q).block.root,p v=v := by
    intro v hv
    apply perm_fixes_list hpO
    rw [← List.mem_toFinset,(shapeRepresentative q).order_set]
    exact hv
  have hFix : ∀ v∈(shapeRepresentative q).block.sphere.vertices,p v=v :=
    sphere_aut_rigid_root_triangle (shapeRepresentative q).block.sphere_isSphere p
      (fun F hF => by rw [← hpB]; exact mem_map_iff.mpr ⟨F,hF,by rw [Finset.map_eq_image]; rfl⟩)
      ⟨(shapeRepresentative q).block.root_mem,(shapeRepresentative q).block.root_card⟩ hpR
  have hB' : B'=shapeRepresentative q := hBC
  change ValidRootFamily B'.block (mapFamily p fam) at hFam
  change RealizesRootFamily B'.block (mapFamily p fam) (capTriangle L) at hMap
  rw [hB'] at hFam hMap
  have hMem : ∀ a : Finset V × PC V,a∈mapFamily p fam ↔ a∈gam :=
    fun a => ⟨familyChild_unique _ _ _ hFam hg hMap hR,
      familyChild_unique _ _ _ hg hFam hR hMap⟩
  apply Subtype.ext
  have hfEq : f=f' := by
    funext t
    obtain ⟨D,hDc,hDO,hDm⟩ := hD t
    obtain ⟨E,hEc,hEO,hEm⟩ := hE t
    have htf : ∀ v∈t.val,p v=v := by
      intro v hv
      exact hFix v (mem_vertices_of_mem t.property.1 hv)
    have htmap : t.val.map p.toEmbedding=t.val := map_eq_of_pointwise_fixed p htf
    have hmapList : (t.val.sort (·≤·)).map p=t.val.sort (·≤·) := by
      calc
        _ = (t.val.sort (·≤·)).map id := List.map_inj_left.mpr (fun v hv=>htf v (by simpa using hv))
        _ = _ := by simp
    have hGeom : SlotDiskGeometry t.val gam (D.relabel p) := by
      refine ⟨by rw [rootDisk_order_map,hDO,hmapList],?_⟩
      have hcnt := disk_chart_count_eq (D.relabel_rel p)
      rcases hDm with ⟨hz,hn⟩|⟨hpos,hm⟩
      · refine Or.inl ⟨by omega,?_⟩
        rintro ⟨a,ha,he⟩
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ((hMem a).mpr ha)
        have hc' : c.1=t.val := Finset.map_injective p.toEmbedding (he.trans htmap.symm)
        exact hn ⟨c,hc,hc'⟩
      · refine Or.inr ⟨by omega,(hMem _).mp ?_⟩
        have hh : ((t.val,capTriangle D).1.map p.toEmbedding,(t.val,capTriangle D).2.map p)∈mapFamily p fam :=
          List.mem_map.mpr ⟨_,hm,rfl⟩
        change (t.val.map p.toEmbedding,(capTriangle D).map p)∈mapFamily p fam at hh
        rwa [htmap,← capTriangle_relabel] at hh
    have hEq := slotDiskGeometry_unique _ gam hg hGeom ⟨hEO,hEm⟩
    have hDE : OrderedDisk.Rel D E := by rw [← hEq]; exact D.relabel_rel p
    exact hDc.symm.trans ((Quotient.sound hDE).trans hEc)
  exact congrArg (fun c : RootSlot V q → RootedDiskClass V 0 => (⟨q,c⟩ : Σ q : OrderedShape V,RootSlot V q → RootedDiskClass V 0)) hfEq

/-- The genuine finite ordinary rooted triangular disk catalogue is
in bijection with the genuine irreducible-root decoration catalogue. -/
noncomputable def rootDecorationEquiv {n : ℕ} (hn : 0<n) (hsize : n+5≤Nat.card V) :
    RootedDiskSizeClass V 0 n ≃ RootDecoration V n :=
  Equiv.ofBijective (fun p => Classical.choose (parent_has_decoration hn p)) (by
    constructor
    · intro a b he
      change Classical.choose (parent_has_decoration hn a)=Classical.choose (parent_has_decoration hn b) at he
      have hh := Classical.choose_spec (parent_has_decoration hn b)
      rw [← he] at hh
      exact decoration_parent_unique hn (Classical.choose_spec (parent_has_decoration hn a)) hh
    · intro d
      obtain ⟨p,hp⟩ := decoration_has_parent d hsize
      exact ⟨p,parent_decoration_unique (Classical.choose_spec (parent_has_decoration hn p)) hp⟩)

theorem rootDecoration_actual_count {n : ℕ} (hn : 0<n) (hsize : n+5≤Nat.card V) :
    rootedDiskCount V 0 n=Nat.card (RootDecoration V n) :=
  Nat.card_congr (rootDecorationEquiv hn hsize)

#print axioms rootDecorationEquiv
#print axioms rootDecoration_actual_count
end RandomThresholds.PlanarEnumeration
