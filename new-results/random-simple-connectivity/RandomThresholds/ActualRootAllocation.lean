import RandomThresholds.ActualRootDecoration
import RandomThresholds.PlanarEnumerationFamilyRelabel
import RandomThresholds.PlanarEnumerationTripleRelocate
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
namespace RandomThresholds.PlanarEnumeration
variable {V : Type} [LinearOrder V] [Finite V]

def MatchesSlot (d : RootedDiskClass V 0) (t : Finset V) (fam : RootFamily V) : Prop :=
  ∃ D : OrderedDisk V 0, diskShape D=d ∧
    List.ofFn D.order=t.sort (·≤·) ∧
    ((D.interiorCount=0 ∧ ¬∃ p∈fam,p.1=t) ∨
      (0<D.interiorCount ∧ (t,capTriangle D)∈fam))

theorem ordered_triangle_vertex_count (D : OrderedDisk V 0) :
    D.disk.vertices.ncard=D.interiorCount+3 := by
  have h : Set.range D.order ⊆ D.disk.vertices := by
    rintro _ ⟨i,rfl⟩
    exact orderedDisk_order_vertex D i
  have hc := Set.ncard_le_ncard h
  rw [Set.ncard_range_of_injective D.injective] at hc
  simp only [Nat.card_fin] at hc
  unfold OrderedDisk.interiorCount
  omega

theorem block_sphere_vertex_count (q : OrderedShape V) :
    (shapeRepresentative q).block.sphere.vertices.ncard=shapeWeight q+3 := by
  have h := block_vertices_ge_four (shapeRepresentative q).block
  unfold shapeWeight IrredBlock.weight
  omega

/-- Relabel the actual chosen child so its ordered boundary is the increasing
slot triangle and all its interior vertices are unused in the current
realized sphere. -/
theorem relocate_to_sorted_slot (K : PC V) (D : OrderedDisk V 0)
    {t : Finset V} (ht : t∈K) (ht3 : t.card=3)
    (hsize : K.vertices.ncard+D.disk.vertices.ncard ≤ Nat.card V+1) :
    ∃ R : OrderedDisk V 0, diskShape R=diskShape D ∧
      List.ofFn R.order=t.sort (·≤·) ∧ triangleRoot R=t ∧
      R.interiorCount=D.interiorCount ∧ K.vertices∩R.disk.vertices=↑t := by
  let e := t.orderEmbOfFin ht3
  have h01 : e 0≠e 1 := fun h => (by decide : (0:Fin 3)≠1) (e.injective h)
  have h02 : e 0≠e 2 := fun h => (by decide : (0:Fin 3)≠2) (e.injective h)
  have h12 : e 1≠e 2 := fun h => (by decide : (1:Fin 3)≠2) (e.injective h)
  have hset : ({e 0,e 1,e 2}:Finset V)=t := by
    rw [← t.image_orderEmbOfFin_univ ht3]
    ext v
    simp only [mem_insert,mem_singleton,mem_image,mem_univ,true_and]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨i,rfl⟩
      change e i=e 0 ∨ e i=e 1 ∨ e i=e 2
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  obtain ⟨R,hR,h0,h1,h2,hI⟩ :=
    relocate_triangle_disk K D h01 h02 h12 (hset.symm ▸ ht) hsize
  have he : R.order=e := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨R,(Quotient.sound hR).symm,?_,?_,(disk_chart_count_eq hR).symm,?_⟩
  · rw [he,List.ofFn_eq_map]
    exact t.listMap_orderEmbOfFin_finRange ht3
  · rw [triangleRoot,h0,h1,h2,hset]
  · rw [hset] at hI
    exact hI

/-- Matching data remain valid when a child at a different slot is inserted:
in particular an earlier zero-interior slot remains unoccupied. -/
theorem matchesSlot_cons_other {d : RootedDiskClass V 0} {t u : Finset V}
    {B : PC V} {fam : RootFamily V} (hne : t≠u) (h : MatchesSlot d t fam) :
    MatchesSlot d t ((u,B)::fam) := by
  obtain ⟨D,hd,ho,hz | hp⟩ := h
  · refine ⟨D,hd,ho,Or.inl ⟨hz.1,?_⟩⟩
    rintro ⟨p,hp,he⟩
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hne he.symm
    · exact hz.2 ⟨p,hp,he⟩
  · exact ⟨D,hd,ho,Or.inr ⟨hp.1,List.mem_cons_of_mem _ hp.2⟩⟩

/-- Finite actual allocation of all nonempty child interiors into disjoint
fresh ambient labels, respecting every actual ordered exit slot. -/
theorem allocate_rootDecoration (n : ℕ) (d : RootDecoration V n)
    (hsize : n+5≤Nat.card V) :
    ∃ fam : RootFamily V, ValidRootFamily (shapeRepresentative d.val.1).block fam ∧
      (∀ t : RootSlot V d.val.1, MatchesSlot (d.val.2 t) t.val fam) ∧
      familyWeight fam=∑ t,diskClassInterior (d.val.2 t) := by
  let q := d.val.1
  let b := (shapeRepresentative q).block
  let w (t : RootSlot V q) := diskClassInterior (d.val.2 t)
  have hn : shapeWeight q + ∑ t,w t = n := d.property
  have H (S : Finset (RootSlot V q)) :
      ∃ fam : RootFamily V, ValidRootFamily b fam ∧
        (∀ p∈fam, ∃ s∈S, p.1=s.val) ∧
        (∀ t∈S, MatchesSlot (d.val.2 t) t.val fam) ∧
        familyWeight fam=∑ t∈S,w t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],trivial,by simp,by simp,by simp [familyWeight]⟩
    | @insert t S ht ih =>
      obtain ⟨fam,hv,hslots,hmatches,hw⟩ := ih
      have ht' : t.val∈b.sphere ∧ t.val.card=3 ∧ t.val≠b.root := t.property
      have hfresh : ∀ p∈fam,t.val≠p.1 := by
        intro p hp he
        obtain ⟨s,hs,he'⟩ := hslots p hp
        exact ht ((show t=s from Subtype.ext (he.trans he')) ▸ hs)
      obtain ⟨K,hK⟩ := realize_root_family b fam hv
      have htK : t.val∈K := by
        have hz := familySlotCount_zero hfresh
        have hf := hK.facets t.val
        have hbase : faceIndicator b.sphere t.val=1 := by simp [faceIndicator,ht'.1,ht'.2.1]
        rw [hz,hbase] at hf
        exact ((faceIndicator_pos_iff K t.val).mp (by omega)).1
      let D : OrderedDisk V 0 := (d.val.2 t).out
      have hD : diskShape D=d.val.2 t := Quotient.out_eq _
      have hDcount : D.interiorCount=w t := by
        change D.interiorCount=diskClassInterior (d.val.2 t)
        rw [← hD]
        rfl
      have hbound : ∑ i ∈ insert t S,w i ≤ ∑ i,w i :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_insert ht] at hbound
      have hreloc : K.vertices.ncard+D.disk.vertices.ncard ≤ Nat.card V+1 := by
        rw [hK.weight,show b.sphere.vertices.ncard=shapeWeight q+3 from block_sphere_vertex_count q,
          ordered_triangle_vertex_count D,hw,hDcount]
        omega
      obtain ⟨R,hR,hRorder,hRt,hRcount,hRI⟩ :=
        relocate_to_sorted_slot K D htK ht'.2.1 hreloc
      have hRclass := hR.trans hD
      have hRw := hRcount.trans hDcount
      by_cases hz : R.interiorCount=0
      · refine ⟨fam,hv,?_,?_,?_⟩
        · intro p hp
          obtain ⟨s,hs,hp'⟩ := hslots p hp
          exact ⟨s,mem_insert_of_mem hs,hp'⟩
        · intro s hs
          rcases mem_insert.mp hs with rfl|hs
          · refine ⟨R,hRclass,hRorder,Or.inl ⟨hz,?_⟩⟩
            rintro ⟨p,hp,hps⟩
            exact hfresh p hp hps.symm
          · exact hmatches s hs
        · rw [sum_insert ht,hw,← hRw,hz,zero_add]
      · let C := capTriangle R
        let fam' : RootFamily V := (t.val,C)::fam
        have hp : 0<R.interiorCount := by omega
        have hCt : t.val∈C := by
          change t.val∈R.disk⊔simplex (triangleRoot R)
          rw [hRt,PreAbstractSimplicialComplex.mem_sup]
          exact Or.inr (mem_simplex.mpr ⟨card_pos.mp (by rw [ht'.2.1]; omega),Subset.rfl⟩)
        have hCvertices : C.vertices=R.disk.vertices := capTriangle_vertices R
        have hRI' : K.vertices∩C.vertices=↑t.val := by rw [hCvertices,hRI]
        have hI : b.sphere.vertices∩C.vertices=↑t.val := by
          ext v
          constructor
          · intro h
            have hh : v∈K.vertices∩C.vertices :=
              ⟨(hK.vertices v).mpr (Or.inl h.1),h.2⟩
            rwa [hRI'] at hh
          · intro h
            exact ⟨mem_vertices_of_mem ht'.1 h,mem_vertices_of_mem hCt h⟩
        have hsep : ∀ p∈fam,t.val≠p.1 ∧ C.vertices∩p.2.vertices⊆b.sphere.vertices := by
          intro p hp'
          refine ⟨hfresh p hp',?_⟩
          intro v hv'
          have hKV := (hK.vertices v).mpr (Or.inr ⟨p,hp',hv'.2⟩)
          have hmem : v∈K.vertices∩C.vertices := ⟨hKV,hv'.1⟩
          rw [hRI'] at hmem
          exact mem_vertices_of_mem ht'.1 hmem
        refine ⟨fam',⟨ht'.1,ht'.2.1,ht'.2.2,capTriangle_sphere R hp,hCt,hI,hsep,hv⟩,?_,?_,?_⟩
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl|hp'
          · exact ⟨t,mem_insert_self _ _,rfl⟩
          · obtain ⟨s,hs,hp''⟩ := hslots p hp'
            exact ⟨s,mem_insert_of_mem hs,hp''⟩
        · intro s hs
          rcases mem_insert.mp hs with rfl|hs
          · exact ⟨R,hRclass,hRorder,Or.inr ⟨hp,List.mem_cons_self⟩⟩
          · have hne : s.val≠t.val := fun h => ht ((Subtype.ext h).symm ▸ hs)
            exact matchesSlot_cons_other hne (hmatches s hs)
        · change (C.vertices.ncard-3)+familyWeight fam=_
          rw [hCvertices,ordered_triangle_vertex_count R,Nat.add_sub_cancel,hw,hRw,sum_insert ht]
  obtain ⟨fam,hv,_,hm,hw⟩ := H univ
  exact ⟨fam,hv,fun t => hm t (mem_univ _),hw⟩

end RandomThresholds.PlanarEnumeration
