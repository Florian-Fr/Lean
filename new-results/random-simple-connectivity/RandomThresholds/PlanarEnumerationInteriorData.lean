import RandomThresholds.PlanarEnumerationInteriorFill
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

structure InteriorData {m : ℕ} (K : OrderedDisk V m) (E : OrderedDisk V (m+1)) : Prop where
  union : K.disk=E.disk⊔simplex {K.order 0,K.order 1,E.order 1}
  order : E.order=earOrder K.order (E.order 1)
  baseOrder : K.order=arcOrder E.order 2 (m+1+3)
  absentChord : ({E.order 0,E.order 2}:Finset V)∉E.disk
  interior : E.order 1∉(K.disk.pseudomanifoldBoundary 2).vertices
  count : E.interiorCount+1=K.interiorCount

omit [Finite V] in theorem InteriorData.relabel {m : ℕ} {K : OrderedDisk V m} {E : OrderedDisk V (m+1)}
    (h : InteriorData K E) (p : Equiv.Perm V) : InteriorData (K.relabel p) (E.relabel p) := by
  constructor
  · have hh := congrArg (fun A : PC V => A.map p) h.union
    rw [complex_map_sup,map_simplex,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at hh
    exact hh
  · change p∘E.order=earOrder (p∘K.order) (p (E.order 1))
    rw [earOrder_map]
    exact congrArg (fun c : Fin (m+1+3)→V => p∘c) h.order
  · change p∘K.order=arcOrder (p∘E.order) 2 (m+1+3)
    rw [h.baseOrder,arcOrder_map]
  · change ({p (E.order 0),p (E.order 2)}:Finset V)∉E.disk.map p
    intro hm
    rw [mem_map_iff] at hm
    obtain ⟨f,hf,he⟩ := hm
    have hh : ({E.order 0,E.order 2}:Finset V).image p={p (E.order 0),p (E.order 2)} := by simp
    exact h.absentChord ((Finset.image_injective p.injective (he.trans hh.symm)) ▸ hf)
  · change p (E.order 1)∉((K.disk.map p).pseudomanifoldBoundary 2).vertices
    rw [← map_pseudomanifoldBoundary K.disk 2 p.injective,vertices_map_perm]
    rintro ⟨v,hv,he⟩
    exact h.interior (p.injective he ▸ hv)
  · rw [← disk_chart_count_eq (E.relabel_rel p),← disk_chart_count_eq (K.relabel_rel p)]
    exact h.count

omit [Finite V] in theorem InteriorData.root_values {m : ℕ} {K : OrderedDisk V m} {E : OrderedDisk V (m+1)}
    (h : InteriorData K E) : E.order 0=K.order 0 ∧ E.order 2=K.order 1 := by
  exact ⟨h.order ▸ earOrder_zero K.order (E.order 1),h.order ▸ earOrder_two K.order (E.order 1)⟩

omit [Finite V] in theorem InteriorData.peeled {m : ℕ} {K : OrderedDisk V m} {E : OrderedDisk V (m+1)}
    (h : InteriorData K E) :
    E.disk=sdiffFacets K.disk (simplex {K.order 0,K.order 1,E.order 1}) 2 := by
  obtain ⟨hx,hy⟩ := h.root_values
  let x := K.order 0
  let y := K.order 1
  let z := E.order 1
  have hxz : x≠z := by
    intro h
    apply (fin_ne_add_one (0:Fin (m+1+3)))
    exact E.injective (hx.trans h)
  have hyz : y≠z := by
    intro h
    have he := E.injective (hy.trans h)
    have hh := congrArg Fin.val he
    change (2:Fin (m+1+3)).val=(1:Fin (m+1+3)).val at hh
    have h2 : (2:Fin (m+1+3)).val=2 := by change 2%(m+1+3)=2; exact Nat.mod_eq_of_lt (by omega)
    rw [h2] at hh; simp at hh
  have hxy : x≠y := fun h => fin_ne_add_one (0:Fin (m+3)) (K.injective h)
  have h1 : E.disk.IsBoundaryRidge 2 {x,z} := by
    rw [show x=E.order 0 from hx.symm]
    exact orderedDisk_boundary_edge E 0
  have h2 : E.disk.IsBoundaryRidge 2 {y,z} := by
    rw [show y=E.order 2 from hy.symm,pair_comm]
    have hh := orderedDisk_boundary_edge E (1:Fin (m+1+3))
    have he : (1:Fin (m+1+3))+1=2 := by
      apply Fin.ext
      change (1+1)%(m+1+3)=2%(m+1+3)
      rfl
    simpa only [he] using hh
  have hn : ({x,y}:Finset V)∉E.disk := by
    change ({K.order 0,K.order 1}:Finset V)∉E.disk
    rw [← hx,← hy]
    exact h.absentChord
  have hi : E.disk⊓simplex {x,y,z}=simplex {z,x}⊔simplex {z,y} := by
    simpa [pair_comm] using triangle_intersection_missing_edge ((isRidge_iff.mp h1.1).1) ((isRidge_iff.mp h2.1).1) hn
  rw [h.union]
  symm
  apply eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary (by decide) E.isBall.isPure
  change E.disk⊓simplex {x,y,z}≤_
  rw [hi,pair_comm z x,pair_comm z y]
  have hh := triangle_two_edge_boundary hxy hxz hyz
  exact sup_le (simplex_boundary_of_proper_edge hh.1) (simplex_boundary_of_proper_edge hh.2)

omit [Finite V] in theorem InteriorData.parent_eq {m : ℕ}
    {K L : OrderedDisk V m} {E : OrderedDisk V (m+1)}
    (h : InteriorData K E) (h' : InteriorData L E) : K=L := by
  have ho := h.baseOrder.trans h'.baseOrder.symm
  have hd : K.disk=L.disk := h.union.trans (by rw [ho]; exact h'.union.symm)
  apply orderedDisk_data_injective
  unfold OrderedDisk.data
  rw [hd,ho]

omit [Finite V] in theorem InteriorData.piece_eq {m : ℕ}
    {K : OrderedDisk V m} {E F : OrderedDisk V (m+1)}
    (h : InteriorData K E) (h' : InteriorData K F) : E=F := by
  let x := K.order 0
  let y := K.order 1
  let z := E.order 1
  let w := F.order 1
  have hxy : x≠y := fun he => fin_ne_add_one (0:Fin (m+3)) (K.injective he)
  have hxz : x≠z := by
    intro he
    apply h.interior
    change z∈(K.disk.pseudomanifoldBoundary 2).vertices
    rw [← he,orderedDisk_boundary_vertices K]
    exact ⟨0,rfl⟩
  have hyz : y≠z := by
    intro he
    apply h.interior
    change z∈(K.disk.pseudomanifoldBoundary 2).vertices
    rw [← he,orderedDisk_boundary_vertices K]
    exact ⟨1,rfl⟩
  have hxw : x≠w := by
    intro he
    apply h'.interior
    change w∈(K.disk.pseudomanifoldBoundary 2).vertices
    rw [← he,orderedDisk_boundary_vertices K]
    exact ⟨0,rfl⟩
  have hyw : y≠w := by
    intro he
    apply h'.interior
    change w∈(K.disk.pseudomanifoldBoundary 2).vertices
    rw [← he,orderedDisk_boundary_vertices K]
    exact ⟨1,rfl⟩
  have hf : ({x,y,z}:Finset V)∈K.disk := by
    rw [h.union]
    exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))
  have hg : ({x,y,w}:Finset V)∈K.disk := by
    rw [h'.union]
    exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))
  have hroot : K.disk.IsBoundaryRidge 2 {x,y} := orderedDisk_boundary_edge K 0
  obtain ⟨T,hT,hu⟩ := (boundary_iff_unique_incident (card_pair hxy)).mp hroot
  have hfI : ({x,y,z}:Finset V)∈K.disk.incidentFacets 2 {x,y} :=
    mem_incidentFacets_iff.mpr ⟨hf,by simp [insert_subset],by simp [hxy,hxz,hyz]⟩
  have hgI : ({x,y,w}:Finset V)∈K.disk.incidentFacets 2 {x,y} :=
    mem_incidentFacets_iff.mpr ⟨hg,by simp [insert_subset],by simp [hxy,hxw,hyw]⟩
  have he := (hu _ hfI).trans (hu _ hgI).symm
  have hz : z=w := by
    have hm : z∈({x,y,w}:Finset V) := he ▸ (by simp)
    simp [hxz.symm,hyz.symm] at hm
    exact hm
  have hz' : E.order 1=F.order 1 := hz
  apply orderedDisk_data_injective
  unfold OrderedDisk.data
  rw [h.peeled,h'.peeled,h.order,h'.order,hz']

omit [Finite V] in theorem InteriorData.parent_rel {m : ℕ}
    {K L : OrderedDisk V m} {E F : OrderedDisk V (m+1)}
    (h : InteriorData K E) (h' : InteriorData L F) (he : OrderedDisk.Rel E F) :
    OrderedDisk.Rel K L := by
  obtain ⟨p,hE,hO⟩ := he
  have hh := h.relabel p
  rw [OrderedDisk.rel_extensional p hE hO] at hh
  have heq := hh.parent_eq h'
  rw [← heq]
  exact K.relabel_rel p

omit [Finite V] in theorem InteriorData.piece_rel {m : ℕ}
    {K L : OrderedDisk V m} {E F : OrderedDisk V (m+1)}
    (h : InteriorData K E) (h' : InteriorData L F) (he : OrderedDisk.Rel K L) :
    OrderedDisk.Rel E F := by
  obtain ⟨p,hK,hO⟩ := he
  have hh := h.relabel p
  rw [OrderedDisk.rel_extensional p hK hO] at hh
  have heq := hh.piece_eq h'
  rw [← heq]
  exact E.relabel_rel p

theorem interiorData_from_piece {m : ℕ} (E : OrderedDisk V (m+1))
    (hn : ({E.order 0,E.order 2}:Finset V)∉E.disk) :
    ∃ K : OrderedDisk V m, InteriorData K E := by
  obtain ⟨K,hK,hO,hKorder,hI,hc⟩ := interior_ordered_fill E hn
  have hx : E.order 0=K.order 0 := by rw [hO,earOrder_zero]
  have hy : E.order 2=K.order 1 := by rw [hO,earOrder_two]
  refine ⟨K,⟨?_,hO,hKorder,hn,hI,hc⟩⟩
  rwa [← hx,← hy]

#print axioms InteriorData.parent_rel
#print axioms InteriorData.piece_rel
end RandomThresholds.PlanarEnumeration
