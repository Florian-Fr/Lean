import RandomThresholds.PlanarEnumerationEarRemoveOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

structure EarData {m : ℕ} (K : OrderedDisk V (m+1)) (P : OrderedDisk V m) : Prop where
  union : K.disk=P.disk⊔simplex {K.order 0,K.order 1,K.order 2}
  order : K.order=earOrder P.order (K.order 1)
  baseOrder : P.order=arcOrder K.order 2 (m+1+3)
  absentTip : K.order 1∉P.disk.vertices
  count : K.interiorCount=P.interiorCount

omit [Finite V] [LinearOrder V] in theorem earOrder_map {m : ℕ}
    (p : Equiv.Perm V) (c : Fin (m+3)→V) (y : V) :
    earOrder (p∘c) (p y)=p∘earOrder c y := by
  funext i
  simp only [Function.comp_apply,earOrder]
  split_ifs <;> rfl

omit [Finite V] in theorem EarData.relabel {m : ℕ} {K : OrderedDisk V (m+1)} {P : OrderedDisk V m}
    (h : EarData K P) (p : Equiv.Perm V) : EarData (K.relabel p) (P.relabel p) := by
  constructor
  · have hh := congrArg (fun A : PC V => A.map p) h.union
    rw [complex_map_sup,map_simplex,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at hh
    exact hh
  · change p∘K.order=earOrder (p∘P.order) (p (K.order 1))
    rw [earOrder_map]
    exact congrArg (fun c : Fin (m+1+3)→V => p∘c) h.order
  · change p∘P.order=arcOrder (p∘K.order) 2 (m+1+3)
    rw [h.baseOrder,arcOrder_map]
  · change p (K.order 1)∉(P.disk.map p).vertices
    rw [vertices_map_perm]
    rintro ⟨v,hv,he⟩
    exact h.absentTip (p.injective he ▸ hv)
  · rw [← disk_chart_count_eq (K.relabel_rel p),← disk_chart_count_eq (P.relabel_rel p)]
    exact h.count

omit [Finite V] in theorem EarData.peeled {m : ℕ} {K : OrderedDisk V (m+1)} {P : OrderedDisk V m}
    (h : EarData K P) :
    P.disk=sdiffFacets K.disk (simplex {K.order 0,K.order 1,K.order 2}) 2 := by
  have hx : K.order 0=P.order 0 := by rw [h.order]; exact earOrder_zero _ _
  have hz : K.order 2=P.order 1 := by rw [h.order]; exact earOrder_two _ _
  have hroot : P.disk.IsBoundaryRidge 2 {K.order 0,K.order 2} := by
    rw [hx,hz]
    exact orderedDisk_boundary_edge P 0
  have hi := disk_triangle_intersect_of_missing_vertex (isRidge_iff.mp hroot.1).1 h.absentTip
  rw [h.union]
  symm
  apply eraseFacets_sup_left_of_inf_le_pseudomanifoldBoundary (by decide) P.isBall.isPure
  rw [hi]
  have hxy : K.order 0≠K.order 1 := by
    intro he
    apply h.absentTip
    have hm := orderedDisk_order_vertex P 0
    rw [← hx,he] at hm
    exact hm
  have hyz : K.order 1≠K.order 2 := by
    intro he
    apply h.absentTip
    have hm := orderedDisk_order_vertex P 1
    rw [← hz,← he] at hm
    exact hm
  have hxz : K.order 0≠K.order 2 := by
    rw [hx,hz]
    exact fun he => TopComb.TriangulatedSurfaces.fin_ne_add_one (0:Fin (m+3)) (P.injective he)
  exact simplex_boundary_of_proper_edge (triangle_two_edge_boundary hxy hxz hyz).1

omit [Finite V] in theorem EarData.piece_eq {m : ℕ}
    {K : OrderedDisk V (m+1)} {P Q : OrderedDisk V m}
    (h : EarData K P) (h' : EarData K Q) : P=Q := by
  apply orderedDisk_data_injective
  unfold OrderedDisk.data
  rw [h.peeled,h'.peeled,h.baseOrder,h'.baseOrder]

omit [Finite V] in theorem EarData.piece_rel {m : ℕ} {K L : OrderedDisk V (m+1)}
    {P Q : OrderedDisk V m} (h : EarData K P) (h' : EarData L Q)
    (he : OrderedDisk.Rel K L) : OrderedDisk.Rel P Q := by
  obtain ⟨p,hK,hO⟩ := he
  have hh := h.relabel p
  rw [OrderedDisk.rel_extensional p hK hO] at hh
  have heq := hh.piece_eq h'
  rw [← heq]
  exact P.relabel_rel p

omit [Finite V] in theorem EarData.parent_rel {m : ℕ} {K L : OrderedDisk V (m+1)}
    {P Q : OrderedDisk V m} (h : EarData K P) (h' : EarData L Q)
    (he : OrderedDisk.Rel P Q) : OrderedDisk.Rel K L := by
  classical
  obtain ⟨p,hP,hO⟩ := he
  let u := K.order 1
  let v := L.order 1
  let g := p.trans (Equiv.swap (p u) v)
  have hvN : v∉Q.disk.vertices := h'.absentTip
  have huN : p u∉Q.disk.vertices := by
    have hh := congrArg PreAbstractSimplicialComplex.vertices hP
    rw [vertices_map_perm] at hh
    rw [←hh]
    rintro ⟨w,hw,he⟩
    apply h.absentTip
    change u∈P.disk.vertices
    exact p.injective he ▸ hw
  have hgp : ∀ w∈P.disk.vertices,g w=p w := by
    intro w hw
    have hpw : p w∈Q.disk.vertices := by
      rw [← hP,vertices_map_perm]
      exact ⟨w,hw,rfl⟩
    change Equiv.swap (p u) v (p w)=p w
    exact Equiv.swap_apply_of_ne_of_ne (fun h => huN (h ▸ hpw)) (fun h => hvN (h ▸ hpw))
  have hgu : g u=v := by simp [g]
  have hPg : P.disk.map g=Q.disk := by rw [map_eq_on_disk_vertices P.disk g p hgp,hP]
  have hgO : ∀ i,g (P.order i)=Q.order i := fun i =>
    (hgp _ (orderedDisk_order_vertex P i)).trans (hO i)
  have horder : ∀ i,g (K.order i)=L.order i := by
    intro i
    rw [show K.order=earOrder P.order u from h.order,show L.order=earOrder Q.order v from h'.order]
    rw [show g (earOrder P.order u i)=(g∘earOrder P.order u) i from rfl,← earOrder_map,
      show g∘P.order=Q.order from funext hgO,hgu]
  refine ⟨g,?_,horder⟩
  rw [h.union,complex_map_sup,hPg,map_simplex]
  simp only [Finset.image_insert,Finset.image_singleton,horder]
  exact h'.union.symm

theorem earData_from_piece {m : ℕ} (P : OrderedDisk V m) (hsize : P.disk.vertices.ncard < Nat.card V) :
    ∃ K : OrderedDisk V (m+1), EarData K P := by
  have hc : (P.disk.verticesᶜ).ncard > 0 := by rw [Set.ncard_compl]; omega
  have hn : (P.disk.verticesᶜ).Nonempty := by
    by_contra! h
    rw [h,Set.ncard_empty] at hc
    omega
  obtain ⟨y,hy⟩ := hn
  obtain ⟨K,hK,hO,hP,hcount⟩ := ear_ordered_graft P y hy
  have hx : K.order 0=P.order 0 := by rw [hO,earOrder_zero]
  have hy' : K.order 1=y := by rw [hO,earOrder_one]
  have hz : K.order 2=P.order 1 := by rw [hO,earOrder_two]
  exact ⟨K,⟨by rw [hx,hy',hz,hK],by rw [hy',hO],hP,hy'.symm ▸ hy,hcount⟩⟩

#print axioms EarData.parent_rel
#print axioms EarData.piece_rel
#print axioms earData_from_piece
end RandomThresholds.PlanarEnumeration
