import RandomThresholds.PlanarEnumerationChordUnique
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

structure TriangleChordData {m : ℕ} (K : OrderedDisk V (m+1))
    (P : OrderedDisk V 0) (Q : OrderedDisk V m) : Prop where
  union : P.disk⊔Q.disk=K.disk
  meet : P.disk⊓Q.disk=simplex {K.order 0,K.order 2}
  left0 : P.order 0=K.order 0
  left1 : P.order 1=K.order 2
  left2 : P.order 2=K.order 1
  rightOrder : Q.order=arcOrder K.order 2 (m+1+3)
  count : K.interiorCount=P.interiorCount+Q.interiorCount

omit [Finite V] in theorem TriangleChordData.right0 {m : ℕ} {K : OrderedDisk V (m+1)}
    {P : OrderedDisk V 0} {Q : OrderedDisk V m} (h : TriangleChordData K P Q) :
    Q.order 0=K.order 0 := by rw [h.rightOrder,arcOrder]; simp [cycleIndex_wrap]

omit [Finite V] in theorem TriangleChordData.right1 {m : ℕ} {K : OrderedDisk V (m+1)}
    {P : OrderedDisk V 0} {Q : OrderedDisk V m} (h : TriangleChordData K P Q) :
    Q.order 1=K.order 2 := by
  rw [h.rightOrder,arcOrder]
  have he : cycleIndex (m+1) 2=2 := Fin.ext (cycleIndex_val_lt (by omega))
  simp [he]

omit [Finite V] in theorem TriangleChordData.parentOrder {m : ℕ}
    {K : OrderedDisk V (m+1)} {P : OrderedDisk V 0} {Q : OrderedDisk V m}
    (h : TriangleChordData K P Q) : K.order=earOrder Q.order (P.order 2) := by
  rw [h.rightOrder,h.left2,earOrder_remove_inverse]

omit [Finite V] in theorem TriangleChordData.relabel {m : ℕ}
    {K : OrderedDisk V (m+1)} {P : OrderedDisk V 0} {Q : OrderedDisk V m}
    (h : TriangleChordData K P Q) (p : Equiv.Perm V) :
    TriangleChordData (K.relabel p) (P.relabel p) (Q.relabel p) := by
  constructor
  · have hh := congrArg (fun C : PC V => C.map p) h.union
    rw [complex_map_sup] at hh
    exact hh
  · have hh := congrArg (fun C : PC V => C.map p) h.meet
    rw [complex_map_inf,map_simplex,Finset.image_insert,Finset.image_singleton] at hh
    exact hh
  · exact congrArg p h.left0
  · exact congrArg p h.left1
  · exact congrArg p h.left2
  · change p∘Q.order=arcOrder (p∘K.order) 2 (m+1+3)
    rw [h.rightOrder,arcOrder_map]
  · rw [← disk_chart_count_eq (K.relabel_rel p),← disk_chart_count_eq (P.relabel_rel p),← disk_chart_count_eq (Q.relabel_rel p)]
    exact h.count

theorem TriangleChordData.parent_rel {m : ℕ} {K L : OrderedDisk V (m+1)}
    {P R : OrderedDisk V 0} {Q S : OrderedDisk V m}
    (h : TriangleChordData K P Q) (h' : TriangleChordData L R S)
    (he : OrderedDisk.Rel P R) (hg : OrderedDisk.Rel Q S) :
    OrderedDisk.Rel K L := by
  obtain ⟨e,he,hEO⟩ := he
  obtain ⟨g,hg,hGO⟩ := hg
  have hex : e (K.order 0)=L.order 0 := by rw [← h.left0,hEO,h'.left0]
  have hez : e (K.order 2)=L.order 2 := by rw [← h.left1,hEO,h'.left1]
  have hgx : g (K.order 0)=L.order 0 := by rw [← h.right0,hGO,h'.right0]
  have hgz : g (K.order 2)=L.order 2 := by rw [← h.right1,hGO,h'.right1]
  obtain ⟨p,hPA,hQB,hp,hq⟩ := merge_disk_pair_charts h.meet h'.meet e g he hg hex hez hgx hgz
  refine ⟨p,?_,?_⟩
  · rw [← h.union,complex_map_sup,hPA,hQB,h'.union]
  · intro i
    rw [h.parentOrder,h'.parentOrder]
    unfold earOrder
    split_ifs
    · rw [hq _ (orderedDisk_order_vertex Q 0),hGO]
    · rw [hp _ (orderedDisk_order_vertex P 2),hEO]
    · rw [hq _ (orderedDisk_order_vertex Q _),hGO]

theorem TriangleChordData.pieces_unique {m : ℕ} {K : OrderedDisk V (m+1)}
    {P R : OrderedDisk V 0} {Q S : OrderedDisk V m}
    (h : TriangleChordData K P Q) (h' : TriangleChordData K R S) : P=R ∧ Q=S := by
  have hxz : K.order 0≠K.order 2 := by
    intro he
    have hh := congrArg Fin.val (K.injective he)
    simp [Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at hh
  have hy : K.order 1∉({K.order 0,K.order 2}:Finset V) := by
    intro hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with hm|hm
    · have hh := congrArg Fin.val (K.injective hm)
      simp at hh
    · have hh := congrArg Fin.val (K.injective hm)
      simp [Nat.mod_eq_of_lt (by omega : 2<m+1+3)] at hh
  have hc := chord_cut_unique P.isBall Q.isBall R.isBall S.isBall K.isBall (card_pair hxz) h.union h'.union h.meet h'.meet
    hy (h.left2 ▸ orderedDisk_order_vertex P 2) (h'.left2 ▸ orderedDisk_order_vertex R 2)
  constructor
  · apply orderedDisk_data_injective
    apply Prod.ext
    · change P.disk.faces=R.disk.faces
      rw [hc.1]
    · change P.order=R.order
      funext i
      fin_cases i
      · exact h.left0.trans h'.left0.symm
      · exact h.left1.trans h'.left1.symm
      · exact h.left2.trans h'.left2.symm
  · apply orderedDisk_data_injective
    unfold OrderedDisk.data
    rw [hc.2,h.rightOrder,h'.rightOrder]

theorem TriangleChordData.pieces_rel {m : ℕ} {K L : OrderedDisk V (m+1)}
    {P R : OrderedDisk V 0} {Q S : OrderedDisk V m}
    (h : TriangleChordData K P Q) (h' : TriangleChordData L R S)
    (he : OrderedDisk.Rel K L) : OrderedDisk.Rel P R ∧ OrderedDisk.Rel Q S := by
  obtain ⟨p,hK,hO⟩ := he
  have hh := h.relabel p
  rw [OrderedDisk.rel_extensional p hK hO] at hh
  have hu := hh.pieces_unique h'
  exact ⟨⟨p,by rw [← hu.1]; rfl,fun i => by rw [← hu.1]; rfl⟩,
    ⟨p,by rw [← hu.2]; rfl,fun i => by rw [← hu.2]; rfl⟩⟩

#print axioms TriangleChordData.parent_rel
#print axioms TriangleChordData.pieces_rel
end RandomThresholds.PlanarEnumeration
