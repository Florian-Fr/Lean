import RandomThresholds.PlanarEnumerationParentDisk
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

structure TwoChordData {l r : ℕ} (K : OrderedDisk V (l+r+2))
    (P : OrderedDisk V l) (Q : OrderedDisk V r) : Prop where
  union : P.disk⊔Q.disk⊔simplex {K.order 0,K.order 1,K.order (cycleIndex (l+r+2) (r+3))}=K.disk
  meet : P.disk⊓Q.disk=simplex {K.order (cycleIndex (l+r+2) (r+3))}
  meetLeft : P.disk⊓simplex {K.order 0,K.order 1,K.order (cycleIndex (l+r+2) (r+3))}=
    simplex {K.order 0,K.order (cycleIndex (l+r+2) (r+3))}
  meetRight : Q.disk⊓simplex {K.order 0,K.order 1,K.order (cycleIndex (l+r+2) (r+3))}=
    simplex {K.order 1,K.order (cycleIndex (l+r+2) (r+3))}
  leftOrder : P.order=arcOrder K.order (r+3) (l+r+2+3)
  rightOrder : Q.order=arcOrder K.order 1 (r+3)

omit [Finite V] in theorem complex_map_inf (A B : PC V) (p : Equiv.Perm V) :
    (A⊓B).map p = A.map p⊓B.map p := by
  apply SetLike.ext
  intro f
  rw [mem_map_iff,mem_inf,mem_map_iff,mem_map_iff]
  constructor
  · rintro ⟨s,hm,he⟩
    obtain ⟨ha,hb⟩ := mem_inf.mp hm
    exact ⟨⟨s,ha,he⟩,s,hb,he⟩
  · rintro ⟨⟨s,ha,he⟩,t,hb,hf⟩
    have h : s=t := Finset.image_injective p.injective (he.trans hf.symm)
    subst t
    exact ⟨s,mem_inf.mpr ⟨ha,hb⟩,he⟩

omit [Finite V] [LinearOrder V] in theorem arcOrder_map {m l s t : ℕ}
    (p : Equiv.Perm V) (c : Fin (m+3)→V) :
    arcOrder (p:=l) (p∘c) s t = p∘arcOrder c s t := by
  funext i
  simp only [Function.comp_apply,arcOrder]
  split_ifs <;> rfl

omit [Finite V] in theorem TwoChordData.relabel {l r : ℕ} {K : OrderedDisk V (l+r+2)}
    {P : OrderedDisk V l} {Q : OrderedDisk V r} (h : TwoChordData K P Q) (p : Equiv.Perm V) :
    TwoChordData (K.relabel p) (P.relabel p) (Q.relabel p) := by
  constructor
  · have hh := congrArg (fun C : PC V => C.map p) h.union
    rw [complex_map_sup,complex_map_sup,map_simplex,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at hh
    exact hh
  · have hh := congrArg (fun C : PC V => C.map p) h.meet
    rw [complex_map_inf,map_simplex,Finset.image_singleton] at hh
    exact hh
  · have hh := congrArg (fun C : PC V => C.map p) h.meetLeft
    simp only [complex_map_inf,map_simplex,Finset.image_insert,Finset.image_singleton] at hh
    exact hh
  · have hh := congrArg (fun C : PC V => C.map p) h.meetRight
    simp only [complex_map_inf,map_simplex,Finset.image_insert,Finset.image_singleton] at hh
    exact hh
  · change p∘P.order=arcOrder (p∘K.order) (r+3) (l+r+2+3)
    rw [h.leftOrder,arcOrder_map]
  · change p∘Q.order=arcOrder (p∘K.order) 1 (r+3)
    rw [h.rightOrder,arcOrder_map]

theorem TwoChordData.parent_rel {l r : ℕ} {K L : OrderedDisk V (l+r+2)}
    {P R : OrderedDisk V l} {Q S : OrderedDisk V r}
    (h : TwoChordData K P Q) (h' : TwoChordData L R S)
    (he : OrderedDisk.Rel P R) (hg : OrderedDisk.Rel Q S) :
    OrderedDisk.Rel K L := by
  exact root_split_chart_injective K L (r+3) (by omega) (by omega) (by omega) rfl
    P R Q S h.union h'.union h.meet h'.meet h.leftOrder h'.leftOrder h.rightOrder h'.rightOrder he hg

omit [Finite V] in theorem TwoChordData.pieces_unique {l r : ℕ} {K : OrderedDisk V (l+r+2)}
    {P R : OrderedDisk V l} {Q S : OrderedDisk V r}
    (h : TwoChordData K P Q) (h' : TwoChordData K R S) :
    P=R ∧ Q=S := by
  have hxy : K.order 0≠K.order 1 := fun he =>
    TopComb.TriangulatedSurfaces.fin_ne_add_one (0:Fin (l+r+2+3)) (K.injective he)
  have hxz : K.order 0≠K.order (cycleIndex (l+r+2) (r+3)) := by
    intro he
    have hh := congrArg Fin.val (K.injective he)
    rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
    simp at hh
  have hyz : K.order 1≠K.order (cycleIndex (l+r+2) (r+3)) := by
    intro he
    have hh := congrArg Fin.val (K.injective he)
    rw [cycleIndex_val_lt (by omega : r+3 < l+r+2+3)] at hh
    simp at hh
  have hu := root_split_unique hxy hxz hyz P.isBall Q.isBall R.isBall S.isBall
    h.union h'.union h.meet h'.meet h.meetLeft h.meetRight h'.meetLeft h'.meetRight
  constructor
  · apply orderedDisk_data_injective
    unfold OrderedDisk.data
    rw [hu.1,h.leftOrder,h'.leftOrder]
  · apply orderedDisk_data_injective
    unfold OrderedDisk.data
    rw [hu.2,h.rightOrder,h'.rightOrder]

omit [Finite V] in theorem OrderedDisk.rel_extensional {m : ℕ} {K L : OrderedDisk V m}
    (e : Equiv.Perm V) (hK : K.disk.map e=L.disk) (hO : ∀ i,e (K.order i)=L.order i) :
    K.relabel e=L := by
  apply orderedDisk_data_injective
  change ((K.disk.map e).faces,e∘K.order)=(L.disk.faces,L.order)
  rw [hK]
  exact Prod.ext rfl (funext hO)

omit [Finite V] in
/-- If the whole rooted disk shape agrees, its two rooted pieces agree
as quotient shapes (a converse to chart injection). -/
theorem TwoChordData.pieces_rel {l r : ℕ} {K L : OrderedDisk V (l+r+2)}
    {P R : OrderedDisk V l} {Q S : OrderedDisk V r}
    (h : TwoChordData K P Q) (h' : TwoChordData L R S)
    (he : OrderedDisk.Rel K L) :
    OrderedDisk.Rel P R ∧ OrderedDisk.Rel Q S := by
  obtain ⟨p,hK,hO⟩ := he
  have hh := h.relabel p
  rw [OrderedDisk.rel_extensional p hK hO] at hh
  have hu := hh.pieces_unique h'
  exact ⟨⟨p,by rw [← hu.1]; rfl,fun i => by rw [← hu.1]; rfl⟩,
    ⟨p,by rw [← hu.2]; rfl,fun i => by rw [← hu.2]; rfl⟩⟩

#print axioms TwoChordData.parent_rel
#print axioms TwoChordData.pieces_rel
end RandomThresholds.PlanarEnumeration
