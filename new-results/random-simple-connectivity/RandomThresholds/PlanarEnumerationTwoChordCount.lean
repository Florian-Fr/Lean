import RandomThresholds.PlanarEnumerationTwoChordData
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem disk_triangle_intersect_of_missing_vertex
    {D : PC V} {x y z : V} (h : ({x,z} : Finset V)∈D) (hn : ({y} : Finset V)∉D) :
    D⊓simplex {x,y,z}=simplex {x,z} := by
  apply SetLike.ext
  intro f
  rw [mem_inf,mem_simplex,mem_simplex]
  constructor
  · rintro ⟨hf,hne,hsub⟩
    refine ⟨hne,?_⟩
    intro u hu
    have hh := hsub hu
    simp only [mem_insert,mem_singleton] at hh ⊢
    rcases hh with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hn ((D.isRelLowerSet_faces hf).2 (singleton_subset_iff.mpr hu) (by simp)))
    · exact Or.inr rfl
  · rintro ⟨hne,hsub⟩
    exact ⟨(D.isRelLowerSet_faces h).2 hsub hne,hne,hsub.trans (by simp [insert_subset])⟩

omit [Finite V] in theorem twoChordData_from_compatible {l r : ℕ}
    (P : OrderedDisk V l) (Q : OrderedDisk V r)
    (hz : P.order 1=Q.order 0) (hI : P.disk⊓Q.disk=simplex {P.order 1}) :
    ∃ K : OrderedDisk V (l+r+2), TwoChordData K P Q := by
  obtain ⟨K,hK,hO,hP,hQ,hroot⟩ := parent_disk_exists P Q hz hI
  have hx : K.order 0=P.order 0 := by rw [hO,parentOrder_zero]
  have hy : K.order 1=Q.order 1 := by rw [hO,parentOrder_one]
  have hzc : K.order (cycleIndex (l+r+2) (r+3))=P.order 1 := by rw [hO,parentOrder_third]
  have hyN : ({Q.order 1}:Finset V)∉P.disk := by
    intro hm
    have hh : ({Q.order 1}:Finset V)∈P.disk⊓Q.disk :=
      mem_inf.mpr ⟨hm,orderedDisk_order_vertex Q 1⟩
    rw [hI,mem_simplex] at hh
    have he := mem_singleton.mp (singleton_subset_iff.mp hh.2)
    exact TopComb.TriangulatedSurfaces.fin_ne_add_one (0:Fin (r+3)) (Q.injective (he.trans hz)).symm
  have hxN : ({P.order 0}:Finset V)∉Q.disk := by
    intro hm
    have hh : ({P.order 0}:Finset V)∈P.disk⊓Q.disk :=
      mem_inf.mpr ⟨orderedDisk_order_vertex P 0,hm⟩
    rw [hI,mem_simplex] at hh
    exact TopComb.TriangulatedSurfaces.fin_ne_add_one (0:Fin (l+3))
      (P.injective (mem_singleton.mp (singleton_subset_iff.mp hh.2)))
  have hA : ({P.order 0,P.order 1}:Finset V)∈P.disk := (isRidge_iff.mp (orderedDisk_boundary_edge P 0).1).1
  have hB : ({Q.order 1,P.order 1}:Finset V)∈Q.disk := by
    rw [hz,pair_comm]
    exact (isRidge_iff.mp (orderedDisk_boundary_edge Q 0).1).1
  refine ⟨K,⟨?_,?_,?_,?_,hP,hQ⟩⟩
  · rw [hx,hy,hzc,← hK]
  · rwa [hzc]
  · rw [hx,hy,hzc]
    exact disk_triangle_intersect_of_missing_vertex hA hyN
  · rw [hx,hy,hzc,Finset.insert_comm]
    exact disk_triangle_intersect_of_missing_vertex hB hxN

theorem twoChordData_from_arbitrary {l r : ℕ}
    (P : OrderedDisk V l) (Q : OrderedDisk V r)
    (hsize : P.disk.vertices.ncard+Q.disk.vertices.ncard ≤ Nat.card V+1) :
    ∃ (K : OrderedDisk V (l+r+2)) (R : OrderedDisk V r),
      OrderedDisk.Rel Q R ∧ TwoChordData K P R := by
  obtain ⟨p,hp,hI⟩ := relocate_disk_singleton (orderedDisk_order_vertex P 1)
    (orderedDisk_order_vertex Q 0) hsize
  let R := Q.relabel p
  have hz : P.order 1=R.order 0 := hp.symm
  obtain ⟨K,hh⟩ := twoChordData_from_compatible P R hz hI
  exact ⟨K,R,Q.relabel_rel p,hh⟩

noncomputable def diskShape {m : ℕ} (P : OrderedDisk V m) : RootedDiskClass V m :=
  Quotient.mk _ P

def TwoChordParentClass (V : Type) [LinearOrder V] (l r n : ℕ) :=
  {q : RootedDiskClass V (l+r+2) // ∃ (K : OrderedDisk V (l+r+2)) (P : OrderedDisk V l) (Q : OrderedDisk V r),
    q=diskShape K ∧ TwoChordData K P Q ∧ P.interiorCount+Q.interiorCount=n}

def TwoChordPairClass (V : Type) [LinearOrder V] (l r n : ℕ) :=
  {q : RootedDiskClass V l × RootedDiskClass V r //
    diskClassInterior q.1+diskClassInterior q.2=n}

def TwoChordCorresponds {l r n : ℕ}
    (parent : TwoChordParentClass V l r n) (pair : TwoChordPairClass V l r n) : Prop :=
  ∃ (K : OrderedDisk V (l+r+2)) (P : OrderedDisk V l) (Q : OrderedDisk V r),
    parent.val=diskShape K ∧ pair.val.1=diskShape P ∧ pair.val.2=diskShape Q ∧
    TwoChordData K P Q

instance finiteTwoChordParentClass (l r n : ℕ) : Finite (TwoChordParentClass V l r n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V (l+r+2) // ∃ (K : OrderedDisk V (l+r+2)) (P : OrderedDisk V l) (Q : OrderedDisk V r),
    q=diskShape K ∧ TwoChordData K P Q ∧ P.interiorCount+Q.interiorCount=n})

instance finiteTwoChordPairClass (l r n : ℕ) : Finite (TwoChordPairClass V l r n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V l × RootedDiskClass V r //
    diskClassInterior q.1+diskClassInterior q.2=n})

theorem pair_has_parent {l r n : ℕ} (hsize : n+l+r+5 ≤ Nat.card V)
    (pair : TwoChordPairClass V l r n) : ∃ parent, TwoChordCorresponds parent pair := by
  let P := pair.val.1.out
  let Q := pair.val.2.out
  have hp : diskShape P=pair.val.1 := Quotient.out_eq _
  have hq : diskShape Q=pair.val.2 := Quotient.out_eq _
  have hsum := pair.property
  change diskClassInterior pair.val.1+diskClassInterior pair.val.2=n at hsum
  rw [← hp,← hq] at hsum
  change P.interiorCount+Q.interiorCount=n at hsum
  have hP := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P.disk 2))
  have hQ := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le Q.disk 2))
  rw [orderedDisk_boundary_card P] at hP
  rw [orderedDisk_boundary_card Q] at hQ
  have hcap : P.disk.vertices.ncard+Q.disk.vertices.ncard ≤ Nat.card V+1 := by
    unfold OrderedDisk.interiorCount at hsum
    omega
  obtain ⟨K,R,hR,hd⟩ := twoChordData_from_arbitrary P Q hcap
  have hcount := disk_chart_count_eq hR
  have hqR : diskShape R=pair.val.2 := (Quotient.sound hR).symm.trans hq
  let parent : TwoChordParentClass V l r n := ⟨diskShape K,⟨K,P,R,rfl,hd,by rw [← hcount]; exact hsum⟩⟩
  exact ⟨parent,K,P,R,rfl,hp.symm,hqR.symm,hd⟩

omit [Finite V] in theorem parent_has_pair {l r n : ℕ} (parent : TwoChordParentClass V l r n) :
    ∃ pair, TwoChordCorresponds parent pair := by
  obtain ⟨K,P,Q,hK,hd,hcount⟩ := parent.property
  exact ⟨⟨(diskShape P,diskShape Q),hcount⟩,K,P,Q,hK,rfl,rfl,hd⟩

theorem corresponds_parent_unique {l r n : ℕ}
    {A B : TwoChordParentClass V l r n} {pair : TwoChordPairClass V l r n}
    (ha : TwoChordCorresponds A pair) (hb : TwoChordCorresponds B pair) : A=B := by
  obtain ⟨K,P,Q,hK,hP,hQ,hd⟩ := ha
  obtain ⟨L,R,S,hL,hR,hS,hd'⟩ := hb
  apply Subtype.ext
  rw [hK,hL]
  exact Quotient.sound (hd.parent_rel hd' (Quotient.exact (hP.symm.trans hR))
    (Quotient.exact (hQ.symm.trans hS)))

omit [Finite V] in theorem corresponds_pair_unique {l r n : ℕ}
    {parent : TwoChordParentClass V l r n} {A B : TwoChordPairClass V l r n}
    (ha : TwoChordCorresponds parent A) (hb : TwoChordCorresponds parent B) : A=B := by
  obtain ⟨K,P,Q,hK,hP,hQ,hd⟩ := ha
  obtain ⟨L,R,S,hL,hR,hS,hd'⟩ := hb
  have hh := hd.pieces_rel hd' (Quotient.exact (hK.symm.trans hL))
  apply Subtype.ext
  apply Prod.ext
  · rw [hP,hR]; exact Quotient.sound hh.1
  · rw [hQ,hS]; exact Quotient.sound hh.2

/-- Genuine finite quotient bijection for the nondegenerate two-chord
Tutte branch, for any ambient finite universe with enough labels. -/
noncomputable def twoChordEquiv {l r n : ℕ} (hsize : n+l+r+5 ≤ Nat.card V) :
    TwoChordPairClass V l r n ≃ TwoChordParentClass V l r n :=
  Equiv.ofBijective (fun q => Classical.choose (pair_has_parent hsize q)) (by
    constructor
    · intro a b he
      change Classical.choose (pair_has_parent hsize a)=Classical.choose (pair_has_parent hsize b) at he
      have hb := Classical.choose_spec (pair_has_parent hsize b)
      rw [← he] at hb
      exact corresponds_pair_unique (Classical.choose_spec (pair_has_parent hsize a)) hb
    · intro p
      obtain ⟨q,hq⟩ := parent_has_pair p
      exact ⟨q,corresponds_parent_unique (Classical.choose_spec (pair_has_parent hsize q)) hq⟩)

theorem twoChord_card {l r n : ℕ} (hsize : n+l+r+5 ≤ Nat.card V) :
    Nat.card (TwoChordParentClass V l r n)=Nat.card (TwoChordPairClass V l r n) :=
  Nat.card_congr (twoChordEquiv hsize).symm

#print axioms twoChordEquiv
#print axioms twoChord_card
end RandomThresholds.PlanarEnumeration
