import RandomThresholds.PlanarEnumerationTriangleChordData
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

theorem triangleChordData_from_arbitrary {m : ℕ}
    (P : OrderedDisk V 0) (Q : OrderedDisk V m)
    (hsize : P.disk.vertices.ncard+Q.disk.vertices.ncard ≤ Nat.card V+1) :
    ∃ (K : OrderedDisk V (m+1)) (R : OrderedDisk V m),
      OrderedDisk.Rel Q R ∧ TriangleChordData K P R := by
  have hx : P.order 0≠P.order 1 := fun h => TopComb.TriangulatedSurfaces.fin_ne_add_one (0:Fin 3) (P.injective h)
  have hy : Q.order 0≠Q.order 1 := fun h => TopComb.TriangulatedSurfaces.fin_ne_add_one (0:Fin (m+3)) (Q.injective h)
  obtain ⟨p,hp,hp',hI⟩ := relocate_disk_pair hx hy
    (isRidge_iff.mp (orderedDisk_boundary_edge P 0).1).1
    (isRidge_iff.mp (orderedDisk_boundary_edge Q 0).1).1 hsize
  let R := Q.relabel p
  have h0 : P.order 0=R.order 0 := hp.symm
  have h1 : P.order 1=R.order 1 := hp'.symm
  have hI' : P.disk⊓R.disk=simplex {R.order 0,R.order 1} := by rw [← h0,← h1]; exact hI
  obtain ⟨K,hK,hO,hcount⟩ := triangle_chord_ordered_graft P R h0 h1 hI'
  have hk0 : K.order 0=R.order 0 := by rw [hO,earOrder_zero]
  have hk1 : K.order 1=P.order 2 := by rw [hO,earOrder_one]
  have hk2 : K.order 2=R.order 1 := by rw [hO,earOrder_two]
  exact ⟨K,R,Q.relabel_rel p,⟨hK.symm,by rw [hk0,hk2]; exact hI',h0.trans hk0.symm,
    h1.trans hk2.symm,hk1.symm,by rw [hO,earOrder_arc],hcount⟩⟩

def TriangleChordClass (V : Type) [LinearOrder V] (m n : ℕ) :=
  {q : RootedDiskClass V (m+1) // ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V 0) (Q : OrderedDisk V m),
    q=diskShape K ∧ TriangleChordData K P Q ∧ P.interiorCount+Q.interiorCount=n}

def TriangleChordCorresponds {m n : ℕ}
    (parent : TriangleChordClass V m n) (pair : TwoChordPairClass V 0 m n) : Prop :=
  ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V 0) (Q : OrderedDisk V m),
    parent.val=diskShape K ∧ pair.val.1=diskShape P ∧ pair.val.2=diskShape Q ∧
    TriangleChordData K P Q

instance finiteTriangleChordClass (m n : ℕ) : Finite (TriangleChordClass V m n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V (m+1) // ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V 0) (Q : OrderedDisk V m),
    q=diskShape K ∧ TriangleChordData K P Q ∧ P.interiorCount+Q.interiorCount=n})

theorem triangleChord_pair_has_parent {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V)
    (pair : TwoChordPairClass V 0 m n) : ∃ parent, TriangleChordCorresponds parent pair := by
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
  obtain ⟨K,R,hR,hd⟩ := triangleChordData_from_arbitrary P Q hcap
  have hcount := disk_chart_count_eq hR
  have hqR : diskShape R=pair.val.2 := (Quotient.sound hR).symm.trans hq
  let parent : TriangleChordClass V m n := ⟨diskShape K,⟨K,P,R,rfl,hd,by rw [← hcount]; exact hsum⟩⟩
  exact ⟨parent,K,P,R,rfl,hp.symm,hqR.symm,hd⟩

omit [Finite V] in theorem triangleChord_parent_has_pair {m n : ℕ} (parent : TriangleChordClass V m n) :
    ∃ pair, TriangleChordCorresponds parent pair := by
  obtain ⟨K,P,Q,hK,hd,hcount⟩ := parent.property
  exact ⟨⟨(diskShape P,diskShape Q),hcount⟩,K,P,Q,hK,rfl,rfl,hd⟩

theorem triangleChord_parent_unique {m n : ℕ}
    {A B : TriangleChordClass V m n} {pair : TwoChordPairClass V 0 m n}
    (ha : TriangleChordCorresponds A pair) (hb : TriangleChordCorresponds B pair) : A=B := by
  obtain ⟨K,P,Q,hK,hP,hQ,hd⟩ := ha
  obtain ⟨L,R,S,hL,hR,hS,hd'⟩ := hb
  apply Subtype.ext
  rw [hK,hL]
  exact Quotient.sound (hd.parent_rel hd' (Quotient.exact (hP.symm.trans hR))
    (Quotient.exact (hQ.symm.trans hS)))

theorem triangleChord_pair_unique {m n : ℕ}
    {parent : TriangleChordClass V m n} {A B : TwoChordPairClass V 0 m n}
    (ha : TriangleChordCorresponds parent A) (hb : TriangleChordCorresponds parent B) : A=B := by
  obtain ⟨K,P,Q,hK,hP,hQ,hd⟩ := ha
  obtain ⟨L,R,S,hL,hR,hS,hd'⟩ := hb
  have hh := hd.pieces_rel hd' (Quotient.exact (hK.symm.trans hL))
  apply Subtype.ext
  apply Prod.ext
  · rw [hP,hR]; exact Quotient.sound hh.1
  · rw [hQ,hS]; exact Quotient.sound hh.2

noncomputable def triangleChordEquiv {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    TwoChordPairClass V 0 m n ≃ TriangleChordClass V m n :=
  Equiv.ofBijective (fun q => Classical.choose (triangleChord_pair_has_parent hsize q)) (by
    constructor
    · intro a b he
      change Classical.choose (triangleChord_pair_has_parent hsize a)=Classical.choose (triangleChord_pair_has_parent hsize b) at he
      have hb := Classical.choose_spec (triangleChord_pair_has_parent hsize b)
      rw [← he] at hb
      exact triangleChord_pair_unique (Classical.choose_spec (triangleChord_pair_has_parent hsize a)) hb
    · intro p
      obtain ⟨q,hq⟩ := triangleChord_parent_has_pair p
      exact ⟨q,triangleChord_parent_unique (Classical.choose_spec (triangleChord_pair_has_parent hsize q)) hq⟩)

theorem triangleChord_card {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    Nat.card (TriangleChordClass V m n)=Nat.card (TwoChordPairClass V 0 m n) :=
  Nat.card_congr (triangleChordEquiv hsize).symm

theorem triangleChord_recognize {m n : ℕ} (K : OrderedDisk V (m+1))
    (ha : ∃ a : V, ({a}:Finset V)∉K.disk) (hcount : K.interiorCount=n)
    (hc : ({K.order 0,K.order 2}:Finset V)∈K.disk) :
    ∃ q : TriangleChordClass V m n, q.val=diskShape K := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨P,Q,hU,hI,h0,h1,h2,hO,hs⟩ := triangle_chord_ordered_cut K ha hc
  exact ⟨⟨diskShape K,⟨K,P,Q,rfl,⟨hU,hI,h0,h1,h2,hO,hs⟩,hs.symm.trans hcount⟩⟩,rfl⟩

#print axioms triangleChord_card
#print axioms triangleChord_recognize
end RandomThresholds.PlanarEnumeration
