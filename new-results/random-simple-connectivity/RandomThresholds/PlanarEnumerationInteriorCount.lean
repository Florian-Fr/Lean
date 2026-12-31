import RandomThresholds.PlanarEnumerationInteriorData
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def MissingChordClass (V : Type) [LinearOrder V] (m n : ℕ) :=
  {q : RootedDiskClass V (m+1) // ∃ E : OrderedDisk V (m+1),
    q=diskShape E ∧ E.interiorCount=n ∧ ({E.order 0,E.order 2}:Finset V)∉E.disk}

def InteriorParentClass (V : Type) [LinearOrder V] (m n : ℕ) :=
  {q : RootedDiskClass V m // ∃ (K : OrderedDisk V m) (E : OrderedDisk V (m+1)),
    q=diskShape K ∧ InteriorData K E ∧ E.interiorCount=n}

instance finiteMissingChordClass (m n : ℕ) : Finite (MissingChordClass V m n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V (m+1) // ∃ E : OrderedDisk V (m+1),
    q=diskShape E ∧ E.interiorCount=n ∧ ({E.order 0,E.order 2}:Finset V)∉E.disk})

instance finiteInteriorParentClass (m n : ℕ) : Finite (InteriorParentClass V m n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V m // ∃ (K : OrderedDisk V m) (E : OrderedDisk V (m+1)),
    q=diskShape K ∧ InteriorData K E ∧ E.interiorCount=n})

def InteriorCorresponds {m n : ℕ} (parent : InteriorParentClass V m n) (piece : MissingChordClass V m n) : Prop :=
  ∃ (K : OrderedDisk V m) (E : OrderedDisk V (m+1)),
    parent.val=diskShape K ∧ piece.val=diskShape E ∧ InteriorData K E

theorem interior_piece_has_parent {m n : ℕ} (piece : MissingChordClass V m n) :
    ∃ parent, InteriorCorresponds parent piece := by
  obtain ⟨E,hE,hcount,hn⟩ := piece.property
  obtain ⟨K,hd⟩ := interiorData_from_piece E hn
  exact ⟨⟨diskShape K,K,E,rfl,hd,hcount⟩,K,E,rfl,hE,hd⟩

omit [Finite V] in theorem interior_parent_has_piece {m n : ℕ} (parent : InteriorParentClass V m n) :
    ∃ piece, InteriorCorresponds parent piece := by
  obtain ⟨K,E,hK,hd,hcount⟩ := parent.property
  exact ⟨⟨diskShape E,E,rfl,hcount,hd.absentChord⟩,K,E,hK,rfl,hd⟩

omit [Finite V] in theorem interior_parent_unique {m n : ℕ}
    {A B : InteriorParentClass V m n} {piece : MissingChordClass V m n}
    (ha : InteriorCorresponds A piece) (hb : InteriorCorresponds B piece) : A=B := by
  obtain ⟨K,E,hK,hE,hd⟩ := ha
  obtain ⟨L,F,hL,hF,hd'⟩ := hb
  apply Subtype.ext
  rw [hK,hL]
  exact Quotient.sound (hd.parent_rel hd' (Quotient.exact (hE.symm.trans hF)))

omit [Finite V] in theorem interior_piece_unique {m n : ℕ}
    {parent : InteriorParentClass V m n} {A B : MissingChordClass V m n}
    (ha : InteriorCorresponds parent A) (hb : InteriorCorresponds parent B) : A=B := by
  obtain ⟨K,E,hK,hE,hd⟩ := ha
  obtain ⟨L,F,hL,hF,hd'⟩ := hb
  apply Subtype.ext
  rw [hE,hF]
  exact Quotient.sound (hd.piece_rel hd' (Quotient.exact (hK.symm.trans hL)))

/-- Exact interior-third Tutte branch: the parent classes with n+1
interior vertices are in bijection with the expanded polygons of n
interior vertices lacking the old root chord. -/
noncomputable def interiorCountEquiv (m n : ℕ) :
    MissingChordClass V m n ≃ InteriorParentClass V m n :=
  Equiv.ofBijective (fun q => Classical.choose (interior_piece_has_parent q)) (by
    constructor
    · intro a b he
      change Classical.choose (interior_piece_has_parent a)=Classical.choose (interior_piece_has_parent b) at he
      have hb := Classical.choose_spec (interior_piece_has_parent b)
      rw [← he] at hb
      exact interior_piece_unique (Classical.choose_spec (interior_piece_has_parent a)) hb
    · intro p
      obtain ⟨q,hq⟩ := interior_parent_has_piece p
      exact ⟨q,interior_parent_unique (Classical.choose_spec (interior_piece_has_parent q)) hq⟩)

theorem interior_parent_card (m n : ℕ) :
    Nat.card (InteriorParentClass V m n)=Nat.card (MissingChordClass V m n) :=
  Nat.card_congr (interiorCountEquiv m n).symm

theorem rooted_interior_recognition {m n : ℕ} (K : OrderedDisk V m)
    (hcount : K.interiorCount=n+1) (hsize : n+m+5 ≤ Nat.card V) :
    (∃ z : V, ({K.order 0,K.order 1,z}:Finset V)∈K.disk ∧ z∉(K.disk.pseudomanifoldBoundary 2).vertices) ↔
    ∃ E : OrderedDisk V (m+1), InteriorData K E ∧ E.interiorCount=n := by
  constructor
  · rintro ⟨z,hf,hz⟩
    have hle := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le K.disk 2))
    rw [orderedDisk_boundary_card K] at hle
    have hc : (K.disk.verticesᶜ).ncard > 0 := by
      rw [Set.ncard_compl]
      unfold OrderedDisk.interiorCount at hcount
      omega
    have hn : (K.disk.verticesᶜ).Nonempty := by
      by_contra! h
      rw [h,Set.ncard_empty] at hc
      omega
    obtain ⟨a,ha⟩ := hn
    obtain ⟨E,hE,hO,hN,hU,hC⟩ := interior_ordered_peel K ha hf hz
    have hx : E.order 0=K.order 0 := by rw [hO,earOrder_zero]
    have hy : E.order 2=K.order 1 := by rw [hO,earOrder_two]
    have hz' : E.order 1=z := by rw [hO,earOrder_one]
    refine ⟨E,⟨?_,?_,?_,?_,?_,hC⟩,by omega⟩
    · rwa [hz']
    · rw [hz']; exact hO
    · rw [hO,earOrder_arc]
    · rw [hx,hy]; exact hN
    · rwa [hz']
  · rintro ⟨E,h,_⟩
    exact ⟨E.order 1,by rw [h.union]; exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩)),h.interior⟩

#print axioms interior_parent_card
#print axioms rooted_interior_recognition
end RandomThresholds.PlanarEnumeration
