import RandomThresholds.PlanarEnumerationEarData
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def EarParentClass (V : Type) [LinearOrder V] (m n : ℕ) :=
  {q : RootedDiskClass V (m+1) // ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m),
    q=diskShape K ∧ EarData K P ∧ P.interiorCount=n}

instance finiteEarParentClass (m n : ℕ) : Finite (EarParentClass V m n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V (m+1) // ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m),
    q=diskShape K ∧ EarData K P ∧ P.interiorCount=n})

def EarCorresponds {m n : ℕ} (parent : EarParentClass V m n) (piece : RootedDiskSizeClass V m n) : Prop :=
  ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m),
    parent.val=diskShape K ∧ piece.val=diskShape P ∧ EarData K P

theorem ear_piece_has_parent {m n : ℕ} (hsize : n+m+4 ≤ Nat.card V)
    (piece : RootedDiskSizeClass V m n) : ∃ parent, EarCorresponds parent piece := by
  let P := piece.val.out
  have hP : diskShape P=piece.val := Quotient.out_eq _
  have hcount : P.interiorCount=n := by
    have h := piece.property
    change diskClassInterior piece.val=n at h
    rw [← hP] at h
    exact h
  have hle := Set.ncard_le_ncard (vertices_mono (pseudomanifoldBoundary_le P.disk 2))
  rw [orderedDisk_boundary_card P] at hle
  have hcap : P.disk.vertices.ncard < Nat.card V := by
    unfold OrderedDisk.interiorCount at hcount
    omega
  obtain ⟨K,hd⟩ := earData_from_piece P hcap
  exact ⟨⟨diskShape K,K,P,rfl,hd,hcount⟩,K,P,rfl,hP.symm,hd⟩

omit [Finite V] in theorem ear_parent_has_piece {m n : ℕ} (parent : EarParentClass V m n) :
    ∃ piece, EarCorresponds parent piece := by
  obtain ⟨K,P,hK,hd,hcount⟩ := parent.property
  exact ⟨⟨diskShape P,hcount⟩,K,P,hK,rfl,hd⟩

omit [Finite V] in theorem ear_parent_unique {m n : ℕ}
    {A B : EarParentClass V m n} {piece : RootedDiskSizeClass V m n}
    (ha : EarCorresponds A piece) (hb : EarCorresponds B piece) : A=B := by
  obtain ⟨K,P,hK,hP,hd⟩ := ha
  obtain ⟨L,Q,hL,hQ,hd'⟩ := hb
  apply Subtype.ext
  rw [hK,hL]
  exact Quotient.sound (hd.parent_rel hd' (Quotient.exact (hP.symm.trans hQ)))

omit [Finite V] in theorem ear_piece_unique {m n : ℕ}
    {parent : EarParentClass V m n} {A B : RootedDiskSizeClass V m n}
    (ha : EarCorresponds parent A) (hb : EarCorresponds parent B) : A=B := by
  obtain ⟨K,P,hK,hP,hd⟩ := ha
  obtain ⟨L,Q,hL,hQ,hd'⟩ := hb
  apply Subtype.ext
  rw [hP,hQ]
  exact Quotient.sound (hd.piece_rel hd' (Quotient.exact (hK.symm.trans hL)))

/-- The degenerate (one-ear) branch of the Tutte recurrence is exactly the
rooted disk catalogue of one fewer boundary vertex and equal interior
count. The label universe only needs one additional fresh label. -/
noncomputable def earCountEquiv {m n : ℕ} (hsize : n+m+4 ≤ Nat.card V) :
    RootedDiskSizeClass V m n ≃ EarParentClass V m n :=
  Equiv.ofBijective (fun q => Classical.choose (ear_piece_has_parent hsize q)) (by
    constructor
    · intro a b he
      change Classical.choose (ear_piece_has_parent hsize a)=Classical.choose (ear_piece_has_parent hsize b) at he
      have hb := Classical.choose_spec (ear_piece_has_parent hsize b)
      rw [← he] at hb
      exact ear_piece_unique (Classical.choose_spec (ear_piece_has_parent hsize a)) hb
    · intro p
      obtain ⟨q,hq⟩ := ear_parent_has_piece p
      exact ⟨q,ear_parent_unique (Classical.choose_spec (ear_piece_has_parent hsize q)) hq⟩)

theorem ear_parent_card {m n : ℕ} (hsize : n+m+4 ≤ Nat.card V) :
    Nat.card (EarParentClass V m n)=rootedDiskCount V m n :=
  Nat.card_congr (earCountEquiv hsize).symm

/-- A genuine rooted ear triangle is exactly the geometric ear branch,
provided one extra unused label is available for the cone-based peeling. -/
theorem rooted_ear_recognition {m n : ℕ} (K : OrderedDisk V (m+1))
    (hcount : K.interiorCount=n) (hsize : n+m+5 ≤ Nat.card V) :
    ({K.order 0,K.order 1,K.order 2}:Finset V)∈K.disk ↔
    ∃ P : OrderedDisk V m, EarData K P ∧ P.interiorCount=n := by
  constructor
  · intro hf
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
    obtain ⟨P,hP,hU,hO,hPo,hN,hC⟩ := ear_ordered_remove K ha hf
    exact ⟨P,⟨hU,hO,hPo,hN,hC.symm⟩,hC.trans hcount⟩
  · rintro ⟨P,h,_⟩
    rw [h.union]
    exact mem_sup.mpr (Or.inr (mem_simplex.mpr ⟨by simp,Subset.rfl⟩))

#print axioms ear_parent_card
#print axioms rooted_ear_recognition
end RandomThresholds.PlanarEnumeration
