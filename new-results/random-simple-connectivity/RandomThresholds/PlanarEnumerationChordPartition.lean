import RandomThresholds.PlanarEnumerationRootCaseCount
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem chord_present_rel {m : ℕ} {P Q : OrderedDisk V (m+1)}
    (h : OrderedDisk.Rel P Q) :
    ({P.order 0,P.order 2}:Finset V)∈P.disk ↔ ({Q.order 0,Q.order 2}:Finset V)∈Q.disk := by
  obtain ⟨p,hD,hO⟩ := h
  rw [← hD,← hO 0,← hO 2,mem_map_iff]
  constructor
  · intro h
    exact ⟨_,h,by simp⟩
  · rintro ⟨f,hf,he⟩
    have hEq : f={P.order 0,P.order 2} := Finset.image_injective p.injective (by simpa using he)
    rwa [← hEq]

def classChordPresent {m : ℕ} (q : RootedDiskClass V (m+1)) : Prop :=
  Quotient.lift (fun K : OrderedDisk V (m+1) => ({K.order 0,K.order 2}:Finset V)∈K.disk)
    (fun _ _ h => propext (chord_present_rel h)) q

omit [Finite V] in theorem chordPresent_diskShape {m : ℕ} (K : OrderedDisk V (m+1)) :
    classChordPresent (diskShape K) ↔ ({K.order 0,K.order 2}:Finset V)∈K.disk := Iff.rfl

theorem present_chord_iff {m n : ℕ} (q : RootedDiskClass V (m+1))
    (hsize : n+m+5 ≤ Nat.card V) :
    (diskClassInterior q=n ∧ classChordPresent q) ↔
      ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V 0) (Q : OrderedDisk V m),
        q=diskShape K ∧ TriangleChordData K P Q ∧ P.interiorCount+Q.interiorCount=n := by
  constructor
  · rintro ⟨hc,hp⟩
    let K := q.out
    have hK : diskShape K=q := Quotient.out_eq _
    rw [← hK] at hc hp
    change K.interiorCount=n at hc
    rw [chordPresent_diskShape] at hp
    obtain ⟨a,ha⟩ := rootedDisk_exists_spare K hc (by omega)
    obtain ⟨P,Q,hU,hI,h0,h1,h2,hO,hs⟩ := triangle_chord_ordered_cut K ha hp
    exact ⟨K,P,Q,hK.symm,⟨hU,hI,h0,h1,h2,hO,hs⟩,hs.symm.trans hc⟩
  · rintro ⟨K,P,Q,rfl,h,hc⟩
    refine ⟨h.count.trans hc,?_⟩
    rw [chordPresent_diskShape,← h.union]
    exact mem_sup.mpr (Or.inl (by rw [← h.left0,← h.left1]; exact (isRidge_iff.mp (orderedDisk_boundary_edge P 0).1).1))

omit [Finite V] in theorem missing_chord_iff {m n : ℕ} (q : RootedDiskClass V (m+1)) :
    (diskClassInterior q=n ∧ ¬classChordPresent q) ↔
      ∃ K : OrderedDisk V (m+1), q=diskShape K ∧ K.interiorCount=n ∧ ({K.order 0,K.order 2}:Finset V)∉K.disk := by
  constructor
  · rintro ⟨hc,hp⟩
    let K := q.out
    have hK : diskShape K=q := Quotient.out_eq _
    rw [← hK] at hc hp
    exact ⟨K,hK.symm,hc,hp⟩
  · rintro ⟨K,rfl,hc,hp⟩
    exact ⟨hc,hp⟩

theorem chord_partition_count {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    rootedDiskCount V (m+1) n = Nat.card (MissingChordClass V m n) +
      ∑ i : Fin (n+1), rootedDiskCount V 0 i.val * rootedDiskCount V m (n-i.val) := by
  classical
  let A := {q : RootedDiskSizeClass V (m+1) n // ¬classChordPresent q.val}
  let B := {q : RootedDiskSizeClass V (m+1) n // classChordPresent q.val}
  let e : RootedDiskSizeClass V (m+1) n ≃ A ⊕ B := {
    toFun := fun q => if h : classChordPresent q.val then Sum.inr ⟨q,h⟩ else Sum.inl ⟨q,h⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by intro q; by_cases h : classChordPresent q.val <;> simp [h]
    right_inv := by
      rintro (q|q)
      · simp [q.property]
      · simp [q.property] }
  let eA : A ≃ MissingChordClass V m n := {
    toFun := fun q => ⟨q.val.val,(missing_chord_iff _).mp ⟨q.val.property,q.property⟩⟩
    invFun := fun q => ⟨⟨q.val,((missing_chord_iff _).mpr q.property).1⟩,((missing_chord_iff _).mpr q.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let eB : B ≃ TriangleChordClass V m n := {
    toFun := fun q => ⟨q.val.val,(present_chord_iff _ hsize).mp ⟨q.val.property,q.property⟩⟩
    invFun := fun q => ⟨⟨q.val,((present_chord_iff _ hsize).mpr q.property).1⟩,((present_chord_iff _ hsize).mpr q.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [rootedDiskCount,Nat.card_congr (e.trans (Equiv.sumCongr eA eB)),Nat.card_sum,triangleChord_convolution hsize]

theorem interior_position_add_correction {m n : ℕ} (hsize : n+m+5 ≤ Nat.card V) :
    Nat.card (RootPositionClass V m (n+1) none) +
      (∑ i : Fin (n+1), rootedDiskCount V 0 i.val * rootedDiskCount V m (n-i.val)) =
      rootedDiskCount V (m+1) n := by
  rw [interior_position_card hsize,interior_parent_card]
  exact (chord_partition_count hsize).symm

#print axioms chord_partition_count
#print axioms interior_position_add_correction
end RandomThresholds.PlanarEnumeration
