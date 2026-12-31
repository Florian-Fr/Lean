import RandomThresholds.PlanarEnumerationDiskReverse
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def LeftEarParentClass (V : Type) [LinearOrder V] (m n : ℕ) :=
  {q : RootedDiskClass V (m+1) // ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m),
    reverseDiskClass q=diskShape K ∧ EarData K P ∧ P.interiorCount=n}

instance finiteLeftEarParentClass (m n : ℕ) : Finite (LeftEarParentClass V m n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V (m+1) // ∃ (K : OrderedDisk V (m+1)) (P : OrderedDisk V m),
    reverseDiskClass q=diskShape K ∧ EarData K P ∧ P.interiorCount=n})

def leftEarEquiv (m n : ℕ) : LeftEarParentClass V m n ≃ EarParentClass V m n where
  toFun q := ⟨reverseDiskClass q.val,q.property⟩
  invFun q := ⟨reverseDiskClass q.val,by rw [reverseDiskClass_involution]; exact q.property⟩
  left_inv q := Subtype.ext (reverseDiskClass_involution q.val)
  right_inv q := Subtype.ext (reverseDiskClass_involution q.val)

theorem left_ear_parent_card {m n : ℕ} (hsize : n+m+4 ≤ Nat.card V) :
    Nat.card (LeftEarParentClass V m n)=rootedDiskCount V m n := by
  rw [Nat.card_congr (leftEarEquiv (V:=V) m n),ear_parent_card hsize]

omit [Finite V] in theorem left_ear_reverse_facet {m : ℕ} (K : OrderedDisk V (m+1)) :
    ({K.order 0,K.order 1,K.order (Fin.last (m+3))}:Finset V)∈K.disk ↔
    ({K.reverse.order 0,K.reverse.order 1,K.reverse.order 2}:Finset V)∈K.reverse.disk := by
  change _ ↔ ({K.order (reverseRootIndex (m+1) 0),K.order (reverseRootIndex (m+1) 1),
    K.order (reverseRootIndex (m+1) 2)}:Finset V)∈K.disk
  rw [reverseRootIndex_zero,reverseRootIndex_one,reverseRootIndex_two,Finset.insert_comm]

theorem rooted_left_ear_recognition {m n : ℕ} (K : OrderedDisk V (m+1))
    (hcount : K.interiorCount=n) (hsize : n+m+5 ≤ Nat.card V) :
    ({K.order 0,K.order 1,K.order (Fin.last (m+3))}:Finset V)∈K.disk ↔
    ∃ P : OrderedDisk V m, EarData K.reverse P ∧ P.interiorCount=n := by
  rw [left_ear_reverse_facet]
  exact rooted_ear_recognition K.reverse hcount hsize

#print axioms left_ear_parent_card
#print axioms rooted_left_ear_recognition
end RandomThresholds.PlanarEnumeration
