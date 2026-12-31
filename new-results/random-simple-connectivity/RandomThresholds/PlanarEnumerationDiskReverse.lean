import RandomThresholds.PlanarEnumerationEarCount
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

/-- Reverse the oriented boundary while retaining the same undirected root
edge: index i is sent to 1−i modulo the polygon length. -/
def reverseRootIndex (m : ℕ) (i : Fin (m+3)) : Fin (m+3) := 1-i

theorem reverseRootIndex_involution (m : ℕ) : Function.Involutive (reverseRootIndex m) := by
  intro i
  unfold reverseRootIndex
  abel

theorem reverseRootIndex_adj (m : ℕ) (i : Fin (m+3)) :
    reverseRootIndex m (i+1)+1=reverseRootIndex m i := by
  unfold reverseRootIndex
  abel

def OrderedDisk.reverse {m : ℕ} (K : OrderedDisk V m) : OrderedDisk V m where
  disk := K.disk
  isBall := K.isBall
  order := K.order ∘ reverseRootIndex m
  injective := K.injective.comp (reverseRootIndex_involution m).injective
  boundary := by
    intro f
    rw [K.boundary]
    constructor
    · rintro ⟨hne,i,hsub⟩
      let j := reverseRootIndex m (i+1)
      refine ⟨hne,j,?_⟩
      have he : reverseRootIndex m j=i+1 := reverseRootIndex_involution m (i+1)
      have he' : reverseRootIndex m (j+1)=i := by
        rw [show j+1=reverseRootIndex m i from reverseRootIndex_adj m i,
          reverseRootIndex_involution m i]
      simp only [Function.comp_apply,he,he',pair_comm] at *
      exact hsub
    · rintro ⟨hne,j,hsub⟩
      refine ⟨hne,reverseRootIndex m (j+1),?_⟩
      rw [reverseRootIndex_adj m j]
      simpa [Function.comp_def,pair_comm] using hsub

omit [Finite V] in theorem OrderedDisk.reverse_reverse {m : ℕ} (K : OrderedDisk V m) :
    K.reverse.reverse=K := by
  apply orderedDisk_data_injective
  change (K.disk.faces, K.order ∘ reverseRootIndex m ∘ reverseRootIndex m)=(K.disk.faces,K.order)
  exact Prod.ext rfl (funext fun i => congrArg K.order (reverseRootIndex_involution m i))

omit [Finite V] in theorem OrderedDisk.reverse_rel {m : ℕ} {K L : OrderedDisk V m}
    (h : OrderedDisk.Rel K L) : OrderedDisk.Rel K.reverse L.reverse := by
  obtain ⟨e,he,ho⟩ := h
  exact ⟨e,he,fun i => ho (reverseRootIndex m i)⟩

def reverseDiskClass {m : ℕ} : RootedDiskClass V m → RootedDiskClass V m :=
  Quotient.map OrderedDisk.reverse (fun _ _ h => OrderedDisk.reverse_rel h)

omit [Finite V] in theorem reverseDiskClass_involution {m : ℕ} : Function.Involutive (reverseDiskClass (V:=V) (m:=m)) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ K => change diskShape K.reverse.reverse=diskShape K; rw [OrderedDisk.reverse_reverse]

omit [Finite V] in theorem reverseDiskClass_count {m : ℕ} (q : RootedDiskClass V m) :
    diskClassInterior (reverseDiskClass q)=diskClassInterior q := by
  induction q using Quotient.inductionOn with
  | _ K => rfl

theorem reverseRootIndex_zero (m : ℕ) : reverseRootIndex m 0=1 := by
  simp [reverseRootIndex]

theorem reverseRootIndex_one (m : ℕ) : reverseRootIndex m 1=0 := by
  simp [reverseRootIndex]

theorem reverseRootIndex_two (m : ℕ) : reverseRootIndex m 2=Fin.last (m+2) := by
  have h := reverseRootIndex_adj m (1:Fin (m+3))
  have h' : (1:Fin (m+3))+1=2 := by
    apply Fin.ext
    change (1+1)%(m+3)=2%(m+3)
    rfl
  rw [h',reverseRootIndex_one] at h
  have hlast := Fin.last_add_one (m+2)
  exact add_right_cancel (h.trans hlast.symm)

#print axioms reverseDiskClass_involution
#print axioms reverseRootIndex_two
end RandomThresholds.PlanarEnumeration
