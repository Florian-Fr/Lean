import RandomThresholds.AdaptiveMerger
import RandomThresholds.LowerMod2
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
namespace MergePartition
variable {n : ℕ} (P : MergePartition (Fin n))

theorem exists_block (v : Fin n) : ∃ A ∈ P.blocks, v ∈ A := by
  have h : v ∈ P.blocks.biUnion id := by rw [P.cover]; simp
  simpa using Finset.mem_biUnion.mp h

def block (v : Fin n) : Finset (Fin n) := Classical.choose (P.exists_block v)

theorem block_mem (v : Fin n) : P.block v ∈ P.blocks :=
  (Classical.choose_spec (P.exists_block v)).1

theorem mem_block (v : Fin n) : v ∈ P.block v :=
  (Classical.choose_spec (P.exists_block v)).2

theorem block_unique {A : Finset (Fin n)} (hA : A ∈ P.blocks) {v : Fin n} (hv : v ∈ A) :
    P.block v = A := by
  by_contra h
  have hd := P.disjoint (P.block_mem v) hA h
  exact Finset.disjoint_left.mp hd (P.mem_block v) hv

/-- Select an actual label of each block, not an arbitrary new vertex. -/
def classLabel (v : Fin n) : Fin n :=
  (P.block v).min' ⟨v,P.mem_block v⟩

theorem classLabel_mem (v : Fin n) : P.classLabel v ∈ P.block v :=
  Finset.min'_mem _ _

theorem classLabel_eq_iff (v w : Fin n) : P.classLabel v=P.classLabel w ↔ P.block v=P.block w := by
  constructor
  · intro h
    by_contra hh
    have hd := P.disjoint (P.block_mem v) (P.block_mem w) hh
    exact Finset.disjoint_left.mp hd (P.classLabel_mem v) (h.symm ▸ P.classLabel_mem w)
  · intro h
    apply le_antisymm
    · exact Finset.min'_le _ _ (h.symm ▸ P.classLabel_mem w)
    · exact Finset.min'_le _ _ (h ▸ P.classLabel_mem v)

theorem block_singleton_of_nonexceptional {v : Fin n}
    (hv : v ∉ partitionExceptionalLabels P) : P.block v = {v} := by
  have hcard : (P.block v).card < 2 := by
    by_contra! h
    exact hv (mem_biUnion.mpr ⟨P.block v,mem_filter.mpr ⟨P.block_mem v,h⟩, P.mem_block v⟩)
  have hsub : ({v} : Finset (Fin n)) ⊆ P.block v := singleton_subset_iff.mpr (P.mem_block v)
  apply (eq_of_subset_of_card_le hsub ?_).symm
  simp
  omega

theorem classLabel_of_nonexceptional {v : Fin n}
    (hv : v ∉ partitionExceptionalLabels P) : P.classLabel v = v := by
  have h := P.classLabel_mem v
  rw [P.block_singleton_of_nonexceptional hv] at h
  simpa using h

end MergePartition
end RandomThresholds
