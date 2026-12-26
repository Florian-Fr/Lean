module

public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Compact

/-!
# Thickening a finite family of closed sets

Let `A i` be finitely many closed subsets of a normal space, and for every nonempty set `J` of
indices let `W J` be an open set that contains the intersection `⋂ i ∈ J, A i`. Then the sets `A i`
can be enlarged to open sets `U i` such that `⋂ i ∈ J, U i ⊆ W J` for all nonempty `J`
(`TopComb.ClosedCovers.exists_isOpen_biInter_subset`). With `W J = ∅` for the sets `J` with empty
intersection one gets open sets with the same nerve.
-/

public section

open Set Topology

namespace TopComb.ClosedCovers

variable {X ι : Type*} [TopologicalSpace X] [NormalSpace X]

/-- One intersection: closed sets `A i` with `⋂ i ∈ J, A i ⊆ W`, where `W` is open, lie in open sets
`U i` with `⋂ i ∈ J, U i ⊆ W`. -/
theorem exists_isOpen_biInter_subset_of_subset {A : ι → Set X} (hA : ∀ i, IsClosed (A i))
    (J : Finset ι) {W : Set X} (hW : IsOpen W) (hAW : ⋂ i ∈ J, A i ⊆ W) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, A i ⊆ U i) ∧ ⋂ i ∈ J, U i ⊆ W := by
  classical
  have hcov : Wᶜ ⊆ ⋃ i : J, (A i)ᶜ := fun x hx => by
    by_contra h
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at h
    exact hx (hAW (mem_iInter₂.2 fun i hi => h ⟨i, hi⟩))
  obtain ⟨F, hF, hFc, hFA⟩ := exists_subset_iUnion_closed_subset hW.isClosed_compl
    (fun i : J => (hA i).isOpen_compl) (fun _ _ => toFinite _) hcov
  refine ⟨fun i => if h : i ∈ J then (F ⟨i, h⟩)ᶜ else univ, fun i => ?_, fun i => ?_,
    fun x hx => ?_⟩
  · by_cases h : i ∈ J
    · simpa [h] using (hFc ⟨i, h⟩).isOpen_compl
    · simp [h]
  · by_cases h : i ∈ J
    · simpa [h] using subset_compl_comm.1 (hFA ⟨i, h⟩)
    · simp [h]
  · by_contra hxW
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hF hxW)
    have := mem_iInter₂.1 hx i i.2
    simp only [i.2, dite_true] at this
    exact this hi

/-- **Thickening finitely many closed sets.** Let `A i` be finitely many closed sets in a normal
space, and let `W J ⊇ ⋂ i ∈ J, A i` be open for every nonempty `J`. Then there are open sets
`U i ⊇ A i` such that `⋂ i ∈ J, U i ⊆ W J` for all nonempty `J`. -/
theorem exists_isOpen_biInter_subset [Finite ι] {A : ι → Set X} (hA : ∀ i, IsClosed (A i))
    {W : Finset ι → Set X} (hW : ∀ J, J.Nonempty → IsOpen (W J))
    (hAW : ∀ J : Finset ι, J.Nonempty → ⋂ i ∈ J, A i ⊆ W J) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, A i ⊆ U i) ∧
      ∀ J : Finset ι, J.Nonempty → ⋂ i ∈ J, U i ⊆ W J := by
  classical
  have := Fintype.ofFinite ι
  choose! U hU hAU hUW using fun (J : Finset ι) (hJ : J.Nonempty) =>
    exists_isOpen_biInter_subset_of_subset hA J (hW J hJ) (hAW J hJ)
  refine ⟨fun i => ⋂ J : {J : Finset ι // J.Nonempty}, U J i,
    fun i => isOpen_iInter_of_finite fun J => hU J J.2 i,
    fun i => subset_iInter fun J => hAU J J.2 i, fun J hJ x hx => hUW J hJ ?_⟩
  exact mem_iInter₂.2 fun i hi => mem_iInter.1 (mem_iInter₂.1 hx i hi) ⟨J, hJ⟩

end TopComb.ClosedCovers
