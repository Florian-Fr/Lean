module

public import TopComb.Combinatorics.Pseudomanifold.Basic
public import TopComb.Shelling.Partitionable

/-!
# Restriction sets of reversed shellings

Let `F 0, …, F (m - 1)` be a shelling of a pure simplicial complex.

* `TopComb.Shelling.subset_and_forall_not_subset_iff`: **the faces that are added by `F i`** are the
  sets between the restriction set of `F i` and `F i`.
* `TopComb.Shelling.restrictionSet_rev`: **in a complex in which every ridge lies in exactly two
  facets, the restriction set of `F i` in the reversed order is the complement** in `F i` of the
  restriction set in the given order.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.3.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Shelling

variable {ι : Type*} {d m : ℕ} {F : Fin m → Finset ι}

/-- **The faces that are added by a facet of a shelling.** A set `σ` is contained in `F i`, but in
no earlier facet, if and only if it lies between the restriction set of `F i` and `F i`. -/
theorem subset_and_forall_not_subset_iff (hF : IsShellingOrder d F) {i : Fin m} {σ : Finset ι} :
    (σ ⊆ F i ∧ ∀ j < i, ¬ σ ⊆ F j) ↔ restrictionSet F i ⊆ σ ∧ σ ⊆ F i := by
  classical
  rw [and_comm]
  refine and_congr_left fun hσ => ⟨fun h x hx => ?_, fun h j hj hσj => ?_⟩
  · obtain ⟨hxF, j, hj, hle⟩ := mem_restrictionSet_iff_erase_subset.1 hx
    by_contra hxσ
    exact h j hj fun y hy => hle (Finset.mem_erase.2 ⟨fun hyx => hxσ (hyx ▸ hy), hσ hy⟩)
  · obtain ⟨k, x, hk, hx, h1, h2⟩ := (isShellingOrder_iff.1 hF).2 j i hj
    have hxR : x ∈ restrictionSet F i := mem_restrictionSet_iff_erase_subset.2 ⟨hx, k, hk,
      fun y hy => by
        have : y ∈ (F i : Set ι) \ {x} := ⟨Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
        rw [← h2] at this
        exact this.1⟩
    have h3 : x ∈ (F i : Set ι) \ {x} := h2 ▸ h1 ⟨hσj (h hxR), hx⟩
    exact h3.2 rfl

/-- **Restriction sets of the reversed order.** If every ridge of the complex with the facets `F`,
each with `d + 1 ≥ 2` elements, lies in exactly two facets, then the restriction sets of a facet in
the given order and in the reversed order are complementary. -/
theorem restrictionSet_rev [DecidableEq ι] (hd : 1 ≤ d) (hcard : ∀ i, (F i).card = d + 1)
    (hinj : Function.Injective F)
    (hK : (ofFacets F).IsClosedWeakPseudomanifold d)
    (i : Fin m) : restrictionSet (F ∘ Fin.rev) i.rev = F i \ restrictionSet F i := by
  ext x
  simp only [Finset.mem_sdiff, mem_restrictionSet_iff_erase_subset, Function.comp_apply,
    Fin.rev_rev, not_and, not_exists]
  refine and_congr_right fun hx => ?_
  -- the other facet of the ridge opposite to `x`
  have hridge : (ofFacets F).IsRidge d ((F i).erase x) := by
    have hc : ((F i).erase x).card = d := by rw [Finset.card_erase_of_mem hx, hcard]; rfl
    exact isRidge_iff.2
      ⟨mem_ofFacets_iff.2 ⟨Finset.card_pos.1 (by omega), i, Finset.erase_subset _ _⟩, hc⟩
  have hfacet : ∀ σ, σ ∈ (ofFacets F).incidentFacets d ((F i).erase x) ↔
      ∃ j, (F i).erase x ⊆ F j ∧ F j = σ := fun σ => by
    rw [mem_incidentFacets_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 h1
      have := Finset.eq_of_subset_of_card_le hj (by rw [hcard, h3])
      exact ⟨j, this ▸ h2, this.symm⟩
    · rintro ⟨j, h1, rfl⟩
      exact ⟨mem_ofFacets_iff.2 ⟨Finset.card_pos.1 (by rw [hcard]; omega), j, subset_rfl⟩, h1,
        hcard j⟩
  rw [isClosedWeakPseudomanifold_iff] at hK
  obtain ⟨-, σ, τ, hne, hst⟩ := isInteriorRidge_iff_exists_pair.1
    (Pseudomanifold.isInteriorRidge_of_closed hK.1 hK.2 hridge)
  have hiff : ∀ j, (F i).erase x ⊆ F j ↔ F j = σ ∨ F j = τ := fun j => by
    have h1 := hfacet (F j)
    rw [hst, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rw [h1]
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, h, hk⟩ => hk ▸ h⟩
  obtain ⟨j, hji, hj⟩ : ∃ j ≠ i, ∀ k, (F i).erase x ⊆ F k ↔ k = i ∨ k = j := by
    obtain ⟨a, -, ha⟩ := (hfacet σ).1 (by rw [hst]; exact .inl rfl)
    obtain ⟨b, -, hb⟩ := (hfacet τ).1 (by rw [hst]; exact .inr rfl)
    have hab : a ≠ b := fun h => hne (ha ▸ hb ▸ congrArg F h)
    simp only [← ha, ← hb, hinj.eq_iff] at hiff
    rcases (hiff i).1 (Finset.erase_subset _ _) with rfl | rfl
    · exact ⟨b, hab.symm, hiff⟩
    · exact ⟨a, hab, fun k => (hiff k).trans or_comm⟩
  constructor
  · rintro ⟨k, hk, hle⟩ - l hl hle'
    have hk' : i < k.rev := by rwa [Fin.lt_rev_iff]
    have h1 := ((hj _).1 hle).resolve_left hk'.ne'
    have h2 := ((hj _).1 hle').resolve_left hl.ne
    exact absurd (h1 ▸ hk') (h2 ▸ hl).not_gt
  · intro h
    have hij : i < j := lt_of_le_of_ne (not_lt.1 fun hlt => h hx j hlt ((hj j).2 (.inr rfl)))
      hji.symm
    exact ⟨j.rev, Fin.rev_lt_rev.2 hij, by rw [Fin.rev_rev]; exact (hj j).2 (.inr rfl)⟩

end TopComb.Shelling
