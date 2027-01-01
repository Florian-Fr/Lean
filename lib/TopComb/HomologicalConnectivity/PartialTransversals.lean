module

public import TopComb.HomologicalConnectivity.Basic

/-!
# Joins of discrete sets

Let `f` be a map on a finite set `W`. The subsets of `W` on which `f` is injective are the faces of
a complex, the join of the discrete fibres of `f`. Its dimension is `N - 1` for the number `N` of
values of `f`, and its reduced homology vanishes below this dimension:

* `TopComb.partialTransversals`: the complex;
* `TopComb.isAcyclicBelow_partialTransversals`: **a join of `N` nonempty discrete sets is
  homologically `(N - 2)`-connected**, for finite sets.

This is used for Lemma 3.3 of arXiv:2609.12483 in the simplicial-ball case.

## References

* J. Milnor, *Construction of universal bundles. II*, Ann. of Math. 63 (1956), 430–436.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

variable {α β : Type*} [DecidableEq β]

omit [DecidableEq β] in
/-- **The complex of the partial transversals** of the fibres of `f` on a finite set `W`: the
nonempty subsets of `W` on which `f` is injective. It is the join of the fibres, as discrete sets.
-/
def partialTransversals (f : β → α) (W : Finset β) : PreAbstractSimplicialComplex β where
  faces := {s | s.Nonempty ∧ s ⊆ W ∧ Set.InjOn f s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hne =>
    ⟨hne, ht.trans hs.2.1, hs.2.2.mono (coe_subset.2 ht)⟩⟩

omit [DecidableEq β] in
theorem mem_partialTransversals {f : β → α} {W s : Finset β} :
    s ∈ partialTransversals f W ↔ s.Nonempty ∧ s ⊆ W ∧ Set.InjOn f s := Iff.rfl

/-- **Joins of discrete sets.** The reduced homology of the complex of the partial transversals of a
map `f` on a finite set `W` vanishes in the degrees below `N - 1`, where `N` is the number of values
of `f` on `W`. -/
theorem isAcyclicBelow_partialTransversals (R : Type*) [CommRing R] [DecidableEq α] (f : β → α)
    (W : Finset β) : IsAcyclicBelow R (partialTransversals f W) (W.image f).card := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    subst hn
    rcases W.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isAcyclicBelow_zero
    by_cases h : ∃ y ∈ W, y ≠ x ∧ f y = f x
    · -- the fibre of `x` has another point
      obtain ⟨y, hy, hyx, hfy⟩ := h
      have h1 : (W.erase x).image f = W.image f := by
        refine Subset.antisymm (image_subset_image (erase_subset x W)) fun a ha => ?_
        obtain ⟨z, hz, rfl⟩ := mem_image.1 ha
        by_cases hzx : z = x
        · exact mem_image.2 ⟨y, mem_erase.2 ⟨hyx, hy⟩, by rw [hfy, hzx]⟩
        · exact mem_image_of_mem f (mem_erase.2 ⟨hzx, hz⟩)
      have h2 := ih _ (card_erase_lt_of_mem hx) (W.erase x) rfl
      rw [h1] at h2
      refine h2.of_deletion_link (x := x) (fun s => ?_) ?_
      · rw [mem_partialTransversals, mem_partialTransversals, subset_erase]
        tauto
      · have h3 := ih _ (card_lt_card (filter_ssubset.2 ⟨x, hx, fun h => h rfl⟩))
          (W.filter fun z => f z ≠ f x) rfl
        have h4 : ((W.filter fun z => f z ≠ f x).image f).card = (W.image f).card - 1 := by
          rw [← card_erase_of_mem (mem_image_of_mem f hx)]
          congr 1
          ext a
          simp only [mem_image, mem_filter, mem_erase]
          constructor
          · rintro ⟨z, ⟨hz, hzx⟩, rfl⟩
            exact ⟨hzx, z, hz, rfl⟩
          · rintro ⟨hax, z, hz, rfl⟩
            exact ⟨z, ⟨hz, hax⟩, rfl⟩
        rw [h4] at h3
        convert h3 using 1
        refine SetLike.ext fun s => ?_
        rw [mem_link_nonempty, mem_partialTransversals, mem_partialTransversals,
          disjoint_singleton_right, union_comm, singleton_union, insert_subset_iff, coe_insert]
        constructor
        · rintro ⟨hne, hxs, -, ⟨-, hs⟩, hinj⟩
          exact ⟨hne, fun z hz => mem_filter.2 ⟨hs hz, fun hzx => hxs
            (hinj (.inr hz) (.inl rfl) hzx ▸ hz)⟩, hinj.mono (Set.subset_insert _ _)⟩
        · rintro ⟨hne, hs, hinj⟩
          have hxs : x ∉ s := fun h => (mem_filter.1 (hs h)).2 rfl
          refine ⟨hne, hxs, insert_nonempty x s, ⟨hx, hs.trans (filter_subset _ _)⟩,
            (Set.injOn_insert (mem_coe.not.2 hxs)).2 ⟨hinj, ?_⟩⟩
          rintro ⟨z, hz, hzx⟩
          exact (mem_filter.1 (hs hz)).2 hzx
    · -- the fibre of `x` is a point
      push Not at h
      have hxm : ({x} : Finset β) ∈ partialTransversals f W :=
        ⟨singleton_nonempty x, singleton_subset_iff.2 hx, by simp⟩
      refine isAcyclicBelow_of_cone_homologicalConnectivity (x := x) hxm (fun s hs => ?_) _
      refine ⟨insert_nonempty x s, insert_subset hx hs.2.1, ?_⟩
      intro a ha b hb hab
      rw [coe_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · by_contra hne
        exact h b (hs.2.1 hb) (Ne.symm hne) hab.symm
      · by_contra hne
        exact h a (hs.2.1 ha) hne hab
      · exact hs.2.2 ha hb hab

end TopComb
