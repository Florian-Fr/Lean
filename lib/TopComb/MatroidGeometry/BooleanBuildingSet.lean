module

public import TopComb.MatroidGeometry.NestedSetComplex
public import TopComb.Polytopes.Nestohedron

/-!
# Building sets of Boolean lattices

For the lattice of the subsets of a finite set `ι` the building sets and nested sets of
`TopComb.MatroidGeometry` are those of `TopComb.Polytopes`, which belong to the nestohedra.

* `TopComb.MatroidGeometry.isLatticeBuildingSet_finset_iff`: a family of subsets is a building set
  of the lattice if and only if its members are nonempty, it contains the singletons, and it
  contains with two intersecting members their union.
* `TopComb.MatroidGeometry.isNestedSet_finset_iff`,
  `TopComb.MatroidGeometry.nestedSetComplex_finset`: nested sets and nested set complexes.

## References

* E. M. Feichtner and B. Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, 2005.
-/

@[expose] public section

namespace TopComb.MatroidGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℬ N : Finset (Finset ι)}

/-- **The building sets of a Boolean lattice** are the building sets of `TopComb.Polytopes`. -/
theorem isLatticeBuildingSet_finset_iff :
    IsLatticeBuildingSet (ℬ : Set (Finset ι)) ↔ Polytopes.IsBuildingSet ℬ := by
  constructor
  · intro h
    refine ⟨fun I hI => Finset.nonempty_iff_ne_empty.2 fun h0 => h.bot_notMem ?_, fun i =>
      h.mem_of_isAtom (Finset.isAtom_singleton i), fun I hI J hJ hIJ => ?_⟩
    · rw [h0] at hI
      exact hI
    · obtain ⟨D, hD, hID⟩ := exists_le_mem_factors (G := (ℬ : Set (Finset ι))) (x := I ∪ J) hI
        Finset.subset_union_left
      obtain ⟨E, hE, hJE⟩ := exists_le_mem_factors (G := (ℬ : Set (Finset ι))) (x := I ∪ J) hJ
        Finset.subset_union_right
      obtain ⟨i, hi⟩ := hIJ
      obtain ⟨hi1, hi2⟩ := Finset.mem_inter.1 hi
      have hDE : D = E := by
        by_contra hne
        have h' : i ∈ D ⊓ E := Finset.mem_inter.2 ⟨hID hi1, hJE hi2⟩
        rw [h.disjoint_factors hD hE hne] at h'
        exact Finset.notMem_empty i h'
      rw [← hDE] at hJE
      have : I ∪ J = D := Finset.Subset.antisymm (Finset.union_subset hID hJE)
        (le_of_mem_factors hD)
      exact this ▸ mem_of_mem_factors hD
  · intro h
    refine isLatticeBuildingSet_iff.2 ⟨fun h0 => absurd (h.nonempty _ h0) (by simp), fun A =>
      ⟨fun D hD => le_of_mem_factors hD, fun Z hZ i hi => ?_, fun D hD Y hY i hi => ?_⟩⟩
    · obtain ⟨D, hD, hiD⟩ := exists_le_mem_factors (G := (ℬ : Set (Finset ι))) (x := A)
        (h.singleton_mem i) (Finset.singleton_subset_iff.2 (hZ hi))
      exact Finset.mem_sup.2 ⟨D, hD, Finset.mem_inter.2 ⟨hi, Finset.singleton_subset_iff.1 hiD⟩⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hi
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact h1
      · obtain ⟨E, hE, hiE⟩ := Finset.mem_sup.1 h1
        obtain ⟨hne, hE⟩ := Finset.mem_erase.1 hE
        obtain ⟨⟨h3, h4⟩, h5⟩ := mem_factors.1 hD
        obtain ⟨⟨h6, h7⟩, h8⟩ := mem_factors.1 hE
        have hU := h.union_mem D h3 E h6 ⟨i, Finset.mem_inter.2 ⟨h2, hiE⟩⟩
        have hUA := Finset.union_subset h4 h7
        exact absurd ((h8 _ hU hUA Finset.subset_union_right).symm.trans
          (h5 _ hU hUA Finset.subset_union_left)) hne

omit [Fintype ι] [DecidableEq ι] in
private theorem coe_subset_coe : (N : Set (Finset ι)) ⊆ ℬ ↔ N ⊆ ℬ := Finset.coe_subset

/-- The nested sets of a Boolean lattice are the nested sets of `TopComb.Polytopes`. -/
theorem isNestedSet_finset_iff :
    IsNestedSet (ℬ : Set (Finset ι)) N ↔ Polytopes.IsNested ℬ N :=
  and_congr_left' coe_subset_coe

/-- The nested set complex of a Boolean lattice is the boundary complex of the dual of the
nestohedron. -/
theorem nestedSetComplex_finset (hℬ : Polytopes.IsBuildingSet ℬ) :
    nestedSetComplex (ℬ : Set (Finset ι)) =
      hℬ.nestedSetComplex.toPreAbstractSimplicialComplex.map Subtype.val := by
  refine SetLike.ext fun N => ?_
  rw [mem_nestedSetComplex, isNestedSet_finset_iff, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hN : ∀ I ∈ N, I ∈ ℬ ∧ I ≠ Finset.univ := fun I hI =>
      ⟨h3.1 hI, fun h => h2 (by rw [h] at hI; exact hI)⟩
    have himg : (N.attach.image fun I => (⟨I.1, hN I.1 I.2⟩ : Polytopes.Tube ℬ)).image
        Subtype.val = N := by
      ext I
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨J, hJ, ⟨K, hK, hKJ⟩, rfl⟩
        exact Subtype.mk.inj hKJ ▸ hK
      · exact fun hI => ⟨I, hN I hI, ⟨I, hI, rfl⟩, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, himg⟩
    · rw [← himg] at h1
      exact Finset.image_nonempty.1 h1
    · change Polytopes.IsNested ℬ _
      rwa [himg]
  · rintro ⟨M, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1.image _, fun h => ?_, h2⟩
    obtain ⟨I, -, hI⟩ := Finset.mem_image.1 h
    exact I.2.2 hI

end TopComb.MatroidGeometry
