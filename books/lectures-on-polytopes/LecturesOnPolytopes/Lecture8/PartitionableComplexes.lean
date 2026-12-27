module

public import TopComb.Shelling.Partitionable

/-!
# Lecture 8: partitionable complexes

G. M. Ziegler, *Lectures on Polytopes*, Section 8.3, pp. 247–251.

`TopComb.IsFacePartition K d F R` means that the faces of the simplicial complex `K`, with the empty
face, are the disjoint union of the intervals from `R j` to `F j`, where the sets `F j` are the
facets of `K` and have `d` elements. The entry `f_(i-1)` of the f-vector is `K.augFaceCount i`, and
`K.hNumber d k` is the entry `h_k` of the h-vector.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb

namespace LecturesOnPolytopes

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Partitionable complexes** (p. 247). A complex is partitionable if there are intervals from
`R j` to `F j`, whose upper ends are faces with `d` elements, such that every face and the empty
face lies in exactly one of them. -/
theorem page_247_partitionable : IsPartitionableComplex K d ↔
    ∃ (s : ℕ) (F R : Fin s → Finset ι), (∀ j, (F j).card = d) ∧ (∀ j, F j = ∅ ∨ F j ∈ K) ∧
      (∀ j, R j ⊆ F j) ∧ ∀ σ, σ = ∅ ∨ σ ∈ K → ∃! j, R j ⊆ σ ∧ σ ⊆ F j :=
  ⟨fun ⟨s, F, R, h⟩ => ⟨s, F, R, h.card_eq, h.mem, h.subset, h.existsUnique⟩,
    fun ⟨s, F, R, h1, h2, h3, h4⟩ => ⟨s, F, R, h1, h2, h3, h4⟩⟩

/-- **Partitionable complexes** (p. 247): the partition has exactly one interval for each facet. -/
theorem page_247_one_part_for_each_facet {s : ℕ} {F R : Fin s → Finset ι}
    (h : IsFacePartition K d F R) {σ : Finset ι} (hσ : Maximal (· ∈ K) σ) : ∃! j, F j = σ :=
  h.eq_of_maximal hσ

/-- **Shellable complexes are partitionable** (p. 247). -/
theorem page_247_shellable (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    IsPartitionableComplex K (d + 1) :=
  isPartitionableComplex_of_isShellable hK hne

/-- **The f-vector of a partitionable complex** (p. 248): `f_(k-1)` is the sum of the binomial
coefficients of `d - |R j|` over `k - |R j|`, for the parts with `|R j| ≤ k`. -/
theorem page_248_f_vector {s : ℕ} {F R : Fin s → Finset ι} (h : IsFacePartition K d F R) {k : ℕ}
    (hk : k ≤ d) :
    K.augFaceCount k = ∑ j with (R j).card ≤ k, (d - (R j).card).choose (k - (R j).card) :=
  h.augFaceCount_eq hk

/-- **The h-vector of a partitionable complex** (p. 248): `h_i` is the number of the parts with
`|R j| = i`. The left-hand side is the number of Definition 8.18, so the number of these parts does
not depend on the partition. -/
theorem page_248_h_vector {s : ℕ} {F R : Fin s → Finset ι} (h : IsFacePartition K d F R) (i : ℕ) :
    K.hNumber d i = ((Finset.univ.filter fun j => (R j).card = i).card : ℤ) :=
  h.hNumber_eq i

/-- **Theorem 8.19** (p. 250), the first part. The h-vector of a partitionable complex is
nonnegative. -/
theorem theorem_8_19_partitionable (h : IsPartitionableComplex K d) (k : ℕ) :
    0 ≤ K.hNumber d k :=
  h.hNumber_nonneg k

/-- **Theorem 8.19** (p. 250), the second part. For a shelling `F` the entry `h_i` is the number of
the facets whose restriction set has `i` elements. -/
theorem theorem_8_19_shellable {s : ℕ} {F : Fin s → Finset ι} (hs : 0 < s)
    (hF : IsShellingOrder d F) (i : ℕ) :
    (ofFacets F).hNumber (d + 1) i =
      ((Finset.univ.filter fun j => (restrictionSet F j).card = i).card : ℤ) :=
  hF.hNumber_ofFacets hs i

/-! ### Two graphs -/

/-- The edges `12, 13, 34, 35, 45, 36, 56` of the graph on p. 248, with the vertices `0, …, 5`. -/
def graphFacets : Fin 7 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {2, 3}, {2, 4}, {3, 4}, {2, 5}, {4, 5}]

/-- The least elements `∅, 3, 4, 5, 45, 6, 56` of the parts for the graph on p. 248. -/
def graphRestrictions : Fin 7 → Finset (Fin 6) :=
  ![∅, {2}, {3}, {4}, {3, 4}, {5}, {4, 5}]

/-- **The example on p. 248**: the edges in the given order are a shelling, and the restriction sets
are the least elements of the parts. -/
theorem page_248_example_shelling :
    IsShellingOrder 1 graphFacets ∧ ∀ j, restrictionSet graphFacets j = graphRestrictions j := by
  constructor
  · rw [isShellingOrder_iff_finset]
    decide +kernel
  · intro j
    ext x
    rw [mem_restrictionSet_iff_erase_subset]
    revert j x
    decide +kernel

/-- **The example on p. 248**: the seven parts are a partition of the faces of the graph. -/
theorem page_248_example_partition :
    IsFacePartition (ofFacets graphFacets) 2 graphFacets graphRestrictions := by
  have h := isFacePartition_restrictionSet (by decide) page_248_example_shelling.1
  rwa [funext page_248_example_shelling.2] at h

/-- **The example on p. 248**: the graph has the f-vector `(1, 6, 7)` and the h-vector
`(1, 4, 2)`. -/
theorem page_248_example_vectors :
    ((ofFacets graphFacets).augFaceCount 0, (ofFacets graphFacets).augFaceCount 1,
        (ofFacets graphFacets).augFaceCount 2) = (1, 6, 7) ∧
      ((ofFacets graphFacets).hNumber 2 0, (ofFacets graphFacets).hNumber 2 1,
        (ofFacets graphFacets).hNumber 2 2) = (1, 4, 2) := by
  have h := page_248_example_partition
  rw [h.augFaceCount_eq (by decide), h.augFaceCount_eq (by decide), h.augFaceCount_eq (by decide),
    h.hNumber_eq, h.hNumber_eq, h.hNumber_eq]
  decide +kernel

/-- The edges `12, 34, 45, 35` of the graph on p. 249, with the vertices `0, …, 4`. -/
def splitFacets : Fin 4 → Finset (Fin 5) := ![{0, 1}, {2, 3}, {3, 4}, {2, 4}]

/-- The least elements of the parts for the graph on p. 249. -/
def splitRestrictions : Fin 4 → Finset (Fin 5) := ![∅, {2}, {3}, {4}]

/-- **The example on p. 249**: the four parts are a partition of the faces of the graph. -/
theorem page_249_example_partition :
    IsFacePartition (ofFacets splitFacets) 2 splitFacets splitRestrictions where
  card_eq := by decide
  mem j := Or.inr (mem_ofFacets_iff.2 ⟨by revert j; decide, j, Finset.Subset.rfl⟩)
  subset := by decide
  existsUnique σ hσ := by
    rw [mem_ofFacets_iff] at hσ
    revert σ
    unfold ExistsUnique
    decide +kernel

/-- **The example on p. 249**: a triangle and a disjoint edge form a partitionable graph that is not
shellable, with the f-vector `(1, 5, 4)` and the h-vector `(1, 3, 0)`. -/
theorem page_249_example :
    IsPartitionableComplex (ofFacets splitFacets) 2 ∧ ¬(ofFacets splitFacets).IsShellable 1 ∧
      ((ofFacets splitFacets).augFaceCount 0, (ofFacets splitFacets).augFaceCount 1,
        (ofFacets splitFacets).augFaceCount 2) = (1, 5, 4) ∧
      ((ofFacets splitFacets).hNumber 2 0, (ofFacets splitFacets).hNumber 2 1,
        (ofFacets splitFacets).hNumber 2 2) = (1, 3, 0) := by
  have h := page_249_example_partition
  refine ⟨⟨4, _, _, h⟩, ?_, ?_⟩
  · refine not_isShellable_of_split le_rfl (A := (({0, 1} : Finset (Fin 5)) : Set (Fin 5)))
      (B := (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5))) ?_ (fun σ hσ => ?_)
      ⟨{0, 1}, mem_ofFacets_iff.2 ⟨by decide, 0, by decide⟩, Finset.coe_subset.2 (by decide)⟩
      ⟨{2, 3}, mem_ofFacets_iff.2 ⟨by decide, 1, by decide⟩, Finset.coe_subset.2 (by decide)⟩
    · rw [Finset.disjoint_coe]
      decide
    · rw [mem_ofFacets_iff] at hσ
      rw [Finset.coe_subset, Finset.coe_subset]
      revert σ
      decide +kernel
  · rw [h.augFaceCount_eq (by decide), h.augFaceCount_eq (by decide),
      h.augFaceCount_eq (by decide), h.hNumber_eq, h.hNumber_eq, h.hNumber_eq]
    decide +kernel

end LecturesOnPolytopes
