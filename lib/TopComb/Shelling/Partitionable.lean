module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import Mathlib.Data.Finset.Interval

/-!
# Partitionable simplicial complexes

A pure simplicial complex is *partitionable* if the set of its faces, with the empty face, is the
disjoint union of intervals `[R j, F j]`, one for each facet `F j`.

* `TopComb.IsFacePartition K d F R`: the intervals `[R j, F j]` form such a partition of the
  complex `K`, whose facets have `d` elements.
* `TopComb.IsPartitionableComplex K d`: the complex has a partition.
* `TopComb.isPartitionableComplex_of_isShellable`: **shellable complexes are partitionable**; the
  intervals begin with the restriction sets.
* `TopComb.IsFacePartition.hNumber_eq`: **the entry `h k` of the h-vector is the number of the
  intervals with `|R j| = k`**; it does not depend on the partition.
* `TopComb.IsPartitionableComplex.hNumber_nonneg`: hence the h-vector is nonnegative.
* `TopComb.IsFacePartition.augFaceCount_eq`: the number of the faces with `k` elements is the sum of
  the binomial coefficients of `d - |R j|` over `k - |R j|`.
* `TopComb.not_isShellable_of_split`: a complex of dimension at least one with facets in two
  disjoint sets of vertices is not shellable.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.3.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb

variable {ι J : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ} {F R : J → Finset ι}

/-- The intervals `[R j, F j]` are a **partition of the faces** of the complex `K`: the sets `F j`
are faces with `d` elements, or empty if `d = 0`, and every face of `K` and the empty face lies in
exactly one of the intervals. -/
structure IsFacePartition (K : PreAbstractSimplicialComplex ι) (d : ℕ) (F R : J → Finset ι) :
    Prop where
  card_eq : ∀ j, (F j).card = d
  mem : ∀ j, F j = ∅ ∨ F j ∈ K
  subset : ∀ j, R j ⊆ F j
  existsUnique : ∀ σ, σ = ∅ ∨ σ ∈ K → ∃! j, R j ⊆ σ ∧ σ ⊆ F j

/-- A complex is **partitionable** if its faces, with the empty face, are the disjoint union of
finitely many intervals `[R j, F j]` whose upper ends have `d` elements. By
`TopComb.IsFacePartition.eq_of_maximal` these are the facets, so the complex is pure of dimension
`d - 1`. -/
def IsPartitionableComplex (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (F R : Fin m → Finset ι), IsFacePartition K d F R

namespace IsFacePartition

theorem mem_of_subset (h : IsFacePartition K d F R) {j : J} {σ : Finset ι} (hσ : σ ⊆ F j) :
    σ = ∅ ∨ σ ∈ K := by
  rcases σ.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl h0
  · rcases h.mem j with h1 | h1
    · exact Or.inl (Finset.subset_empty.1 (h1 ▸ hσ))
    · exact Or.inr ((K.isRelLowerSet_faces h1).2 hσ hne)

/-- Different intervals have different upper ends. -/
theorem injective (h : IsFacePartition K d F R) : Function.Injective F := fun i j hij =>
  (h.existsUnique (F i) (h.mem i)).unique ⟨h.subset i, Finset.Subset.rfl⟩
    ⟨hij ▸ h.subset j, hij.le⟩

theorem card_le (h : IsFacePartition K d F R) {σ : Finset ι} (hσ : σ ∈ K) : σ.card ≤ d := by
  obtain ⟨j, ⟨-, hj⟩, -⟩ := h.existsUnique σ (Or.inr hσ)
  exact (Finset.card_le_card hj).trans (h.card_eq j).le

/-- Every facet is the upper end of an interval, so there is exactly one interval for each facet. -/
theorem eq_of_maximal (h : IsFacePartition K d F R) {σ : Finset ι} (hσ : Maximal (· ∈ K) σ) :
    ∃! j, F j = σ := by
  obtain ⟨j, ⟨-, hj⟩, -⟩ := h.existsUnique σ (Or.inr hσ.1)
  have hne := (K.isRelLowerSet_faces hσ.1).1
  have h1 : F j ∈ K := (h.mem j).resolve_left fun h0 =>
    hne.ne_empty (Finset.subset_empty.1 (h0 ▸ hj))
  have h2 : F j = σ := (hσ.2 h1 hj).antisymm hj
  exact ⟨j, h2, fun i hi => h.injective (hi.trans h2.symm)⟩

/-- **The generating polynomial of the h-vector** of a partitionable complex. -/
theorem hPolynomial_eq [Fintype J] (h : IsFacePartition K d F R) :
    K.hPolynomial d = ∑ j, Polynomial.X ^ (R j).card := by
  classical
  let I (j : J) : Finset (Finset ι) := Finset.Icc (R j) (F j)
  let A : Finset (Finset ι) := Finset.univ.biUnion I
  have hdisj : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint I :=
    fun j₁ _ j₂ _ hne => Finset.disjoint_left.2 fun σ h₁ h₂ => hne <|
      (h.existsUnique σ (h.mem_of_subset (Finset.mem_Icc.1 h₁).2)).unique
        (Finset.mem_Icc.1 h₁) (Finset.mem_Icc.1 h₂)
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := fun σ => by
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hσ⟩ => h.mem_of_subset (Finset.mem_Icc.1 hσ).2, fun hσ =>
      let ⟨j, hj, _⟩ := h.existsUnique σ hσ; ⟨j, Finset.mem_Icc.2 hj⟩⟩
  rw [hPolynomial_eq_sum_augFaces hA fun _ hσ => h.card_le hσ, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hRF := h.subset j
  have hcard : (R j).card + (F j \ R j).card = d := by
    rw [← h.card_eq j, add_comm, Finset.card_sdiff_add_card_eq_card hRF]
  -- the interval consists of the unions of `R j` with the subsets of `F j \ R j`
  have hI : I j = (F j \ R j).powerset.image (R j ∪ ·) := Finset.Icc_eq_image_powerset hRF
  have hdis : ∀ τ ∈ (F j \ R j).powerset, Disjoint (R j) τ := fun τ hτ =>
    Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hτ)
  rw [hI, Finset.sum_image fun τ hτ τ' hτ' hττ => by
    rw [← Finset.union_sdiff_cancel_left (hdis τ hτ), hττ,
      Finset.union_sdiff_cancel_left (hdis τ' hτ')]]
  have hprod := Finset.prod_add (fun _ => (Polynomial.X : Polynomial ℤ))
    (fun _ => 1 - Polynomial.X) (F j \ R j)
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const] at hprod
  calc
    _ = ∑ τ ∈ (F j \ R j).powerset, (Polynomial.X : Polynomial ℤ) ^ (R j).card *
        (Polynomial.X ^ τ.card * (1 - Polynomial.X) ^ ((F j \ R j) \ τ).card) := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hle := Finset.card_le_card (Finset.mem_powerset.1 hτ)
      rw [Finset.card_union_of_disjoint (hdis τ hτ), pow_add, mul_assoc,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hτ),
        show d - ((R j).card + τ.card) = (F j \ R j).card - τ.card by omega]
    _ = _ := by rw [← Finset.mul_sum, ← hprod, mul_one]

/-- **The h-vector of a partitionable complex**: `h k` is the number of the intervals whose least
element has `k` elements. In particular this number does not depend on the partition. -/
theorem hNumber_eq [Fintype J] (h : IsFacePartition K d F R) (k : ℕ) :
    K.hNumber d k = ((Finset.univ.filter fun j => (R j).card = k).card : ℤ) := by
  rw [← coeff_hPolynomial, h.hPolynomial_eq, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter, Finset.filter_congr (fun _ _ => eq_comm), Finset.sum_const, nsmul_one]

/-- **The f-vector of a partitionable complex**: the interval `[R j, F j]` contains
`(d - |R j|).choose (k - |R j|)` faces with `k` elements. -/
theorem augFaceCount_eq [Fintype J] (h : IsFacePartition K d F R) {k : ℕ} (hk : k ≤ d) :
    K.augFaceCount k = ∑ j with (R j).card ≤ k, (d - (R j).card).choose (k - (R j).card) := by
  have h1 := augFaceCount_eq_sum_hNumber (K := K) hk
  simp only [h.hNumber_eq] at h1
  have h2 : K.augFaceCount k = ∑ i ∈ Finset.range (k + 1),
      (d - i).choose (k - i) * (Finset.univ.filter fun j => (R j).card = i).card := by
    exact_mod_cast h1
  rw [h2, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun j => (R j).card ≤ k)
    (t := Finset.range (k + 1)) (g := fun j => (R j).card) fun j hj =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h3 : ((Finset.univ.filter fun j => (R j).card ≤ k).filter fun j => (R j).card = i) =
      Finset.univ.filter fun j => (R j).card = i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.le.trans hi', h⟩⟩
  rw [h3, Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
    smul_eq_mul, mul_comm]

end IsFacePartition

/-- The restriction sets of a shelling give a partition. -/
theorem isFacePartition_restrictionSet {m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : IsShellingOrder d F) : IsFacePartition (ofFacets F) (d + 1) F (restrictionSet F) where
  card_eq := (isShellingOrder_iff.1 hF).1
  mem j := Or.inr (mem_ofFacets_iff.2
    ⟨Finset.card_pos.1 (by rw [(isShellingOrder_iff.1 hF).1 j]; omega), j, Finset.Subset.rfl⟩)
  subset := restrictionSet_subset F
  existsUnique _ hσ := hF.existsUnique_restrictionSet_subset hm hσ

/-- **Shellable complexes are partitionable.** -/
theorem isPartitionableComplex_of_isShellable (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    IsPartitionableComplex K (d + 1) := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 hK
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (hne (ofFacets_zero F)).elim
  · exact ⟨m, F, _, isFacePartition_restrictionSet hm hF⟩

/-- **The h-vector of a partitionable complex is nonnegative.** -/
theorem IsPartitionableComplex.hNumber_nonneg (h : IsPartitionableComplex K d) (k : ℕ) :
    0 ≤ K.hNumber d k := by
  obtain ⟨m, F, R, h⟩ := h
  rw [h.hNumber_eq]
  exact Nat.cast_nonneg _

/-- Let the facets of a pure complex of dimension `d ≥ 1` be contained in one of two disjoint sets
of vertices, and let there be facets of both kinds. Then the complex is not shellable. -/
theorem not_isShellable_of_split (hd : 1 ≤ d) {A B : Set ι} (hAB : Disjoint A B)
    (hK : ∀ σ ∈ K, (σ : Set ι) ⊆ A ∨ (σ : Set ι) ⊆ B) (hA : ∃ σ ∈ K, (σ : Set ι) ⊆ A)
    (hB : ∃ σ ∈ K, (σ : Set ι) ⊆ B) : ¬K.IsShellable d := by
  classical
  intro h
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 h
  have hne : ∀ j, (F j).Nonempty := fun j => Finset.card_pos.1 (by
    rw [(isShellingOrder_iff.1 hF).1 j]; omega)
  have hmem : ∀ j, F j ∈ ofFacets F := fun j => mem_ofFacets_iff.2 ⟨hne j, j, Finset.Subset.rfl⟩
  have hexcl : ∀ {σ : Finset ι}, σ.Nonempty → (σ : Set ι) ⊆ A → ¬(σ : Set ι) ⊆ B :=
    fun ⟨x, hx⟩ h1 h2 => Set.disjoint_left.1 hAB (h1 hx) (h2 hx)
  -- the kind of a facet is the same as that of the first one
  have key : ∀ C D : Set ι, (∀ σ ∈ ofFacets F, (σ : Set ι) ⊆ C ∨ (σ : Set ι) ⊆ D) →
      (∀ {σ : Finset ι}, σ.Nonempty → (σ : Set ι) ⊆ C → ¬(σ : Set ι) ⊆ D) →
      ∀ i : Fin m, i.1 = 0 → (F i : Set ι) ⊆ C → ∀ j, (F j : Set ι) ⊆ C := by
    intro C D hCD hex i hi hiC j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      by_cases hij : i = j
      · exact hij ▸ hiC
      have hlt : i < j := lt_of_le_of_ne (Fin.le_def.2 (by omega)) hij
      obtain ⟨k, x, hkj, hx, -, h2⟩ := (isShellingOrder_iff_finset.1 hF).2 i j hlt
      refine (hCD _ (hmem j)).resolve_right fun hjD => ?_
      have hne' : (F k ∩ F j).Nonempty := by
        rw [h2, ← Finset.card_pos, Finset.card_erase_of_mem hx, (isShellingOrder_iff.1 hF).1 j]
        omega
      exact hex hne' ((Finset.coe_subset.2 Finset.inter_subset_left).trans (ih k hkj))
        ((Finset.coe_subset.2 Finset.inter_subset_right).trans hjD)
  obtain ⟨σ, hσ, hσA⟩ := hA
  obtain ⟨τ, hτ, hτB⟩ := hB
  obtain ⟨hσne, i, hi⟩ := mem_ofFacets_iff.1 hσ
  obtain ⟨hτne, j, hj⟩ := mem_ofFacets_iff.1 hτ
  have hiA : (F i : Set ι) ⊆ A := (hK _ (hmem i)).resolve_right fun h' =>
    hexcl hσne hσA ((Finset.coe_subset.2 hi).trans h')
  have hjB : (F j : Set ι) ⊆ B := (hK _ (hmem j)).resolve_left fun h' =>
    hexcl hτne ((Finset.coe_subset.2 hj).trans h') hτB
  have hm : 0 < m := i.pos
  rcases hK _ (hmem ⟨0, hm⟩) with h0 | h0
  · exact hexcl (hne j) (key A B hK hexcl ⟨0, hm⟩ rfl h0 j) hjB
  · exact hexcl (hne i) hiA (key B A (fun σ hσ => (hK σ hσ).symm)
      (fun hσ h1 h2 => hexcl hσ h2 h1) ⟨0, hm⟩ rfl h0 i)

end TopComb
