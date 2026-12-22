module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# Additivity of degree across open parts of a fibre

A compact fibre can be partitioned by finitely many open sets without having to be
discrete. Excision in the source expresses the fundamental class along the fibre as
a sum of classes supported on its parts. This gives Kushkuley–Balanov, Lemma 1.10.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set TopologicalSpace Topology TauCeti

namespace TopComb.EquivHopf

variable {M N E F : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n)


section Embedding

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace E P]
  {j : C(P, M)} (hj : IsOpenEmbedding j) {S : Set M} (hc : IsCompact (j ⁻¹' S))

/-- A class supported on the part of `S` in the image of the open embedding `j`. -/
def pieceClass : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S n :=
  localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j (subset_refl (j ⁻¹' S)) n
    ((o.comap hj).fundamentalClassOn hE hc)

theorem restriction_pieceClass_mem {x : P} (hx : j x ∈ S) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.mpr hx) n
      (pieceClass o hE hj hc) =
      (o (j x)).val := by
  have hjx : j ⁻¹' {j x} ⊆ {x} := fun _ h => hj.injective h
  have hor : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hjx n (o.comap hj x).val =
      (o (j x)).val := by
    rw [← TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply o hj x,
      IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_congr _ (ContinuousMap.ext fun _ => rfl : ⟨j, hj.continuous⟩ = j)]
  rw [pieceClass, ← hor, ← (o.comap hj).localHomologyRestriction_fundamentalClassOn hE hc
    (show x ∈ j ⁻¹' S from hx), ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    localHomologyMap_comp_localHomologyRestriction, localHomologyRestriction_comp_localHomologyMap]

theorem restriction_pieceClass_notMem {x : M} (hx : x ∈ S) (hxj : x ∉ range j) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.mpr hx) n
      (pieceClass o hE hj hc) = 0 := by
  have hempty : j ⁻¹' {x} ⊆ (∅ : Set P) := fun p hp => (hxj ⟨p, hp⟩).elim
  rw [pieceClass, ← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap _ _ (empty_subset _) hempty,
    ConcreteCategory.comp_apply,
    (isZero_localHomology_empty (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n).eq_zero_of_tgt
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _)]
  simp

end Embedding

variable {ι : Type*} [Fintype ι] {P : ι → Type}
  [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)] [∀ i, ChartedSpace E (P i)]
  {j : ∀ i, C(P i, M)} (hj : ∀ i, IsOpenEmbedding (j i))

/-- The oriented classes from a partition of a compact set by open embeddings
sum to the class of the set itself. -/
theorem sum_pieceClass {S : Set M} (hS : IsCompact S)
    (hc : ∀ i, IsCompact (j i ⁻¹' S)) (hp : ∀ x ∈ S, ∃! i, x ∈ range (j i)) :
    ∑ i, pieceClass o hE (hj i) (hc i) = o.fundamentalClassOn hE hS := by
  refine o.eq_fundamentalClassOn hE hS fun x hx => ?_
  obtain ⟨i, hi, hu⟩ := hp x hx
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hki =>
    restriction_pieceClass_notMem o hE (hj k) (hc k) hx (fun h => hki (hu k h))]
  obtain ⟨z, rfl⟩ := hi
  exact restriction_pieceClass_mem o hE (hj i) (hc i) hx

omit [T2Space M] [Fintype ι] [∀ (i : ι), T2Space (P i)] in
include hj in
/-- The inverse image of a piece is compact by relative closedness in the partition. -/
theorem isCompact_piece {S : Set M} (hS : IsCompact S)
    (hp : ∀ x ∈ S, ∃! i, x ∈ range (j i)) (i : ι) : IsCompact (j i ⁻¹' S) := by
  let A := ⋃ k, ⋃ (_ : k ≠ i), range (j k)
  have hA : IsOpen A := isOpen_iUnion fun k => isOpen_iUnion fun _ => (hj k).isOpen_range
  have hi : j i '' (j i ⁻¹' S) = S \ A := by
    rw [image_preimage_eq_inter_range]
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨hx, fun hz => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      obtain ⟨hne, hk⟩ := mem_iUnion.mp hk
      exact hne ((hp x hx).unique hk hy)
    · rintro ⟨hx, hz⟩
      obtain ⟨k, hk, -⟩ := hp x hx
      have he : k = i := by_contra fun h => hz (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨h, hk⟩⟩)
      exact ⟨hx, he ▸ hk⟩
  exact (hj i).isInducing.isCompact_iff.mpr (hi.symm ▸ hS.diff hA)

include hE in
/-- Additivity of local degree over a finite partition of a compact fibre.
The open images are allowed to overlap away from the fibre. -/
theorem localDegree_eq_sum_open (o' : HomologicalOrientation N F n) (hF : finrank ℝ F = n)
    (f : C(M, N)) {y : N} (hc : IsCompact (f ⁻¹' {y}))
    (hp : ∀ x ∈ f ⁻¹' {y}, ∃! i, x ∈ range (j i)) :
    o.localDegree o' hE f y = ∑ i, (o.comap (hj i)).localDegree o' hE (f.comp (j i)) y := by
  have hK := isCompact_piece hj hc hp
  rw [o.localDegree_eq_iff o' hE hF f hc, ← sum_pieceClass o hE hj hc hK hp, map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (@Finset.sum_smul _ _ _ _ _ (AddCommGroup.toIntModule _) _ _ _).symm
  rw [pieceClass, ← ConcreteCategory.comp_apply, localHomologyMap_comp]
  exact (o.comap (hj i)).localHomologyMap_fundamentalClassOn_preimage_singleton o' hE
    (f.comp (j i)) (hK i)

end TopComb.EquivHopf
