module

public import TopComb.Dimension.MetrizableDecomposition
public import TopComb.Dimension.StratifiedFrontier

@[expose] public section

/-!
# Small frontiers in metrizable spaces

A closed subset of a metrizable space has arbitrarily small open neighbourhoods with frontiers of
smaller dimension, simultaneously on countably many disjoint locally closed subspaces. The space is
not assumed separable. The proof chooses the frontier disjoint from a zero-dimensional subspace
given by the decomposition theorem.

* `exists_open_stratified_frontier_of_metrizable`: simultaneous bounds on a countable family of
  disjoint locally closed subspaces;
* `exists_open_frontier_hasCoveringDimLT`: the case of one subspace (R. Engelking, *Theory of
  Dimensions, Finite and Infinite*, §4.1; A. Kushkuley and Z. Balanov, *Geometric Methods
  in Degree Theory for Equivariant Maps*, Lemma 1.3);
* `largeInductiveDimension_eq_coveringDim_of_metrizable`: **the Katětov–Morita theorem**,
  `Ind X = dim X` for metrizable `X`.
-/

open Set Topology TopologicalSpace

namespace TopComb

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {K W : Set X}

/-- Simultaneous frontier bounds on countably many disjoint locally closed subspaces of a
metrizable space. If the bound is zero, the frontier misses the subspace. -/
theorem exists_open_stratified_frontier_of_metrizable {ι : Type*} [Countable ι] (S : ι → Set X)
    (hc : ∀ i, IsLocallyClosed (S i)) (hp : Pairwise fun i j => Disjoint (S i) (S j)) (n : ι → ℕ)
    (hd : ∀ i, HasCoveringDimLE (S i) (n i)) (hk : IsClosed K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧
      ∀ i, HasCoveringDimLT (frontier U ∩ S i : Set X) (n i) := by
  choose Z hZ hz using fun i => exists_hasCoveringDimLE_zero_compl_lt (hd i)
  let A := ⋃ i, (Subtype.val '' Z i : Set X)
  have hA (i) (x : S i) (hx : x.1 ∈ A) : x ∈ Z i := by
    obtain ⟨j, y, hy, he⟩ := mem_iUnion.1 hx
    have : j = i := by
      by_contra h
      exact disjoint_left.1 (hp h) y.2 (he ▸ x.2)
    subst j
    exact (Subtype.ext he : y = x) ▸ hy
  have ha : HasCoveringDimLE A 0 := by
    let F i := (Subtype.val : A → X) ⁻¹' S i
    refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := F)
      (fun i => (hc i).preimage continuous_subtype_val) (eq_univ_of_forall fun x => ?_) fun i => ?_
    · obtain ⟨i, y, _, he⟩ := mem_iUnion.1 x.2
      exact mem_iUnion.2 ⟨i, show x.val ∈ S i from he ▸ y.2⟩
    · let f : F i → S i := fun x => ⟨x.val.val, x.2⟩
      have he : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
        (show IsEmbedding (fun x : F i => x.val.val) from
          IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      exact (he.codRestrict (Z i) fun x => hA i (f x) x.1.2).hasCoveringDimLE (hZ i)
  obtain ⟨U, hu, hku, huw, hdis⟩ := exists_open_frontier_avoiding ha hk hw hs
  refine ⟨U, hu, hku, huw, fun i => ?_⟩
  exact ((IsEmbedding.inclusion inter_subset_right).codRestrict (Z i)ᶜ fun x hx =>
    disjoint_left.1 hdis x.2.1 (mem_iUnion.2 ⟨i, _, hx, rfl⟩)).hasCoveringDimLT (hz i)

/-- **Small frontiers in metrizable spaces.** If `dim X ≤ n`, every closed set has arbitrarily
small open neighbourhoods with frontier of dimension less than `n`. For `n = 0` the frontier is
empty. -/
theorem exists_open_frontier_hasCoveringDimLT {n : ℕ} (hd : HasCoveringDimLE X n)
    (hk : IsClosed K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ HasCoveringDimLT (frontier U) n := by
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_open_stratified_frontier_of_metrizable
    (fun _ : Unit => (univ : Set X)) (fun _ => isClosed_univ.isLocallyClosed)
    (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => n)
    (fun _ => IsEmbedding.subtypeVal.hasCoveringDimLE hd) hk hw hs
  exact ⟨U, h1, h2, h3, (IsEmbedding.inclusion (subset_inter Subset.rfl
    (subset_univ _))).hasCoveringDimLT (h4 ())⟩

/-- On metrizable spaces a strict bound on the covering dimension gives the same bound on the large
inductive dimension. -/
theorem hasLargeInductiveDimensionLT_of_hasCoveringDimLT_of_metrizable {n : ℕ}
    (h : HasCoveringDimLT X n) : HasLargeInductiveDimensionLT X n := by
  induction n generalizing X with
  | zero => exact hasLargeInductiveDimensionLT_zero_iff.mpr (hasCoveringDimLT_zero_iff.mp h)
  | succ n ih =>
    refine hasLargeInductiveDimensionLT_succ_iff_subset_isOpen.mpr fun K W hk hw hs => ?_
    obtain ⟨U, ho, hK, hW, hd⟩ := exists_open_frontier_hasCoveringDimLT h hk hw hs
    exact ⟨U, ho, hK, hW, ih hd⟩

variable (X) in
/-- **The Katětov–Morita theorem**: large inductive and covering dimension coincide on metrizable
spaces. -/
theorem largeInductiveDimension_eq_coveringDim_of_metrizable :
    largeInductiveDimension X = coveringDim X :=
  le_antisymm
    (sInf_le_sInf fun _ h i hi =>
      hasLargeInductiveDimensionLT_of_hasCoveringDimLT_of_metrizable (h i hi))
    (coveringDim_le_largeInductiveDimension X)

end TopComb
