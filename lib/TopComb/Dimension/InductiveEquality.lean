module

public import TopComb.Dimension.SeparableFrontier
public import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Dimension.TotallyNormal

/-!
# Coincidence of the three dimensions on separable metrizable spaces

Small frontiers around closed sets give `Ind X ≤ dim X`. To prove
`dim X ≤ ind X`, take a countable basis with lower-dimensional frontiers.
Their union has lower covering dimension by the countable closed sum theorem.
On its complement the basis becomes clopen. Iterating this step yields a
finite cover by zero-dimensional subspaces.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

/-- The traces of a basis on the complement of its frontiers are clopen. -/
theorem zeroDimensionalSpace_compl_iUnion_frontier {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hb : IsTopologicalBasis B) :
    ZeroDimensionalSpace ((⋃ U : B, frontier U.val)ᶜ : Set X) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_ (IsInducing.subtypeVal.isTopologicalBasis hb)
  rintro _ ⟨U, hU, rfl⟩
  refine isClopen_iff_frontier_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
  exact x.2 (mem_iUnion.mpr ⟨⟨U, hU⟩, continuous_subtype_val.frontier_preimage_subset U hx⟩)

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {n : ℕ}

/-- A strict covering dimension bound gives the same bound on large inductive dimension. -/
theorem hasLargeInductiveDimensionLT_of_hasCoveringDimLT (h : HasCoveringDimLT X n) :
    HasLargeInductiveDimensionLT X n := by
  induction n generalizing X with
  | zero => exact hasLargeInductiveDimensionLT_zero_iff.mpr (hasCoveringDimLT_zero_iff.mp h)
  | succ n ih =>
    cases n with
    | zero => exact hasCoveringDimLE_zero_iff_hasLargeInductiveDimensionLE_zero.mp h
    | succ n =>
      refine hasLargeInductiveDimensionLT_succ_iff_subset_isOpen.mpr fun K W hk hw hs => ?_
      obtain ⟨U, ho, hK, hW, hd⟩ := exists_open_separable_frontier h hk hw hs
      have := (IsSeparable.of_separableSpace (frontier U)).separableSpace
      exact ⟨U, ho, hK, hW, ih hd⟩

variable (X) in
/-- On separable metrizable spaces, large inductive and covering dimension coincide. -/
theorem largeInductiveDimension_eq_coveringDim : largeInductiveDimension X = coveringDim X :=
  le_antisymm
    (sInf_le_sInf fun _ h i hi => hasLargeInductiveDimensionLT_of_hasCoveringDimLT (h i hi))
    (coveringDim_le_largeInductiveDimension X)

private theorem dim_lt_of_cover
    (h : ∃ Z : Fin n → Set X, (⋃ i, Z i) = univ ∧ ∀ i, ZeroDimensionalSpace (Z i)) :
    HasCoveringDimLT X n := by
  let _ := metrizableSpaceMetric X
  obtain ⟨Z, hZ, hz⟩ := h
  simpa only [Fintype.card_fin] using hasCoveringDimLT_of_finite_cover_zeroDimensionalSpace hZ hz

/-- A space of small inductive dimension strictly less than n is the union of
n zero-dimensional subspaces. The case n = 0 is the empty cover. -/
theorem exists_zeroDimensional_cover_of_hasSmallInductiveDimensionLT
    (h : HasSmallInductiveDimensionLT X n) :
    ∃ Z : Fin n → Set X, (⋃ i, Z i) = univ ∧ ∀ i, ZeroDimensionalSpace (Z i) := by
  induction n generalizing X with
  | zero =>
    have := hasSmallInductiveDimensionLT_zero_iff.mp h
    exact ⟨Fin.elim0, eq_univ_of_forall isEmptyElim, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have : SecondCountableTopology X := by
      let _ := metrizableSpaceMetric X
      exact UniformSpace.secondCountable_of_separable X
    cases h with | succ _ B hb hf =>
      obtain ⟨C, hcb, hcount, hc⟩ := hb.exists_countable
      have := hcount.to_subtype
      let F := ⋃ U : C, frontier U.val
      have hd : HasCoveringDimLT F n := by
        refine hasCoveringDimLT_of_countable_isClosed_cover
          (F := fun U : C => Subtype.val ⁻¹' frontier U.val)
          (fun _ => isClosed_frontier.preimage continuous_subtype_val)
          (eq_univ_of_forall fun x => by
            obtain ⟨U, hU⟩ := mem_iUnion.mp x.2
            exact mem_iUnion.mpr ⟨U, hU⟩) fun U => ?_
        have hs : frontier U.val ⊆ F := subset_iUnion (fun V : C => frontier V.val) U
        exact ((subtypePreimageHomeomorph hs).hasCoveringDimLT n).mpr
          (dim_lt_of_cover (ih (hf _ (hcb U.2))))
      obtain ⟨Z, hZ, hz⟩ := ih
        (hasLargeInductiveDimensionLT_of_hasCoveringDimLT hd).hasSmallInductiveDimensionLT
      let Y : Fin (n + 1) → Set X := Fin.cons Fᶜ (fun i => Subtype.val '' Z i)
      have hY (i : Fin n) : Y i.succ = Subtype.val '' Z i := Fin.cons_succ _ _ _
      refine ⟨Y, eq_univ_of_forall fun x => ?_, Fin.cases ?_ fun i => ?_⟩
      · by_cases hx : x ∈ F
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hZ.ge (mem_univ (⟨x, hx⟩ : F)))
          refine mem_iUnion.mpr ⟨i.succ, ?_⟩
          rw [hY]
          exact ⟨⟨x, hx⟩, hi, rfl⟩
        · exact mem_iUnion.mpr ⟨0, hx⟩
      · exact zeroDimensionalSpace_compl_iUnion_frontier hc
      · rw [hY]
        exact ((subtypeImageHomeomorph (Z i)).hasSmallInductiveDimensionLT 1).mp (hz i)

/-- A strict bound on small inductive dimension gives the same bound on covering dimension. -/
theorem hasCoveringDimLT_of_hasSmallInductiveDimensionLT (h : HasSmallInductiveDimensionLT X n) :
    HasCoveringDimLT X n :=
  dim_lt_of_cover (exists_zeroDimensional_cover_of_hasSmallInductiveDimensionLT h)

/-- The finite decomposition theorem for covering dimension. -/
theorem hasCoveringDimLT_iff_exists_zeroDimensional_cover :
    HasCoveringDimLT X n ↔
      ∃ Z : Fin n → Set X, (⋃ i, Z i) = univ ∧ ∀ i, ZeroDimensionalSpace (Z i) :=
  ⟨fun h => exists_zeroDimensional_cover_of_hasSmallInductiveDimensionLT
    (hasLargeInductiveDimensionLT_of_hasCoveringDimLT h).hasSmallInductiveDimensionLT,
    dim_lt_of_cover⟩

variable (X)

/-- On separable metrizable spaces, small inductive and covering dimension coincide. -/
theorem smallInductiveDimension_eq_coveringDim : smallInductiveDimension X = coveringDim X := by
  refine le_antisymm (smallInductiveDimension_le_largeInductiveDimension.trans_eq
    (largeInductiveDimension_eq_coveringDim X)) ?_
  refine coveringDim_le_of_isEmpty_of_forall_nat smallInductiveDimension_eq_bot.mp fun n hn => ?_
  exact hasCoveringDimLT_of_hasSmallInductiveDimensionLT (smallInductiveDimension_le_iff.mp hn.le)

/-- On separable metrizable spaces, the two inductive dimensions coincide. -/
theorem smallInductiveDimension_eq_largeInductiveDimension :
    smallInductiveDimension X = largeInductiveDimension X :=
  (smallInductiveDimension_eq_coveringDim X).trans (largeInductiveDimension_eq_coveringDim X).symm

end TopComb
