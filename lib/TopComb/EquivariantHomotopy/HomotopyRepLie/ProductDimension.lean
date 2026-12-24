module

public import TopComb.Dimension.InductiveEquality
import PaperLib.Topology.Dimension.TotallyNormal

/-!
# The covering dimension of a product

For separable metrizable spaces `X` and `Y`,
`dim (X × Y) ≤ dim X + dim Y` (`hasCoveringDimLE_prod`). On these spaces the covering dimension
is the small inductive dimension. A point `(x, y)` has arbitrarily small neighbourhoods `U × V` such
that the frontiers of `U` and `V` have smaller dimension, and the frontier of `U × V` is the union
of `∂U × V̄` and `Ū × ∂V`. The statement follows by induction from the sum theorem.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

universe u v

/-- **Sum theorem for two closed subsets.** A subset of the union of two closed subsets of dimension
less than `n` has dimension less than `n`, in a metrizable space. -/
theorem hasCoveringDimLT_of_subset_union {Z : Type*} [TopologicalSpace Z] [MetrizableSpace Z]
    {S A B : Set Z} {n : ℕ} (hA : IsClosed A) (hB : IsClosed B) (hS : IsClosed S) (hSA : S ⊆ A ∪ B)
    (hdA : HasCoveringDimLT A n) (hdB : HasCoveringDimLT B n) : HasCoveringDimLT S n := by
  have key {C : Set Z} (hd : HasCoveringDimLT C n) :
      HasCoveringDimLT (Subtype.val ⁻¹' C : Set S) n := by
    let f : (Subtype.val ⁻¹' C : Set S) → C := fun z ↦ ⟨z.1.1, z.2⟩
    have hf : IsClosedEmbedding f := by
      refine ⟨.of_comp (by fun_prop) continuous_subtype_val
        ((IsEmbedding.subtypeVal (p := (· ∈ S))).comp IsEmbedding.subtypeVal :), ?_⟩
      have : range f = Subtype.val ⁻¹' S := by
        ext z
        exact ⟨by rintro ⟨w, rfl⟩; exact w.1.2, fun hz ↦ ⟨⟨⟨z.1, hz⟩, z.2⟩, rfl⟩⟩
      rw [this]
      exact hS.preimage continuous_subtype_val
    exact hf.hasCoveringDimLT hd
  refine hasCoveringDimLT_of_countable_isClosed_cover
    (F := fun b : Bool ↦ (Subtype.val ⁻¹' (if b then A else B) : Set S)) (fun b ↦ ?_) ?_ fun b ↦ ?_
  · cases b
    exacts [hB.preimage continuous_subtype_val, hA.preimage continuous_subtype_val]
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases hSA z.2 with h | h
    exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩]
  · cases b
    exacts [key hdB, key hdA]

/-- Points of a separable metrizable space of dimension at most `n` have small neighbourhoods with
frontiers of dimension less than `n`. -/
theorem exists_isOpen_frontier_hasCoveringDimLT {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] {n : ℕ} (h : HasCoveringDimLE X n) {x : X} {W : Set X} (hW : IsOpen W)
    (hx : x ∈ W) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ HasCoveringDimLT (frontier U) n := by
  have h1 : HasSmallInductiveDimensionLT X (n + 1) :=
    (hasLargeInductiveDimensionLT_of_hasCoveringDimLT h).hasSmallInductiveDimensionLT
  obtain ⟨U, hU, hxU, hUW, hd⟩ :=
    hasSmallInductiveDimensionLT_succ_iff.1 h1 x W hW hx
  let _ := metrizableSpaceMetric X
  have := UniformSpace.secondCountable_of_separable X
  exact ⟨U, hU, hxU, hUW, hasCoveringDimLT_of_hasSmallInductiveDimensionLT hd⟩

/-- **The dimension of a product.** For separable metrizable spaces `X` with `dim X ≤ m` and `Y`
with `dim Y ≤ n`, the product has covering dimension at most `m + n`. -/
theorem hasCoveringDimLE_prod {X : Type u} {Y : Type v} [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y] {m n : ℕ}
    (hX : HasCoveringDimLE X m) (hY : HasCoveringDimLE Y n) :
    HasCoveringDimLE (X × Y) (m + n) := by
  suffices H : ∀ (k : ℕ) (X : Type u) (Y : Type v) [TopologicalSpace X] [MetrizableSpace X]
      [SeparableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y] (m n : ℕ),
      m + n = k → HasCoveringDimLE X m → HasCoveringDimLE Y n → HasCoveringDimLT (X × Y) (k + 1) by
    exact H (m + n) X Y m n rfl hX hY
  clear hX hY m n
  intro k
  induction k using Nat.strong_induction_on with | ind k ih => ?_
  intro X Y _ _ _ _ _ _ m n hmn hX hY
  let _ := metrizableSpaceMetric X
  let _ := metrizableSpaceMetric Y
  have := UniformSpace.secondCountable_of_separable X
  have := UniformSpace.secondCountable_of_separable Y
  refine hasCoveringDimLT_of_hasSmallInductiveDimensionLT
    (hasSmallInductiveDimensionLT_succ_iff.2 ?_)
  rintro ⟨x, y⟩ W hW hxy
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := isOpen_prod_iff.1 hW x y hxy
  obtain ⟨U, hU, hxU, hUA, hdU⟩ := exists_isOpen_frontier_hasCoveringDimLT hX hA hxA
  obtain ⟨V, hV, hyV, hVB, hdV⟩ := exists_isOpen_frontier_hasCoveringDimLT hY hB hyB
  refine ⟨U ×ˢ V, hU.prod hV, ⟨hxU, hyV⟩, (prod_mono hUA hVB).trans hAB, ?_⟩
  have h1 : HasCoveringDimLT (frontier U ×ˢ closure V : Set (X × Y)) k := by
    rcases m with - | m
    · have : IsEmpty (frontier U ×ˢ closure V : Set (X × Y)) :=
        ⟨fun z ↦ (hasCoveringDimLT_zero_iff.1 hdU).false ⟨_, z.2.1⟩⟩
      exact hasCoveringDimLT_of_isEmpty _ _
    · have h2 := ih (m + n) (by lia) (frontier U) (closure V) m n rfl hdU
        (isClosed_closure.isClosedEmbedding_subtypeVal.hasCoveringDimLT hY)
      rw [show m + n + 1 = k by lia] at h2
      exact ((Homeomorph.Set.prod _ _).hasCoveringDimLT k).2 h2
  have h2 : HasCoveringDimLT (closure U ×ˢ frontier V : Set (X × Y)) k := by
    rcases n with - | n
    · have : IsEmpty (closure U ×ˢ frontier V : Set (X × Y)) :=
        ⟨fun z ↦ (hasCoveringDimLT_zero_iff.1 hdV).false ⟨_, z.2.2⟩⟩
      exact hasCoveringDimLT_of_isEmpty _ _
    · have h2 := ih (m + n) (by lia) (closure U) (frontier V) m n rfl
        (isClosed_closure.isClosedEmbedding_subtypeVal.hasCoveringDimLT hX) hdV
      rw [show m + n + 1 = k by lia] at h2
      exact ((Homeomorph.Set.prod _ _).hasCoveringDimLT k).2 h2
  have h3 : HasCoveringDimLT (frontier (U ×ˢ V)) k :=
    hasCoveringDimLT_of_subset_union (isClosed_frontier.prod isClosed_closure)
      (isClosed_closure.prod isClosed_frontier) isClosed_frontier
      (by rw [frontier_prod_eq, union_comm]) h1 h2
  exact (hasLargeInductiveDimensionLT_of_hasCoveringDimLT h3).hasSmallInductiveDimensionLT

end TopComb
