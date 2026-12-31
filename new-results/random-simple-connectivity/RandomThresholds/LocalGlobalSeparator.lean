import RandomThresholds.LocalGlobalPartition
import Mathlib.Data.Finset.Sigma

/-! Convert a separator of the triangle-dual graph into a balanced binary
face split, and recursively obtain a partition with a quantitative perimeter
budget. The planar separator theorem that supplies the separator is a separate
geometric obligation. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]

/-- Group components by weight. Each component has at most 2/3 of the
original mass; a union of components has mass between 1/6 and 5/6. -/
theorem exists_balanced_component_union {P : Type*} [DecidableEq P]
    (s : Finset P) (w : P → ℕ) (N : ℕ)
    (htotal : N ≤ 6 * ∑ i ∈ s, w i)
    (hmax : ∀ i ∈ s, 3*w i ≤ 2*N) :
    ∃ t ⊆ s, N ≤ 6*∑ i ∈ t, w i ∧ 6*∑ i ∈ t, w i ≤ 5*N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simpa using htotal, by simp⟩
  | @insert a s ha ih =>
    by_cases ht : N ≤ 6*∑ i ∈ s, w i
    · obtain ⟨t, ht', h₁, h₂⟩ := ih ht fun i hi => hmax i (mem_insert_of_mem hi)
      exact ⟨t, ht'.trans (subset_insert _ _), h₁, h₂⟩
    · by_cases hw : N ≤ 6*w a
      · have hm := hmax a (mem_insert_self _ _)
        refine ⟨{a}, singleton_subset_iff.mpr (mem_insert_self _ _), ?_, ?_⟩
        · simpa using hw
        · simp only [sum_singleton]
          omega
      · refine ⟨insert a s, Subset.rfl, htotal, ?_⟩
        rw [sum_insert ha]
        omega

namespace TriangleIncidence

variable (D : TriangleIncidence F E)

/-- A face separator Z and owner labels for the components remaining after
its deletion. The final condition says no different surviving components
are adjacent across a side. No metric or planarity is assumed. -/
structure DualSeparator (S : Finset F) where
  removed : Finset F
  removed_subset : removed ⊆ S
  numComponents : ℕ
  owner : F → Fin numComponents
  component_small : ∀ i, 3*((S \ removed).filter fun f => owner f = i).card ≤ 2*S.card
  separated : ∀ f ∈ S \ removed, ∀ g ∈ S \ removed, owner f ≠ owner g →
    Disjoint (D.sides f) (D.sides g)

/-- Actual cut edges of a split grouping entire surviving components are
incident to removed triangles, and their number is at most three per removed
triangle. -/
theorem cut_le_removed {S : Finset F} (hS : S ⊆ D.faces)
    (sep : D.DualSeparator S) (t : Finset (Fin sep.numComponents)) :
    let A := (S \ sep.removed).filter fun f => sep.owner f ∈ t
    let B := S \ A
    (D.cut A B).card ≤ 3*sep.removed.card := by
  classical
  dsimp only
  let A := (S \ sep.removed).filter fun f => sep.owner f ∈ t
  let B := S \ A
  change (D.cut A B).card ≤ 3*sep.removed.card
  have hsub : D.cut A B ⊆ sep.removed.biUnion D.sides := by
    intro e he
    simp only [cut, mem_filter] at he
    obtain ⟨hef, hdegA, hdegB⟩ := he
    have hAne : (A.filter fun f => e ∈ D.sides f).Nonempty := by
      rw [← card_pos]
      exact Nat.zero_lt_one.trans_eq hdegA.symm
    have hBne : (B.filter fun f => e ∈ D.sides f).Nonempty := by
      rw [← card_pos]
      exact Nat.zero_lt_one.trans_eq hdegB.symm
    obtain ⟨f, hf⟩ := hAne
    obtain ⟨g, hg⟩ := hBne
    simp only [mem_filter, A] at hf
    simp only [mem_filter, B, mem_sdiff] at hg
    by_cases hgZ : g ∈ sep.removed
    · exact mem_biUnion.mpr ⟨g, hgZ, hg.2⟩
    · have hg' : g ∈ S \ sep.removed := mem_sdiff.mpr ⟨hg.1.1, hgZ⟩
      have hdif : sep.owner f ≠ sep.owner g := by
        intro h
        apply hg.1.2
        exact mem_filter.mpr ⟨hg', h ▸ hf.1.2⟩
      exact False.elim (disjoint_left.mp (sep.separated f hf.1.1 g hg' hdif) hf.2 hg.2)
  calc
    (D.cut A B).card ≤ (sep.removed.biUnion D.sides).card := card_le_card hsub
    _ ≤ ∑ f ∈ sep.removed, (D.sides f).card := card_biUnion_le
    _ = 3*sep.removed.card := by
      calc
        ∑ f ∈ sep.removed, (D.sides f).card = ∑ _f ∈ sep.removed, 3 :=
          sum_congr rfl fun f hf => D.sides_card f (hS (sep.removed_subset hf))
        _ = 3*sep.removed.card := by simp [Nat.mul_comm]

/-- A small dual separator yields an actual disjoint binary face split with
both halves at least 1/6 of the area and cut budget at most `3|removed|`. -/
theorem exists_split_of_dualSeparator {S : Finset F} (hS : S ⊆ D.faces)
    (sep : D.DualSeparator S) (hsmall : 6*sep.removed.card ≤ S.card) :
    ∃ A B : Finset F, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A ∪ B = S ∧
      S.card ≤ 6*A.card ∧ S.card ≤ 6*B.card ∧ (D.cut A B).card ≤ 3*sep.removed.card := by
  classical
  let U := S \ sep.removed
  let w : Fin sep.numComponents → ℕ := fun i => (U.filter fun f => sep.owner f = i).card
  have hw : ∑ i ∈ (univ : Finset (Fin sep.numComponents)), w i = U.card := by
    simp only [w, sum_card_fiberwise_eq_card_filter, mem_univ, filter_true]
  have hU : U.card + sep.removed.card = S.card := by
    simpa [U] using card_sdiff_add_card_eq_card sep.removed_subset
  have htot : S.card ≤ 6 * ∑ i ∈ (univ : Finset (Fin sep.numComponents)), w i := by
    rw [hw]
    omega
  obtain ⟨t, -, htlo, hthi⟩ := exists_balanced_component_union univ w S.card htot
    (fun i _ => sep.component_small i)
  let A := U.filter fun f => sep.owner f ∈ t
  let B := S \ A
  have hA : A ⊆ S := (filter_subset _ _).trans sdiff_subset
  have hB : B ⊆ S := sdiff_subset
  have hsum : ∑ i ∈ t, w i = A.card := sum_card_fiberwise_eq_card_filter U t sep.owner
  rw [hsum] at htlo hthi
  have hcard : B.card + A.card = S.card := by
    simpa [B] using card_sdiff_add_card_eq_card hA
  refine ⟨A, B, hA, hB, disjoint_sdiff, ?_, htlo, by omega, ?_⟩
  · exact union_sdiff_of_subset hA
  · exact D.cut_le_removed hS sep t

/-- The bounded-dual-separator condition supplies a genuine recursive tree.
This proves the recursion rather than requiring a given decomposition. -/
theorem exists_balanced_tree (m : ℕ) (C : ℝ) (hm : 0 < m)
    (hsep : ∀ S ⊆ D.faces, m < S.card → ∃ sep : D.DualSeparator S,
      6*sep.removed.card ≤ S.card ∧ (3*sep.removed.card : ℝ) ≤ C*Real.sqrt S.card) :
    ∀ S ⊆ D.faces, ∃ t : FaceSplitTree D S, FaceSplitTree.Balanced m C t := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases hsmall : S.card ≤ m
    · exact ⟨.leaf S, .leaf hsmall⟩
    · have hlarge : m < S.card := Nat.lt_of_not_ge hsmall
      obtain ⟨sep, hs, hc⟩ := hsep S hS hlarge
      obtain ⟨A,B,hA,hB,hd,he,hla,hlb,hcut⟩ := D.exists_split_of_dualSeparator hS sep hs
      have hcard : A.card + B.card = S.card := by rw [← card_union_of_disjoint hd, he]
      have hAproper : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hA, fun h => by rw [h] at hcard hla; omega⟩
      have hBproper : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hB, fun h => by rw [h] at hcard hlb; omega⟩
      obtain ⟨l,hl⟩ := ih A hAproper (hA.trans hS)
      obtain ⟨r,hr⟩ := ih B hBproper (hB.trans hS)
      subst S
      refine ⟨.node (hA.trans hS) (hB.trans hS) hd l r, .node hlarge hla hlb ?_ hl hr⟩
      exact (by exact_mod_cast hcut : ((D.cut A B).card:ℝ) ≤ 3*sep.removed.card).trans hc

end TriangleIncidence
end RandomThresholds.LocalGlobal
