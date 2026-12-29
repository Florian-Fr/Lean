module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sups

/-!
# The Sauer–Shelah lemma for families closed under complements

If a family of subsets of an `n`-element set together with the complements of its members shatters
no set of `k + 2` elements, then it has at most `2 (C(n, 0) + ⋯ + C(n, k))` members
(`card_le_two_mul_sum_choose_of_vcDim_union_compls`). The Sauer–Shelah lemma alone gives
`C(n, 0) + ⋯ + C(n, k + 1)`. For the proof one element is fixed; the sets that do not contain it
shatter no set of `k + 1` elements.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1 (repeated sites).
-/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace TopComb.VCDimension

variable {ι : Type*} [DecidableEq ι] {𝒜 : Finset (Finset ι)}

/-- If for all `n` distinct elements there is a pattern that no member of the family has on these
elements, then the Vapnik–Chervonenkis dimension of the family is less than `n`. -/
theorem vcDim_lt_of_forall_exists_pattern {n : ℕ} (hn : 0 < n)
    (h : ∀ t : Fin n ↪ ι, ∃ A : Finset (Fin n), ∀ B ∈ 𝒜, ¬ ∀ i, t i ∈ B ↔ i ∈ A) :
    𝒜.vcDim < n := by
  refine (Finset.sup_lt_iff hn).2 fun S hS => ?_
  by_contra! hc
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hc
  have hsh : 𝒜.Shatters T := (mem_shatterer.1 hS).mono_right hTS
  let t : Fin n ↪ ι := (T.equivFinOfCardEq hT).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have ht : ∀ i, t i ∈ T := fun i => coe_mem ((T.equivFinOfCardEq hT).symm i)
  obtain ⟨A, hA⟩ := h t
  obtain ⟨B, hB, hBA⟩ := hsh (t := A.map t) fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact ht i
  refine hA B hB fun i => ?_
  rw [← mem_map' t (s := A), ← hBA, mem_inter]
  exact ⟨fun h => ⟨ht i, h⟩, fun h => h.2⟩

variable [Fintype ι]

/-- The Sauer–Shelah lemma for a family of Vapnik–Chervonenkis dimension less than `n`. -/
theorem card_le_sum_choose_of_vcDim_lt {n : ℕ} (h : 𝒜.vcDim < n) :
    #𝒜 ≤ ∑ i ∈ range n, (Fintype.card ι).choose i := by
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  exact sum_le_sum_of_subset fun i hi => mem_range.2 ((mem_Iic.1 hi).trans_lt h)

/-- **The Sauer–Shelah lemma for families closed under complements.** If the members of `𝒜` and
their complements shatter no set of `k + 2` elements, then `𝒜` has at most
`2 (C(n, 0) + ⋯ + C(n, k))` members. -/
theorem card_le_two_mul_sum_choose_of_vcDim_union_compls {k : ℕ}
    (h : (𝒜 ∪ 𝒜ᶜˢ).vcDim < k + 2) :
    #𝒜 ≤ 2 * ∑ i ∈ range (k + 1), (Fintype.card ι).choose i := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨x⟩⟩
  · have h1 : #𝒜 ≤ 1 := card_le_one.2 fun A _ B _ => Subsingleton.elim A B
    have h2 : 1 ≤ ∑ i ∈ range (k + 1), (Fintype.card ι).choose i := by
      rw [sum_range_succ']
      simp
    omega
  let ℬ : Finset (Finset ι) := {B ∈ 𝒜 ∪ 𝒜ᶜˢ | x ∉ B}
  have hmem : ∀ {B}, B ∈ ℬ ↔ (B ∈ 𝒜 ∨ Bᶜ ∈ 𝒜) ∧ x ∉ B := by
    intro B
    simp only [ℬ, mem_filter, mem_union, mem_compls]
  have hℬ : ℬ.vcDim < k + 1 := by
    refine (Finset.sup_lt_iff k.succ_pos).2 fun S hS => ?_
    rw [mem_shatterer] at hS
    have hxS : x ∉ S := fun hx => by
      obtain ⟨B, hB, hSB⟩ := hS (singleton_subset_iff.2 hx)
      have : x ∈ S ∩ B := hSB ▸ mem_singleton_self x
      exact (hmem.1 hB).2 (mem_inter.1 this).2
    have h2 : (𝒜 ∪ 𝒜ᶜˢ).Shatters (insert x S) := by
      intro A hA
      by_cases hxA : x ∈ A
      · obtain ⟨B, hB, hSB⟩ := hS (t := S \ A) sdiff_subset
        refine ⟨Bᶜ, ?_, ?_⟩
        · rcases (hmem.1 hB).1 with h | h
          · exact mem_union_right _ (by rwa [mem_compls, compl_compl])
          · exact mem_union_left _ h
        · ext z
          have hz : z ∈ S ∩ B ↔ z ∈ S \ A := by rw [hSB]
          rw [mem_inter, mem_sdiff] at hz
          rw [mem_inter, mem_insert, mem_compl]
          constructor
          · rintro ⟨rfl | hzS, hzB⟩
            · exact hxA
            · by_contra hzA
              exact hzB (hz.2 ⟨hzS, hzA⟩).2
          · intro hzA
            refine ⟨mem_insert.1 (hA hzA), fun hzB => ?_⟩
            rcases mem_insert.1 (hA hzA) with rfl | hzS
            · exact (hmem.1 hB).2 hzB
            · exact (hz.1 ⟨hzS, hzB⟩).2 hzA
      · obtain ⟨B, hB, hSB⟩ := hS ((subset_insert_iff_of_notMem hxA).1 hA)
        refine ⟨B, (mem_filter.1 hB).1, ?_⟩
        rw [insert_inter_of_notMem (hmem.1 hB).2, hSB]
    have h3 := h2.card_le_vcDim
    rw [card_insert_of_notMem hxS] at h3
    omega
  have h1 : #{B ∈ 𝒜 | x ∉ B} ≤ #ℬ := card_le_card fun B hB =>
    hmem.2 ⟨Or.inl (mem_filter.1 hB).1, (mem_filter.1 hB).2⟩
  have h2 : #{B ∈ 𝒜 | ¬ x ∉ B} ≤ #ℬ := card_le_card_of_injOn compl (fun B hB => by
    have hB := mem_filter.1 (mem_coe.1 hB)
    refine mem_coe.2 (hmem.2 ⟨Or.inr (by rw [compl_compl]; exact hB.1), ?_⟩)
    simpa using hB.2) compl_injective.injOn
  have h3 := card_le_sum_choose_of_vcDim_lt hℬ
  have h4 := card_filter_add_card_filter_not (s := 𝒜) (fun B => x ∉ B)
  omega

end TopComb.VCDimension
