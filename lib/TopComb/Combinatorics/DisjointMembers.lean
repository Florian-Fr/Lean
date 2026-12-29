module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise disjoint members of large uniform families

Let `m s ≤ k`. A family that contains more than the fraction `(m - 1) / m` of all subsets with `s`
elements of a set with `k` elements has `m` pairwise disjoint members. The proof averages over the
images of `m` fixed disjoint sets under all permutations.

* `TopComb.card_filter_map_mem_mul_choose`: a random permutation moves a fixed set with `s` elements
  to a uniformly distributed set with `s` elements;
* `TopComb.exists_pairwise_disjoint_of_mul_choose_lt`: the disjoint members.
-/

@[expose] public section

open Finset Function

namespace TopComb

section Permutations

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The number of permutations that move the set `S` into a family `𝓑` of sets with `|S|` elements,
divided by the number of all permutations, is the proportion of `𝓑` among these sets. -/
theorem card_filter_map_mem_mul_choose (S : Finset β) {𝓑 : Finset (Finset β)}
    (h𝓑 : ∀ T ∈ 𝓑, #T = #S) :
    #{σ : Equiv.Perm β | S.map σ.toEmbedding ∈ 𝓑} * (Fintype.card β).choose #S =
      #𝓑 * Fintype.card (Equiv.Perm β) := by
  have h1 : ∀ T, #T = #S → #{σ : Equiv.Perm β | S.map σ.toEmbedding = T} =
      #{σ : Equiv.Perm β | S.map σ.toEmbedding = S} := fun T hT => by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hT.symm
    have h2 : ∀ σ : Equiv.Perm β, S.map (σ.trans τ).toEmbedding =
        (S.map σ.toEmbedding).map τ.toEmbedding := fun σ => by rw [map_map]; rfl
    symm
    refine card_bij (fun σ _ => σ.trans τ) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_) fun σ hσ => ?_
    · rw [mem_filter, h2, (mem_filter.1 hσ).2]
      exact ⟨mem_univ _, hτ⟩
    · ext x
      exact τ.injective (Equiv.congr_fun h x)
    · refine ⟨σ.trans τ.symm, mem_filter.2 ⟨mem_univ _, ?_⟩, by ext x; simp⟩
      refine map_injective τ.toEmbedding ?_
      rw [← h2, hτ, ← (mem_filter.1 hσ).2]
      congr 1
      ext x
      simp
  have h2 : ∀ 𝓒 : Finset (Finset β), (∀ T ∈ 𝓒, #T = #S) →
      #{σ : Equiv.Perm β | S.map σ.toEmbedding ∈ 𝓒} =
        #𝓒 * #{σ : Equiv.Perm β | S.map σ.toEmbedding = S} := fun 𝓒 h𝓒 => by
    have h3 := card_eq_sum_card_fiberwise (t := 𝓒)
      (s := {σ : Equiv.Perm β | S.map σ.toEmbedding ∈ 𝓒}) (f := fun σ => S.map σ.toEmbedding)
      fun σ hσ => (mem_filter.1 (mem_coe.1 hσ)).2
    rw [h3, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun T hT => ?_
    rw [← h1 T (h𝓒 T hT), filter_filter]
    exact congrArg card (filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩)
  have h3 := h2 (powersetCard #S univ) fun T hT => (mem_powersetCard.1 hT).2
  rw [filter_true_of_mem fun σ _ => mem_powersetCard_univ.2 (card_map _), card_univ,
    card_powersetCard, card_univ] at h3
  rw [h2 𝓑 h𝓑, h3]
  ring

private theorem exists_pairwise_disjoint_type {m s : ℕ} (hs : m * s ≤ Fintype.card β)
    {𝓑 : Finset (Finset β)} (h𝓑 : ∀ T ∈ 𝓑, #T = s)
    (hlt : (m - 1) * (Fintype.card β).choose s < m * #𝓑) :
    ∃ T : Fin m → Finset β, (∀ j, T j ∈ 𝓑) ∧ Pairwise (Disjoint on T) := by
  obtain ⟨g⟩ : Nonempty (Fin m × Fin s ↪ β) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let T : Fin m → Finset β := fun j => univ.map ⟨fun t => g (j, t), fun t t' h => by
    simpa using g.injective h⟩
  have hT : ∀ j, #(T j) = s := fun j => by simp [T]
  have hd : Pairwise (Disjoint on T) := fun j j' hj => disjoint_left.2 fun x hx hx' => by
    obtain ⟨t, -, rfl⟩ := mem_map.1 hx
    obtain ⟨t', -, h⟩ := mem_map.1 hx'
    exact hj (congrArg Prod.fst (g.injective h)).symm
  by_contra! hcon
  have h1 : ∀ σ : Equiv.Perm β, #{j | (T j).map σ.toEmbedding ∈ 𝓑} ≤ m - 1 := fun σ => by
    by_contra! h
    have h2 : ({j | (T j).map σ.toEmbedding ∈ 𝓑} : Finset (Fin m)) = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    refine hcon (fun j => (T j).map σ.toEmbedding) (fun j => ?_) fun j j' hj =>
      (disjoint_map _).2 (hd hj)
    exact (mem_filter.1 (h2.ge (mem_univ j))).2
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin m)))
    (t := (univ : Finset (Equiv.Perm β))) fun j σ => (T j).map σ.toEmbedding ∈ 𝓑
  simp only [bipartiteAbove, bipartiteBelow] at h2
  have h3 := congrArg (· * (Fintype.card β).choose s) h2
  simp only [sum_mul] at h3
  rw [sum_congr rfl fun j _ => by
    rw [← hT j, card_filter_map_mem_mul_choose (T j) fun U hU => (h𝓑 U hU).trans (hT j).symm],
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul] at h3
  have h4 : ∑ σ : Equiv.Perm β, #{j | (T j).map σ.toEmbedding ∈ 𝓑} ≤
      Fintype.card (Equiv.Perm β) * (m - 1) := by
    rw [← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun σ _ => h1 σ
  have h5 := Nat.mul_le_mul_right ((Fintype.card β).choose s) h4
  rw [← h3] at h5
  have h6 : 0 < Fintype.card (Equiv.Perm β) := Fintype.card_pos
  nlinarith [Nat.mul_lt_mul_of_pos_left hlt h6]

end Permutations

/-- **Disjoint members of large uniform families.** If `m s ≤ |A|` and a family `𝓑` of subsets of
`A` with `s` elements has more than `(m - 1) / m` times `C(|A|, s)` members, then it has `m`
pairwise disjoint members. -/
theorem exists_pairwise_disjoint_of_mul_choose_lt {α : Type*} [DecidableEq α] {A : Finset α}
    {m s : ℕ} (hs : m * s ≤ #A) {𝓑 : Finset (Finset α)} (h𝓑 : 𝓑 ⊆ A.powersetCard s)
    (hlt : (m - 1) * (#A).choose s < m * #𝓑) :
    ∃ T : Fin m → Finset α, (∀ j, T j ∈ 𝓑) ∧ Pairwise (Disjoint on T) := by
  let e : {x // x ∈ A} ↪ α := Embedding.subtype _
  let 𝓒 : Finset (Finset {x // x ∈ A}) := {S | S.map e ∈ 𝓑}
  have h1 : 𝓑 ⊆ 𝓒.map (mapEmbedding e).toEmbedding := fun T hT => by
    have hTA := (mem_powersetCard.1 (h𝓑 hT)).1
    have h2 : (T.subtype (· ∈ A)).map e = T := subtype_map_of_mem hTA
    exact mem_map.2 ⟨T.subtype (· ∈ A), mem_filter.2 ⟨mem_univ _, by rwa [h2]⟩, h2⟩
  have h2 : #𝓑 ≤ #𝓒 := (card_le_card h1).trans (card_map _).le
  obtain ⟨T, hT, hd⟩ := exists_pairwise_disjoint_type (𝓑 := 𝓒) (m := m) (s := s)
    (by simpa using hs)
    (fun S hS => by simpa using (mem_powersetCard.1 (h𝓑 (mem_filter.1 hS).2)).2)
    (by rw [Fintype.card_coe]; exact hlt.trans_le (Nat.mul_le_mul_left _ h2))
  exact ⟨fun j => (T j).map e, fun j => (mem_filter.1 (hT j)).2,
    fun j j' hj => (disjoint_map e).2 (hd hj)⟩

end TopComb
