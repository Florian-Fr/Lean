module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Preimage

/-!
# Sunflowers

A *sunflower*, or `Δ`-system, is a family of sets in which any two different members have the same
intersection, its *kernel*. A family of sets is `k`-sunflower-free if no `k` different members form
a sunflower.

* `TopComb.IsSunflower`, `TopComb.isSunflower_iff_exists_kernel`: sunflowers and their kernel;
* `TopComb.SunflowerFree k 𝓕`: no `k` members of `𝓕` form a sunflower;
* `TopComb.sunflowerFree_three_iff`: for `k = 3` this means that for any three different members
  some element lies in exactly two of them;
* `TopComb.maxSunflowerFree k n`: the largest number of members of a `k`-sunflower-free family of
  subsets of a set with `n` elements;
* `TopComb.SunflowerFree.card_le_maxSunflowerFree`: this number bounds the families on every set
  with at most `n` elements.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}

/-- A finite family of finite sets is a *sunflower*, or `Δ`-system, if the intersection of any two
different members is the same. -/
def IsSunflower (𝓢 : Finset (Finset α)) : Prop :=
  ∀ A ∈ 𝓢, ∀ B ∈ 𝓢, ∀ A' ∈ 𝓢, ∀ B' ∈ 𝓢, A ≠ B → A' ≠ B' → A ∩ B = A' ∩ B'

/-- A family is a sunflower if and only if it has a *kernel*: a set that is the intersection of any
two different members. -/
theorem isSunflower_iff_exists_kernel {𝓢 : Finset (Finset α)} :
    IsSunflower 𝓢 ↔ ∃ C, ∀ A ∈ 𝓢, ∀ B ∈ 𝓢, A ≠ B → A ∩ B = C := by
  constructor
  · intro h
    by_cases h0 : ∃ A ∈ 𝓢, ∃ B ∈ 𝓢, A ≠ B
    · obtain ⟨A, hA, B, hB, hAB⟩ := h0
      exact ⟨A ∩ B, fun A' hA' B' hB' h' => h A' hA' B' hB' A hA B hB h' hAB⟩
    · push Not at h0
      exact ⟨∅, fun A hA B hB h' => absurd (h0 A hA B hB) h'⟩
  · rintro ⟨C, hC⟩ A hA B hB A' hA' B' hB' h h'
    rw [hC A hA B hB h, hC A' hA' B' hB' h']

/-- A family of sets is `k`-*sunflower-free* if no `k` different members form a sunflower. -/
def SunflowerFree (k : ℕ) (𝓕 : Finset (Finset α)) : Prop :=
  ∀ 𝓢 ⊆ 𝓕, #𝓢 = k → ¬ IsSunflower 𝓢

/-- Subfamilies of sunflower-free families are sunflower-free. -/
theorem SunflowerFree.mono {𝓕 𝓖 : Finset (Finset α)} (h : SunflowerFree k 𝓕) (h' : 𝓖 ⊆ 𝓕) :
    SunflowerFree k 𝓖 :=
  fun 𝓢 hS => h 𝓢 (hS.trans h')

/-- A family without `3`-sunflowers: for any three different members some element lies in exactly
two of them. -/
theorem sunflowerFree_three_iff {𝓕 : Finset (Finset α)} :
    SunflowerFree 3 𝓕 ↔ ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∀ C ∈ 𝓕, A ≠ B → A ≠ C → B ≠ C →
      ∃ a, (a ∈ A ∧ a ∈ B ∧ a ∉ C) ∨ (a ∈ A ∧ a ∉ B ∧ a ∈ C) ∨ (a ∉ A ∧ a ∈ B ∧ a ∈ C) := by
  constructor
  · intro h A hA B hB C hC hAB hAC hBC
    by_contra! hcon
    refine h {A, B, C} (by simp [insert_subset_iff, hA, hB, hC])
      (card_eq_three.2 ⟨A, B, C, hAB, hAC, hBC, rfl⟩)
      (isSunflower_iff_exists_kernel.2 ⟨A ∩ B ∩ C, ?_⟩)
    have h1 : A ∩ B = A ∩ B ∩ C := by
      ext a; have := hcon a; simp only [mem_inter]; tauto
    have h2 : A ∩ C = A ∩ B ∩ C := by
      ext a; have := hcon a; simp only [mem_inter]; tauto
    have h3 : B ∩ C = A ∩ B ∩ C := by
      ext a; have := hcon a; simp only [mem_inter]; tauto
    simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) hne
    all_goals first | exact absurd rfl hne | assumption | rwa [inter_comm]
  · rintro h 𝓢 hS hc hsun
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.1 hc
    obtain ⟨D, hD⟩ := isSunflower_iff_exists_kernel.1 hsun
    have h1 := hD A (by simp) B (by simp) hAB
    have h2 := hD A (by simp) C (by simp) hAC
    have h3 := hD B (by simp) C (by simp) hBC
    obtain ⟨a, ha⟩ := h A (hS (by simp)) B (hS (by simp)) C (hS (by simp)) hAB hAC hBC
    have h1 := Finset.ext_iff.1 h1 a
    have h2 := Finset.ext_iff.1 h2 a
    have h3 := Finset.ext_iff.1 h3 a
    simp only [mem_inter] at h1 h2 h3
    tauto

/-- The image of a sunflower-free family under an injective map is sunflower-free. -/
theorem SunflowerFree.map {𝓕 : Finset (Finset α)} (h : SunflowerFree k 𝓕) (e : α ↪ β) :
    SunflowerFree k (𝓕.map (mapEmbedding e).toEmbedding) := by
  intro 𝓢 hS hc hsun
  obtain ⟨𝓣, hT, rfl⟩ := subset_map_iff.1 hS
  refine h 𝓣 hT (by simpa using hc) fun A hA B hB A' hA' B' hB' hne hne' => ?_
  have hm : ∀ {A}, A ∈ 𝓣 → A.map e ∈ 𝓣.map (mapEmbedding e).toEmbedding := fun {A} hA =>
    mem_map_of_mem (mapEmbedding e).toEmbedding hA
  have := hsun _ (hm hA) _ (hm hB) _ (hm hA') _ (hm hB')
    (fun h => hne (map_injective e h)) (fun h => hne' (map_injective e h))
  rwa [← map_inter, ← map_inter, map_inj] at this

open scoped Classical in
/-- The largest number of members of a `k`-sunflower-free family of subsets of `{1, …, n}`. -/
noncomputable def maxSunflowerFree (k n : ℕ) : ℕ :=
  ({𝓕 | SunflowerFree k 𝓕} : Finset (Finset (Finset (Fin n)))).sup card

/-- A `k`-sunflower-free family of subsets of a set with at most `n` elements has at most
`maxSunflowerFree k n` members. -/
theorem SunflowerFree.card_le_maxSunflowerFree [Fintype α] {𝓕 : Finset (Finset α)}
    (h : SunflowerFree k 𝓕) {n : ℕ} (hn : Fintype.card α ≤ n) : #𝓕 ≤ maxSunflowerFree k n := by
  classical
  obtain ⟨e⟩ : Nonempty (α ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  rw [← card_map (mapEmbedding e).toEmbedding]
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h.map e⟩)

/-- For `k ≥ 1` the maximum in the definition of `maxSunflowerFree` is attained. -/
theorem exists_card_eq_maxSunflowerFree (hk : k ≠ 0) (n : ℕ) :
    ∃ 𝓕 : Finset (Finset (Fin n)), SunflowerFree k 𝓕 ∧ #𝓕 = maxSunflowerFree k n := by
  classical
  obtain ⟨𝓕, h, h'⟩ := exists_mem_eq_sup
    ({𝓕 | SunflowerFree k 𝓕} : Finset (Finset (Finset (Fin n))))
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun 𝓢 hS hc => by simp_all⟩⟩ card
  exact ⟨𝓕, (mem_filter.1 h).2, h'.symm⟩

/-- An upper bound for all sunflower-free families of subsets of `{1, …, n}` is an upper bound for
`maxSunflowerFree k n`. -/
theorem maxSunflowerFree_le {n m : ℕ}
    (h : ∀ 𝓕 : Finset (Finset (Fin n)), SunflowerFree k 𝓕 → #𝓕 ≤ m) : maxSunflowerFree k n ≤ m := by
  classical
  exact Finset.sup_le fun 𝓕 h𝓕 => h 𝓕 (mem_filter.1 h𝓕).2

end TopComb
