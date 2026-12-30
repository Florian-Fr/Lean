module

public import TopComb.FacetTransversals.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Facets formed by pairs of equal length

Definition 3.5 of arXiv:2407.19693 uses `k` pairs in increasing order, each of the
same length `ℓ ∈ [1, s]`. In odd cardinality there is one further vertex within
distance `s` of the last pair. In either case the complement of the multiples of
`s + 1` meets every facet, giving the upper bound in Theorem 3.6.
-/

@[expose] public section

open Finset TopComb.HypergraphMatching

namespace TopComb.FacetTransversals

variable {n k s ℓ : ℕ} {A E T : Finset ℕ}

/-- Consecutive left endpoints of the pairs are more than `ℓ` apart. -/
def Separated (A : Finset ℕ) (ℓ : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → a + ℓ < b

/-- The union of the pairs `{a, a + ℓ}` for `a ∈ A`. -/
def pairs (A : Finset ℕ) (ℓ : ℕ) : Finset ℕ :=
  A ∪ A.image (· + ℓ)

theorem card_pairs (h : Separated A ℓ) (hℓ : 0 < ℓ) : #(pairs A ℓ) = 2 * #A := by
  have hd : Disjoint A (A.image (· + ℓ)) := by
    refine disjoint_left.2 fun x hx h' => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h'
    exact (lt_irrefl _ (h a ha _ hx (by omega)))
  rw [pairs, card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective ℓ),
    Nat.two_mul]

/-- Definition 3.5(1) of arXiv:2407.19693, the facets of size `2k` on `[1, n]`. -/
noncomputable def evenFacets (n k s : ℕ) : Finset (Finset ℕ) := by
  classical
  exact {E ∈ (Icc 1 n).powerset | ∃ ℓ ∈ Icc 1 s, ∃ A, #A = k ∧ Separated A ℓ ∧ E = pairs A ℓ}

theorem mem_evenFacets : E ∈ evenFacets n k s ↔
    E ⊆ Icc 1 n ∧ ∃ ℓ ∈ Icc 1 s, ∃ A, #A = k ∧ Separated A ℓ ∧ E = pairs A ℓ := by
  classical
  simp only [evenFacets, mem_filter, mem_powerset]

/-- Definition 3.5(2) of arXiv:2407.19693, the facets of size `2k + 1` on `[1, n]`.
The extra vertex `z` exceeds every vertex of the even facet and lies within distance
`s` of some vertex, equivalently of its largest vertex. -/
noncomputable def oddFacets (n k s : ℕ) : Finset (Finset ℕ) := by
  classical
  exact {E ∈ (Icc 1 n).powerset | ∃ F ∈ evenFacets n k s, ∃ z,
    (∀ x ∈ F, x < z) ∧ (∃ x ∈ F, z ≤ x + s) ∧ E = insert z F}

theorem mem_oddFacets : E ∈ oddFacets n k s ↔
    E ⊆ Icc 1 n ∧ ∃ F ∈ evenFacets n k s, ∃ z,
      (∀ x ∈ F, x < z) ∧ (∃ x ∈ F, z ≤ x + s) ∧ E = insert z F := by
  classical
  simp only [oddFacets, mem_filter, mem_powerset]

/-- Uniformity of the even family in Definition 3.5 of arXiv:2407.19693. -/
theorem uniform_evenFacets (n k s : ℕ) : Uniform (Icc 1 n) (2 * k) (evenFacets n k s) := by
  intro E hE
  obtain ⟨hsub, ℓ, hℓ, A, hA, hsep, rfl⟩ := mem_evenFacets.1 hE
  exact ⟨hsub, by rw [card_pairs hsep (mem_Icc.1 hℓ).1, hA]⟩

/-- Uniformity of the odd family in Definition 3.5 of arXiv:2407.19693. -/
theorem uniform_oddFacets (n k s : ℕ) : Uniform (Icc 1 n) (2 * k + 1) (oddFacets n k s) := by
  intro E hE
  obtain ⟨hsub, F, hF, z, hz, -, rfl⟩ := mem_oddFacets.1 hE
  have h : z ∉ F := fun h => lt_irrefl z (hz z h)
  exact ⟨hsub, by rw [card_insert_of_notMem h, (uniform_evenFacets _ _ _ _ hF).2]⟩

/-- The complement in `[1, n]` of the positive multiples of `s + 1`. -/
def periodicTransversal (n s : ℕ) : Finset ℕ :=
  Icc 1 n \ (Icc 1 (n / (s + 1))).image (fun j => (s + 1) * j)

/-- The cardinality in the last assertion of Theorem 3.6 of arXiv:2407.19693. -/
theorem card_periodicTransversal (n s : ℕ) :
    #(periodicTransversal n s) = n - n / (s + 1) := by
  have hsub : (Icc 1 (n / (s + 1))).image (fun j => (s + 1) * j) ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    obtain ⟨hj, hj'⟩ := mem_Icc.1 hj
    exact mem_Icc.2 ⟨Nat.mul_pos (by omega) hj,
      (Nat.mul_le_mul_left _ hj').trans (Nat.mul_div_le _ _)⟩
  rw [periodicTransversal, card_sdiff_of_subset hsub,
    card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
    Nat.card_Icc, Nat.card_Icc]
  simp

/-- A transversal for the even case of Theorem 3.6 of arXiv:2407.19693. -/
theorem isTransversal_evenFacets (n s : ℕ) (hk : 0 < k) :
    IsTransversal (Icc 1 n) (evenFacets n k s) (periodicTransversal n s) := by
  refine ⟨sdiff_subset, fun E hE => ?_⟩
  obtain ⟨hsub, ℓ, hℓ, A, hA, -, rfl⟩ := mem_evenFacets.1 hE
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #A by omega)
  by_contra h
  have hdvd : ∀ x ∈ pairs A ℓ, s + 1 ∣ x := by
    intro x hx
    by_contra hd
    refine h ⟨x, hx, mem_sdiff.2 ⟨hsub hx, fun h' => ?_⟩⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 h'
    exact hd ⟨j, rfl⟩
  have h₁ := hdvd a (mem_union.2 (.inl ha))
  have h₂ := hdvd (a + ℓ) (mem_union.2 (.inr (mem_image_of_mem (· + ℓ) ha)))
  obtain ⟨hl, hu⟩ := mem_Icc.1 hℓ
  have := Nat.le_of_dvd (show 0 < a + ℓ - a by omega) (Nat.dvd_sub h₂ h₁)
  omega

/-- A transversal for the odd case of Theorem 3.6 of arXiv:2407.19693. -/
theorem isTransversal_oddFacets (n s : ℕ) (hk : 0 < k) :
    IsTransversal (Icc 1 n) (oddFacets n k s) (periodicTransversal n s) := by
  refine ⟨sdiff_subset, fun E hE => ?_⟩
  obtain ⟨-, F, hF, z, -, -, rfl⟩ := mem_oddFacets.1 hE
  obtain ⟨x, hx, h⟩ := (isTransversal_evenFacets n s hk).2 F hF
  exact ⟨x, mem_insert_of_mem hx, h⟩

/-! ### Consecutive blocks and the vertex set -/

private theorem block_even {b : ℕ} (hb : 1 ≤ b) (hn : b + 2 * k ≤ n + 1) (hs : 0 < s) :
    Ico b (b + 2 * k) ∈ evenFacets n k s := by
  let A := (range k).image (fun i => b + 2 * i)
  refine mem_evenFacets.2 ⟨?_, 1, mem_Icc.2 ⟨le_rfl, hs⟩, A, ?_, ?_, ?_⟩
  · intro x hx
    have := mem_Ico.1 hx
    exact mem_Icc.2 (by omega)
  · unfold A
    rw [card_image_of_injective _ (by intro i j hij; dsimp only at hij; omega), card_range]
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    omega
  · ext x
    simp only [mem_Ico, pairs, A, mem_union, mem_image, mem_range]
    constructor
    · intro hx
      by_cases he : (x - b) % 2 = 0
      · exact .inl ⟨(x - b) / 2, by omega, by omega⟩
      · exact .inr ⟨x - 1, ⟨(x - b) / 2, by omega, by omega⟩, by omega⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩) <;> omega

private theorem block_odd {b : ℕ} (hb : 1 ≤ b) (hn : b + 2 * k ≤ n)
    (hk : 0 < k) (hs : 0 < s) : Ico b (b + 2 * k + 1) ∈ oddFacets n k s := by
  refine mem_oddFacets.2 ⟨?_, _, block_even hb (by omega : b + 2 * k ≤ n + 1) hs,
    b + 2 * k, fun _ hx => (mem_Ico.1 hx).2, ?_, ?_⟩
  · intro x hx
    have := mem_Ico.1 hx
    exact mem_Icc.2 (by omega)
  · exact ⟨b + 2 * k - 1, mem_Ico.2 (by omega), by omega⟩
  · ext x
    simp only [mem_insert, mem_Ico]
    omega

/-- The even family of Definition 3.5 of arXiv:2407.19693 uses every vertex of `[1, n]`
when `n ≥ 2k` and `s ≥ 1`. -/
theorem exists_evenFacet_mem (hn : 2 * k ≤ n) (hk : 0 < k) (hs : 0 < s)
    {x : ℕ} (hx : x ∈ Icc 1 n) : ∃ E ∈ evenFacets n k s, x ∈ E := by
  have := mem_Icc.1 hx
  let b := min x (n + 1 - 2 * k)
  exact ⟨_, block_even (by unfold b; omega : 1 ≤ b) (by unfold b; omega) hs,
    mem_Ico.2 (by unfold b; omega)⟩

/-- The odd family of Definition 3.5 of arXiv:2407.19693 uses every vertex of `[1, n]`
when `n ≥ 2k + 1` and `s ≥ 1`. -/
theorem exists_oddFacet_mem (hn : 2 * k + 1 ≤ n) (hk : 0 < k) (hs : 0 < s)
    {x : ℕ} (hx : x ∈ Icc 1 n) : ∃ E ∈ oddFacets n k s, x ∈ E := by
  have := mem_Icc.1 hx
  let b := min x (n - 2 * k)
  exact ⟨_, block_odd (by unfold b; omega : 1 ≤ b) (by unfold b; omega) hk hs,
    mem_Ico.2 (by unfold b; omega)⟩

end TopComb.FacetTransversals
