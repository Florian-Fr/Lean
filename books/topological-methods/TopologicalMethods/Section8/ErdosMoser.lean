module

public import TopComb.PeckPosets.Overview
public import Mathlib.Basic.Real.Basic

/-!
# Section 8: the poset `M(n)` and the Erdős–Moser conjecture

A. Björner, *Topological methods*, Section 8, p. 1840. The chapter refers to Chapter 32 of the
Handbook for the definition of `M(n)` and for the statement of the conjecture. Here `M(n)` is
`DistinctParts n`, the set of the subsets of `{1, …, n}`; the element `i` of `Fin n` stands for the
number `i + 1`. The proofs use representations of `sl₂` in place of the hard Lefschetz theorem, as
in Proctor (1982). They are in `TopComb.PeckPosets`.
-/

public section

open Finset TopComb.PeckPosets TopComb.PeckPosets.DistinctParts

namespace TopologicalMethods

/-! ### The poset `M(n)` -/

/-- **Section 8, the order of `M(n)`** (p. 1840). Let `S` consist of the numbers `a₁ > ⋯ > a_s` and
`T` of the numbers `b₁ > ⋯ > b_t`. Then `S ≤ T` in `M(n)` if and only if `s ≤ t` and `aᵢ ≤ bᵢ` for
`1 ≤ i ≤ s`. -/
theorem section_8_order {n s t : ℕ} {a : Fin s → Fin n} {b : Fin t → Fin n} (ha : StrictAnti a)
    (hb : StrictAnti b) :
    ofParts (univ.image a) ≤ ofParts (univ.image b) ↔ ∃ h : s ≤ t, ∀ i, a i ≤ b (Fin.castLE h i) :=
  ofParts_image_le_iff ha hb

/-- **Section 8, the rank of `M(n)`** (p. 1840). The poset `M(n)` is graded by the sum of the
elements of a set, with the least element `∅` of rank `0` and the greatest element `{1, …, n}` of
rank `N = binom (n + 1) 2`. -/
theorem section_8_rank (n : ℕ) :
    (∀ S : DistinctParts n, S.rank = ∑ i ∈ S.parts, (i.val + 1)) ∧
    (∀ S T : DistinctParts n, S ⋖ T → T.rank = S.rank + 1) ∧
    (∀ S : DistinctParts n, ofParts ∅ ≤ S ∧ S ≤ ofParts univ) ∧
    (ofParts ∅ : DistinctParts n).rank = 0 ∧
    (ofParts univ : DistinctParts n).rank = (n + 1).choose 2 :=
  ⟨fun _ => rfl, fun _ _ h => rank_eq_of_covBy h, fun _ => ⟨bot_le, le_top⟩, rank_bot, rank_top⟩

/-- **Section 8, the linear mappings of `M(n)`** (p. 1840). Let `V_i` be the real vector space with
the elements of rank `i` of `M(n)` as a basis, a subspace of the functions on `M(n)`. There is a
linear mapping `φ` with the following properties. It maps `V_i` to `V_{i+1}`; if the coefficient of
`T` in `φ(S)` is not zero, then `T > S`; and for `0 ≤ i ≤ [N / 2]`, `N = binom (n + 1) 2`, the
composition `φ ∘ ⋯ ∘ φ` of `N - 2 i` mappings is a bijection of `V_i` with `V_{N-i}`. -/
theorem section_8_linear_mappings (n : ℕ) :
    ∃ φ : (DistinctParts n → ℝ) →ₗ[ℝ] (DistinctParts n → ℝ),
      (∀ S T, φ (Pi.single S 1) T ≠ 0 → S < T) ∧
      (∀ i, ∀ v ∈ rankSpace ℝ (rank : DistinctParts n → ℕ) i, φ v ∈ rankSpace ℝ rank (i + 1)) ∧
      ∀ i ≤ (n + 1).choose 2 / 2, Set.BijOn (φ ^ ((n + 1).choose 2 - 2 * i))
        (rankSpace ℝ (rank : DistinctParts n → ℕ) i)
        (rankSpace ℝ (rank : DistinctParts n → ℕ) ((n + 1).choose 2 - i)) := by
  have h := (isSlTwoPair ℝ n).hasLefschetzProperty
  refine ⟨Matrix.toLin' (raisingMatrix ℝ n), fun S T hST => ?_, fun i v hv => ?_,
    fun i hi => h.bijOn i (by omega)⟩
  · refine (h.isRankRaising S T ?_).1
    rwa [Matrix.toLin'_apply, Matrix.mulVec_single_one] at hST
  · simpa using toLin'_pow_mem h.rank_eq 1 hv

/-- **Section 8, the properties of `M(n)`** (p. 1840; R. P. Stanley, 1980). Let `p_i` be the number
of elements of rank `i` of `M(n)` and `N = binom (n + 1) 2`. Then

* `M(n)` is rank-symmetric: `p_i = p_{N-i}`;
* `M(n)` is rank-unimodal: `p_i ≤ p_{i+1}` for `i < N / 2`, and `p_i ≥ p_{i+1}` for
  `i ≥ (N - 1) / 2`;
* `M(n)` has the strong Sperner property: a union of `k` antichains has at most as many elements as
  some `k` ranks together. -/
theorem section_8_poset (n : ℕ) :
    (∀ i ≤ (n + 1).choose 2, rankNumber (rank : DistinctParts n → ℕ) i =
      rankNumber (rank : DistinctParts n → ℕ) ((n + 1).choose 2 - i)) ∧
    ((∀ i, 2 * i < (n + 1).choose 2 → rankNumber (rank : DistinctParts n → ℕ) i ≤
        rankNumber (rank : DistinctParts n → ℕ) (i + 1)) ∧
      ∀ i, (n + 1).choose 2 ≤ 2 * i + 1 → rankNumber (rank : DistinctParts n → ℕ) (i + 1) ≤
        rankNumber (rank : DistinctParts n → ℕ) i) ∧
    ∀ (k : ℕ) (F : Finset (DistinctParts n)),
      (∃ A : Fin k → Set (DistinctParts n), (∀ i, IsAntichain (· ≤ ·) (A i)) ∧
        (F : Set (DistinctParts n)) = ⋃ i, A i) →
      ∃ I : Finset ℕ, I.card = k ∧
        F.card ≤ ∑ i ∈ I, rankNumber (rank : DistinctParts n → ℕ) i := by
  have h := (isSlTwoPair ℚ n).hasLefschetzProperty
  exact ⟨h.isRankSymmetric, ⟨fun i hi => h.rankNumber_le_succ hi, fun i hi =>
    h.rankNumber_succ_le hi⟩, h.isPeck.isStronglySperner⟩

/-! ### The conjecture of Erdős and Moser -/

/-- **Section 8, the Erdős–Moser conjecture** (p. 1840; R. P. Stanley, 1980). Let `S` be a set of
`2 l + 1` real numbers. For every `α` the number of subsets of `S` with the sum `α` is at most the
number of subsets of `{-l, …, l}` with the sum `0`. -/
theorem section_8_erdos_moser {S : Finset ℝ} {l : ℕ} (hS : S.card = 2 * l + 1) (α : ℝ) :
    (S.powerset.filter fun T => ∑ x ∈ T, x = α).card ≤
      ((Icc (-(l : ℤ)) l).powerset.filter fun T => ∑ x ∈ T, x = 0).card :=
  subsetSumCount_le_symmetric hS α

/-- **Section 8, the Erdős–Moser conjecture for sets of any size** (p. 1840). Let `S` be a set of
`n + 1` real numbers, and let `I` be the set of the integers from `-⌊n / 2⌋` to `⌊(n + 1) / 2⌋`. For
every `α` the number of subsets of `S` with the sum `α` is at most the number of subsets of `I` with
the sum `⌊σ / 2⌋`, where `σ` is the sum of the elements of `I`. -/
theorem section_8_erdos_moser_any_size {S : Finset ℝ} {n : ℕ} (hS : S.card = n + 1) (α : ℝ) :
    (S.powerset.filter fun T => ∑ x ∈ T, x = α).card ≤
      ((Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ)).powerset.filter fun T => ∑ x ∈ T, x =
        (∑ x ∈ Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ), x) / 2).card :=
  subsetSumCount_le hS α

/-- **Section 8, the Erdős–Moser conjecture for positive numbers** (p. 1840; R. P. Stanley, 1980).
Let `S` be a set of `n` positive real numbers. For every `α` the number of subsets of `S` with the
sum `α` is at most the number of subsets of `{1, …, n}` with the sum `⌊n (n + 1) / 4⌋`. -/
theorem section_8_erdos_moser_positive {S : Finset ℝ} (hS : ∀ x ∈ S, 0 < x) (α : ℝ) :
    (S.powerset.filter fun T => ∑ x ∈ T, x = α).card ≤
      ((Icc 1 S.card).powerset.filter fun T => ∑ x ∈ T, x = S.card * (S.card + 1) / 4).card :=
  subsetSumCount_le_of_pos hS α

end TopologicalMethods
