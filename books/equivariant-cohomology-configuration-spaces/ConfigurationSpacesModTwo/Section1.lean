module

public import TopComb.ConfigurationCells.PlaneStability

/-!
# The mod-2 cohomology of the braid groups (Section 1.6)

Theorems 1.3 and 1.4, results of D. B. Fuks, *Cohomologies of the group COS mod 2* (1970). They are
stated for the spaces `F(ℝ²,n)/𝔖_n` of unordered configurations. The text also states them for the
braid groups `B_n`, with `H*(B_n; 𝔽₂) ≅ H*(F(ℝ²,n)/𝔖_n; 𝔽₂)`; this isomorphism is not used here.

* `theorem_1_3_1`: the dimension of `H^k(F(ℝ²,n)/𝔖_n; 𝔽₂)`;
* `theorem_1_3_2`: the group of degree `n - 1`;
* `theorem_1_4_1`, `theorem_1_4_2`: the map induced by adding a point.
-/

@[expose] public section

noncomputable section

open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.ConfigurationCells
open TopComb.Postnikov (pull)
open Module

namespace ConfigurationSpacesModTwo

/-- **Theorem 1.3 (1).** For `n ≥ 1` and `k ≥ 0` the dimension of `H^k(F(ℝ²,n)/𝔖_n; 𝔽₂)` is the
number of representations of `n` as a sum of `n - k` powers of 2, that is, the number of multisets
`{i₁, …, i_{n-k}}` of nonnegative integers with `n = 2^{i₁} + ⋯ + 2^{i_{n-k}}`. -/
theorem theorem_1_3_1 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    finrank F (H (UnorderedEuclidean 2 n) k) =
      Nat.card {s : Multiset ℕ // s.card = n - k ∧ n = (s.map (2 ^ ·)).sum} := by
  rw [finrank_plane]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by omega, h₁.symm⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₂.symm, ?_⟩⟩)
  rcases Nat.lt_or_ge k n with hk | hk
  · omega
  · -- for `k ≥ n` the sum would be empty
    rw [Nat.sub_eq_zero_of_le hk, Multiset.card_eq_zero] at h₁
    subst h₁
    rw [Multiset.map_zero, Multiset.sum_zero] at h₂
    omega

/-- **Theorem 1.3 (2).** For `n ≥ 1` the group `H^{n-1}(F(ℝ²,n)/𝔖_n; 𝔽₂)` does not vanish if and
only if `n` is a power of two. -/
theorem theorem_1_3_2 {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (H (UnorderedEuclidean 2 n) (n - 1)) ↔ ∃ e, n = 2 ^ e :=
  nontrivial_plane_iff hn

/-- **Theorem 1.4 (1)** for the spaces of configurations. The inclusion `B_n → B_{n+1}` is replaced
by the map `stabilize 2 n : F(ℝ²,n)/𝔖_n → F(ℝ²,n+1)/𝔖_{n+1}` that adds a point with a larger first
coordinate. The induced map in mod-2 cohomology is an epimorphism. -/
theorem theorem_1_4_1 {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    Function.Surjective (pull (stabilize 2 n) R i) :=
  pull_stabilize_surjective hn i

/-- **Theorem 1.4 (2)** for the spaces of configurations. If `n` is even, the map of
`theorem_1_4_1` is an isomorphism. -/
theorem theorem_1_4_2 {n : ℕ} (hn : 1 ≤ n) (he : Even n) (i : ℕ) :
    Function.Bijective (pull (stabilize 2 n) R i) :=
  pull_stabilize_bijective hn he i

end ConfigurationSpacesModTwo
