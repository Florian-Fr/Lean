module

public import TopComb.BorsukUlamForms.PartitionKneser

/-!
# Section 4: `j`-wise disjoint families

A. Björner, *Topological methods*, p. 1827; K. S. Sarkaria (1990).

The text says that Theorem 4.3 has a generalization with "j-wise disjoint" families of `n`-sets, and
it states no numbers. A family of `t` sets is `j`-wise disjoint if every `j` of them have no common
element. The sets need not be different: for `n = 1`, `k = 0`, `t = j = 3` and a set `X` with two
elements the inequality `(j - 1) |X| ≥ t n + (t - 1) k` holds, but `X` has only two subsets with one
element.

The statement here is the one of Sarkaria: the `n`-subsets of a set `X` with
`(j - 1) |X| ≥ t n + (t - 1) k` are partitioned into `k + 1` classes, and some class contains a
`j`-wise disjoint family of `t` sets. For `j = 2` this is Theorem 4.3. It is proved for all pairs
`(j, t)` with `j - 1 ≤ 2^{α₀} (p₁ - 1)^{α₁} ⋯ (p_m - 1)^{α_m}`, where
`t = 2^{α₀} p₁^{α₁} ⋯ p_m^{α_m}` with different odd primes `p_i`. This range contains all pairs
such that `t` has a prime factor `p ≥ j`, in particular all prime numbers `t ≥ j`, and all pairs
such that `t ≥ j` is a power of two. The other pairs with `3 ≤ j ≤ t` are not treated here; the
first one is `(j, t) = (6, 6)`. C. Lange and G. M. Ziegler (arXiv:math/0504607) discuss the
reduction to prime numbers `t` in this case.
-/

public section

open Finset TopComb.PartitionKneser

namespace TopologicalMethods

/-- **Section 4, the theorem of Sarkaria** (p. 1827), for `j - 1 ≤ multiplicityBound t`: let
`n, t, j ≥ 1` and let `X` be a finite set with `(j - 1) |X| ≥ t n + (t - 1) k`. If the `n`-subsets
of `X` are partitioned into `k + 1` classes, then some class contains a family of `t` sets, not
necessarily different, such that every `j` of them have no common element. The number
`multiplicityBound t` is `2^{α₀} (p₁ - 1)^{α₁} ⋯ (p_m - 1)^{α_m}` for
`t = 2^{α₀} p₁^{α₁} ⋯ p_m^{α_m}` with different odd primes `p_i`. -/
theorem section_4_sarkaria {X : Type*} [Fintype X] {n k t j : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hj : 1 ≤ j) (hjt : j - 1 ≤ multiplicityBound t)
    (hX : t * n + (t - 1) * k ≤ (j - 1) * Fintype.card X)
    (c : {A : Finset X // A.card = n} → Fin (k + 1)) :
    ∃ A : Fin t → {A : Finset X // A.card = n}, (∀ i i', c (A i) = c (A i')) ∧
      ∀ T : Finset (Fin t), T.card = j → ¬∃ x, ∀ i ∈ T, x ∈ (A i).1 :=
  exists_monochromatic_jwise ht hn hj hjt hX c

/-- **Section 4, the theorem of Sarkaria for numbers with a large prime factor** (p. 1827): the
statement holds if `t` has a prime factor `p ≥ j`, in particular for all prime numbers `t ≥ j`. -/
theorem section_4_sarkaria_prime_factor {X : Type*} [Fintype X] {n k t j p : ℕ} (hn : 1 ≤ n)
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hp : p.Prime) (hpt : p ∣ t) (hjp : j ≤ p)
    (hX : t * n + (t - 1) * k ≤ (j - 1) * Fintype.card X)
    (c : {A : Finset X // A.card = n} → Fin (k + 1)) :
    ∃ A : Fin t → {A : Finset X // A.card = n}, (∀ i i', c (A i) = c (A i')) ∧
      ∀ T : Finset (Fin t), T.card = j → ¬∃ x, ∀ i ∈ T, x ∈ (A i).1 :=
  section_4_sarkaria hn ht hj (sub_one_le_multiplicityBound ht hp hpt hjp) hX c

/-- **Section 4, the theorem of Sarkaria for powers of two** (p. 1827): the statement holds for
`t = 2ᵐ ≥ j`. -/
theorem section_4_sarkaria_two_pow {X : Type*} [Fintype X] {n k m j : ℕ} (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hjm : j ≤ 2 ^ m) (hX : 2 ^ m * n + (2 ^ m - 1) * k ≤ (j - 1) * Fintype.card X)
    (c : {A : Finset X // A.card = n} → Fin (k + 1)) :
    ∃ A : Fin (2 ^ m) → {A : Finset X // A.card = n}, (∀ i i', c (A i) = c (A i')) ∧
      ∀ T : Finset (Fin (2 ^ m)), T.card = j → ¬∃ x, ∀ i ∈ T, x ∈ (A i).1 :=
  section_4_sarkaria hn Nat.one_le_two_pow hj
    (by rw [multiplicityBound_two_pow]; omega) hX c

end TopologicalMethods
