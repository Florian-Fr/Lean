module

public import TopComb.AbstractConvexity.FractionalHelly
public import TopComb.AbstractConvexity.SelectionLemma

/-!
# Weak ε-nets for convexity spaces

For convexity spaces with Radon number at most `r` there are a selection lemma and weak ε-nets
whose number of points depends only on `r` and `ε`. Therefore the number of points that are needed
to meet all members of a finite family of convex sets is bounded by a power of its fractional
transversal number.

* `TopComb.AbstractConvexity.exists_hasSelection_of_radonNumber_le`: **the selection lemma**: for
  every family of `n ≥ a` points some point lies in at least `c C(n, a)` of the hulls of `a` of the
  points, where `a` and `c > 0` depend only on `r`.
* `TopComb.AbstractConvexity.exists_weakNet_of_radonNumber_le`: **weak ε-nets** with at most
  `c₁ / ε^c₂` points. This answers a question of B. Bukh.
* `TopComb.AbstractConvexity.exists_piercing_le_fractionalTransversalNumber`: **the transversal
  number of a finite family of convex sets is at most `c₁ (τ*)^c₂`**, for the fractional transversal
  number `τ*`.

The fractional Helly theorem for convexity spaces gives the selection lemma
(`TopComb.AbstractConvexity.PartitionBound.hasSelection`), and this gives weak nets by the greedy
choice of `TopComb.Piercing.HasSelection.exists_weakNet`.

## References

* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
* N. Alon, G. Kalai, J. Matoušek, R. Meshulam, *Transversal numbers for hypergraphs arising in
  geometry*, Adv. in Appl. Math. 29 (2002), 79–101.
* B. Bukh, *Radon partitions in convexity spaces*, arXiv:1009.2384.
-/

@[expose] public section

open Finset
open TopComb.Piercing

namespace TopComb.AbstractConvexity

/-- **The selection lemma for convexity spaces with bounded Radon number.** There are `a ≥ 1` and
`c > 0`, depending only on `r`, such that in every convexity space with Radon number at most `r` and
for every family of `n ≥ a` points some point lies in the hulls of at least `c C(n, a)` of the
subfamilies of `a` points. -/
theorem exists_hasSelection_of_radonNumber_le (r : ℕ) :
    ∃ a : ℕ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X},
      C.radonNumber 2 ≤ r → HasSelection C.sets a c := by
  set m := max (colorfulHellyNumber r) 1 with hm
  have hm0 : 0 < m := lt_max_of_lt_right one_pos
  set a := max r 1 ^ Nat.clog 2 m with ha
  have ha0 : 0 < a := pow_pos (lt_max_of_lt_right one_pos) _
  have hma : 0 < m * a := Nat.mul_pos hm0 ha0
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_radonNumber_le (le_max_left _ _ : _ ≤ m)
    (α := 1 / ((m * a : ℕ) : ℝ) ^ (m * a)) (by positivity)
  have hC : (0 : ℝ) < (m * a).choose a := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left a hm0)
  refine ⟨a, ha0, min β (1 / (m * a).choose a), lt_min hβ (by positivity), fun {X C} hr => ?_⟩
  exact (partitionBound_pow_clog (hr.trans (Nat.cast_le.2 (le_max_left r 1))) hm0).hasSelection
    hm0 (h hr)

/-- **Weak ε-nets for convexity spaces with bounded Radon number** (A. F. Holmsen, D.-G. Lee,
arXiv:1903.01068, equivalent form of Theorem 1.2; an answer to Question 3 of B. Bukh,
arXiv:1009.2384). There are constants `c₁ > 0` and `c₂`, depending only on `r`, such that for every
family of `n ≥ 1` points in a convexity space with Radon number at most `r` and every `ε > 0` there
is a set `N` of at most `c₁ / ε^c₂` points that meets every convex set which contains at least `ε n`
of the given points. -/
theorem exists_weakNet_of_radonNumber_le (r : ℕ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℕ, ∀ {X ι : Type*} [Fintype ι] [Nonempty ι]
      {C : Convex.ClosureSpace X}, C.radonNumber 2 ≤ r → ∀ (v : ι → X) {ε : ℝ}, 0 < ε →
      ∃ N : Finset X, (#N : ℝ) ≤ c₁ / ε ^ c₂ ∧
        ∀ A ∈ C.sets, ε * Fintype.card ι ≤ {i | v i ∈ A}.ncard → ∃ x ∈ N, x ∈ A := by
  obtain ⟨a, ha, c, hc, h⟩ := exists_hasSelection_of_radonNumber_le r
  refine ⟨a ^ a / c, by positivity, a, fun hr v ε hε => ?_⟩
  obtain ⟨N, hN, hNA⟩ := (h hr).exists_weakNet ha hc v hε
  refine ⟨N, hN.trans_eq ?_, hNA⟩
  rw [div_pow, div_right_comm]

/-- **Transversal numbers and fractional transversal numbers** (Theorem 1.2 of arXiv:1903.01068,
A. F. Holmsen, D.-G. Lee). There are constants `c₁ > 0` and `c₂`, depending only on `r`, such that
for every finite family of nonempty convex sets in a convexity space with Radon number at most `r`
at most `c₁ (τ*)^c₂` points meet all members, where `τ*` is the fractional transversal number of the
family. -/
theorem exists_piercing_le_fractionalTransversalNumber (r : ℕ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℕ, 0 < c₂ ∧ ∀ {X ι : Type*} [Finite ι]
      {C : Convex.ClosureSpace X} {U : ι → Set X}, C.radonNumber 2 ≤ r →
      (∀ i, U i ∈ C.sets) → (∀ i, (U i).Nonempty) →
      ∃ N : Finset X, (#N : ℝ) ≤ c₁ * fractionalTransversalNumber U ^ c₂ ∧
        ∀ i, ∃ x ∈ N, x ∈ U i := by
  obtain ⟨a, ha, c, hc, h⟩ := exists_hasSelection_of_radonNumber_le r
  exact ⟨a ^ a / c, by positivity, a, ha, fun hr hU hne =>
    (h hr).exists_piercing_le_fractionalTransversalNumber ha hc hU hne⟩

end TopComb.AbstractConvexity
