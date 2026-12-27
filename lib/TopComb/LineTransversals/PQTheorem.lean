module

public import TopComb.LineTransversals.FractionalHelly
public import TopComb.LineTransversals.HyperplaneNets
public import TopComb.Piercing.PQFractionalHelly

/-!
# The (p, q)-theorem for line transversals in the plane

Let `p ≥ q ≥ 3`, and let a finite family of nonempty convex sets in the plane have the property that
among any `p` of the sets there are `q` sets that are met by a common line. Then there are at most
`C` lines such that every set is met by one of them, where `C` depends only on `p`.

* `TopComb.LineTransversals.exists_lines_of_hasPQProperty`: **the `(p, q)`-theorem for line
  transversals** of N. Alon and G. Kalai, with the bound `K C(2 p - 1, 3) ^ 2` for a constant `K`.

The proof follows the general scheme for such theorems. The fractional Helly theorem for line
transversals and the duality of linear programming give probability weights on finitely many lines
such that every set is met by lines of total weight at least `β = β(p) > 0`. A weak net for these
weights and for `ε = β` consists of `O(1 / β ^ 2)` lines and meets all sets.

## References

* N. Alon, G. Kalai, *Bounding the piercing number*, Discrete Comput. Geom. 13 (1995), 245–256.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 10.6.1.
-/

public section

open Finset Module

universe u

namespace TopComb.LineTransversals

open Piercing

/-- **The `(p, q)`-theorem for line transversals** (N. Alon, G. Kalai). There is a number `K` such
that for `p ≥ q ≥ 3` and for every finite family of nonempty convex sets in a space of dimension two
with the following property there are at most `K C(2 p - 1, 3) ^ 2` lines such that every set of the
family is met by one of them: among any `p` sets of the family there are `q` sets that are met by a
common line. -/
theorem exists_lines_of_hasPQProperty : ∃ K : ℝ, 0 < K ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], finrank ℝ E = 2 →
      ∀ {p q : ℕ}, 3 ≤ q → q ≤ p → ∀ {ι : Type*} [Finite ι] {W : ι → Set E},
        (∀ i, Convex ℝ (W i)) → (∀ i, (W i).Nonempty) →
          HasPQProperty p q (fun i => hyperplaneTransversals (W i)) →
            ∃ N : Finset (AffineSubspace ℝ E), (#N : ℝ) ≤ K * ((2 * p - 1).choose 3 : ℝ) ^ 2 ∧
              (∀ ℓ ∈ N, finrank ℝ ℓ.direction = 1) ∧
                ∀ i, ∃ ℓ ∈ N, ((ℓ : Set E) ∩ W i).Nonempty := by
  obtain ⟨K, hK, h⟩ := exists_hyperplaneNet_mass.{u} 2
  refine ⟨K * 12 ^ 2, by positivity, ?_⟩
  intro E _ _ hE p q hq hqp ι _ W hW hne hpq
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  set c : ℕ := (2 * p - 1).choose 3 with hc
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hα : (0 : ℝ) < 1 / c := by positivity
  have hF := hasFractionalHelly_hyperplaneTransversals hE hα
  have h1 : (3 - 1) * (p - 1) + 1 = 2 * p - 1 := by omega
  obtain ⟨w, hw, hw1, hwW⟩ := exists_forall_le_mass
    (U := fun i => hyperplaneTransversals (W i)) (β := 1 / c / 12) fun y hy =>
      HasFractionalHelly.exists_forall_le_load (𝓕 := hyperplaneTransversals '' {S | Convex ℝ S})
        (m := 3) (p := p) (by norm_num) (hq.trans hqp) (by positivity) (by rwa [h1])
        (fun i => ⟨W i, hW i, rfl⟩)
        (fun i => exists_mem_hyperplaneTransversals (by omega) (hne i)) (hpq.mono hq) hy
  obtain ⟨N, hN, hN1, hN2⟩ := h hE w hw hw1 (1 / c / 12) (by positivity)
  refine ⟨N, hN.trans_eq ?_, fun ℓ hℓ => by have := hN1 ℓ hℓ; omega, fun i => ?_⟩
  · field_simp
  · obtain ⟨ℓ, hℓ, hℓW⟩ := hN2 (W i) (hW i).isPreconnected (hwW i)
    exact ⟨ℓ, hℓ, hℓW.2⟩

end TopComb.LineTransversals
