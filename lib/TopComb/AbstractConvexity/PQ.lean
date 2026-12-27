module

public import TopComb.AbstractConvexity.WeakNets
public import TopComb.Piercing.PQFractionalHelly

/-!
# The (p, q)-theorem for convexity spaces

Let `m = colorfulHellyNumber r` and `p ≥ q ≥ m`. If among any `p` members of a finite family of
nonempty convex sets in a convexity space with Radon number at most `r` some `q` members have a
common point, then the family is pierced by a number of points that depends only on `p` and `r`.

* `TopComb.AbstractConvexity.exists_piercing_of_hasPQProperty_of_radonNumber_le`: **the
  (p, q)-theorem for convexity spaces**.

It follows from the fractional Helly theorem and the selection lemma for convexity spaces with the
method of N. Alon and D. J. Kleitman
(`TopComb.Piercing.HasFractionalHelly.exists_piercing_of_hasPQProperty`).

## References

* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
* N. Alon, D. J. Kleitman, *Piercing convex sets and the Hadwiger–Debrunner (p, q)-problem*,
  Adv. Math. 96 (1992), 103–112.
-/

@[expose] public section

open Finset
open TopComb.Piercing

namespace TopComb.AbstractConvexity

/-- **The (p, q)-theorem for convexity spaces** (Theorem 4.1 of arXiv:1903.01068, A. F. Holmsen,
D.-G. Lee). For all `r` and `p` there is a number `c` such that for all `q` with
`colorfulHellyNumber r ≤ q ≤ p` the following holds: if among any `p` members of a finite family of
nonempty convex sets in a convexity space with Radon number at most `r` some `q` members have a
common point, then at most `c` points meet all members of the family. -/
theorem exists_piercing_of_hasPQProperty_of_radonNumber_le (r p : ℕ) :
    ∃ c : ℕ, ∀ {q : ℕ}, colorfulHellyNumber r ≤ q → q ≤ p → ∀ {X ι : Type*} [Finite ι]
      {C : Convex.ClosureSpace X} {U : ι → Set X}, C.radonNumber 2 ≤ r →
      (∀ i, U i ∈ C.sets) → (∀ i, (U i).Nonempty) → HasPQProperty p q U →
      ∃ N : Finset X, #N ≤ c ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  rcases lt_or_ge r 2 with hr2 | hr2
  · -- the space is empty, and so is the family
    refine ⟨0, fun {q} _ _ {X ι} _ {C U} hr _ hne _ => ⟨∅, by simp, fun i => ?_⟩⟩
    have : Nonempty X := ⟨(hne i).some⟩
    have h2 := (C.two_le_radonNumber le_rfl).trans hr
    have : 2 ≤ r := by exact_mod_cast h2
    omega
  set m := colorfulHellyNumber r with hm
  have hm0 : 0 < m := colorfulHellyNumber_pos hr2
  rcases lt_or_ge p m with hmp | hmp
  · exact ⟨0, fun hq hqp => by omega⟩
  have hP : (0 : ℝ) < ((m - 1) * (p - 1) + 1).choose m := by
    refine Nat.cast_pos.2 (Nat.choose_pos ?_)
    rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
    · omega
    · have : (m - 1) * 1 ≤ (m - 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  obtain ⟨β, hβ, hF⟩ := exists_hasFractionalHelly_of_radonNumber_le hm.ge
    (α := 1 / (((m - 1) * (p - 1) + 1).choose m : ℝ)) (by positivity)
  obtain ⟨a, ha, c, hc, hS⟩ := exists_hasSelection_of_radonNumber_le r
  refine ⟨⌊((a : ℝ) / β) ^ a / c⌋₊, fun {q} hq hqp {X ι} _ {C U} hr hU hne h => ?_⟩
  obtain ⟨N, hN, hNU⟩ := (hF hr).exists_piercing_of_hasPQProperty hβ (hS hr) ha hc hm0 hq hqp hU
    hne h
  exact ⟨N, Nat.le_floor hN, hNU⟩

end TopComb.AbstractConvexity
