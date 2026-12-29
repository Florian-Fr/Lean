module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Piercing.HadwigerDebrunner

/-!
# Chapter 10: The Hadwiger–Debrunner numbers in a special case

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.5, p. 256.

A family of sets satisfies the `(p, q)`-condition if among any `p` members there are `q` members
with a common point. The number `HD_d(p, q)` is the smallest number `k` such that every finite
family of nonempty convex sets in `ℝ^d` with the `(p, q)`-condition has a transversal of at most `k`
points.
-/

public section

open Finset Module TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **Exact values** (p. 256), a theorem of Hadwiger and Debrunner; also Exercise 10.5.2 (p. 259).
If `p ≥ q ≥ d + 1` and `p (d - 1) < (q - 1) d`, where `d ≥ 1`, then `HD_d(p, q) = p - q + 1`. The
families have at least `p` members, since a smaller family satisfies the `(p, q)`-condition for
trivial reasons. -/
theorem page_256_exact_values {d p q : ℕ} (hd : 1 ≤ d) (hq : d + 1 ≤ q) (hqp : q ≤ p)
    (hpq : p * (d - 1) < (q - 1) * d) :
    IsLeast {k : ℕ | ∀ n, p ≤ n → ∀ F : Fin n → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, Convex ℝ (F i)) → (∀ i, (F i).Nonempty) →
      (∀ s : Finset (Fin n), #s = p → ∃ t ⊆ s, #t = q ∧ (⋂ i ∈ t, F i).Nonempty) →
        ∃ N : Finset (EuclideanSpace ℝ (Fin d)), #N ≤ k ∧ ∀ i, ∃ x ∈ N, x ∈ F i}
      (p - q + 1) := by
  constructor
  · intro n hn F hF hne h
    exact exists_piercing_card_le_of_mul_lt hF hne (by simpa using hq) hqp (by simpa using hpq)
      (by simpa using hn) h
  · intro k hk
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
    obtain ⟨U, -, hU, hne, h, hN⟩ := exists_hasPQProperty_not_piercing hv (by omega) hqp le_rfl
    obtain ⟨N, hNk, hNU⟩ := hk p le_rfl U hU hne h
    exact (hN N hNU).trans hNk

end LecturesOnDiscreteGeometry
