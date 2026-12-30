module

public import TopComb.ManyNeighborly.Counting
public import TopComb.SphereCounts.Exponents

/-!
# Unlabeled neighborly spheres

Remark 4.3 of I. Novik and H. Zheng, arXiv:2104.04476.
-/

@[expose] public section

open TopComb.ManyNeighborly Filter

namespace TopComb.SphereCounts

/-- A family of maximally neighborly PL spheres whose number of distinct
combinatorial types is exponential in `N^⌊(d−1)/2⌋` for fixed `d ≥ 5`. -/
theorem neighborly (d : ℕ) (hd : 5 ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∃ S, Family d N S ∧
      2 ^ (N ^ ((d-1)/2) / (2 * denominator d)) ≤ types N S := by
  have hc : 0 < denominator d := cost_pos
  filter_upwards [eventually_ge_atTop (2*d+4),
    eventually_ge_atTop ((8*denominator d+2)*(2*denominator d))] with N hn hn'
  obtain ⟨S,hS,h⟩ := labeled hd hn
  exact ⟨S,hS, types_lower hc (by omega) hn' S.finite_toSet (by simpa using h)⟩

end TopComb.SphereCounts
