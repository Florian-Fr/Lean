module

public import ZeroSumRamsey.Defect
public import ZeroSumRamsey.LinearBox

/-!
# The Erdős–Ginzburg–Ziv theorem for integers and for finite abelian groups

The integer version uses the cyclic theorem at modulus `n`. For the abelian version one may
forget the ordering in Olson's theorem. In both cases the selected finite set consists of
positions, so an input value can contribute more than once.
-/

@[expose] public section

open Finset

namespace ZeroSumRamsey

/-- The theorem in P. Erdős, A. Ginzburg and A. Ziv, *Theorem in the additive number theory*
(1961). Among `2n − 1` integers there are `n` whose sum is divisible by `n`. -/
theorem egz_integer {n : ℕ} (hn : 0 < n) (a : Fin (2 * n - 1) → ℤ) :
    ∃ s : Finset (Fin (2 * n - 1)), s.card = n ∧ (n : ℤ) ∣ ∑ i ∈ s, a i := by
  by_cases h : n = 1
  · subst n
    exact ⟨univ, by simp, by simp⟩
  obtain ⟨s, hs, hz⟩ := theorem_1_3_egz (show 2 ≤ n by omega) fun i => (a i : ZMod n)
  exact ⟨s, hs, by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]⟩

/-- The Erdős–Ginzburg–Ziv theorem for every finite abelian group of order `n`: among
`2n − 1` elements there are `n` whose product is one. It is obtained here from Olson's theorem
(Theorem 1.2 of arXiv:2310.17065) by forgetting the order of the factors. -/
theorem egz_commGroup {G : Type*} [CommGroup G] [Fintype G]
    (a : Fin (2 * Fintype.card G - 1) → G) :
    ∃ s : Finset (Fin (2 * Fintype.card G - 1)), s.card = Fintype.card G ∧ ∏ i ∈ s, a i = 1 := by
  obtain ⟨σ, hσ⟩ := theorem_1_2 a
  refine ⟨univ.map σ, by simp, ?_⟩
  rw [prod_map]
  rw [Fin.prod_ofFn] at hσ
  exact hσ

end ZeroSumRamsey
