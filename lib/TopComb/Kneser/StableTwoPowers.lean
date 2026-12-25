module

public import TopComb.Kneser.StableConjecture

@[expose] public section

/-!
# Sets stable for a power of two that divides the uniformity

If `2ᵃ` divides `r`, the `r`-uniform Kneser hypergraph of the `2ᵃ`-stable `k`-subsets of `[n]` has
the chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉` of the hypergraph of all `k`-subsets
(`TopComb.familyChromatic_stable_two_pow_of_dvd`). For `r = 2ᵃ` this is a theorem of Alon,
Drewnowski and Łuczak, and a product argument gives all multiples.

## References

* M. Alishahi, H. Hajiabolhassan, *On the chromatic number of general Kneser hypergraphs*,
  J. Combin. Theory Ser. B 115 (2015), 186–209, arXiv:1302.5394, Section 5.
-/

noncomputable section

namespace TopComb

/-- **Alishahi and Hajiabolhassan**: for `a, k ≥ 1`, `2ᵃ ∣ r` and `n ≥ rk` the `2ᵃ`-stable
`k`-subsets of `[n]` have `r`-uniform Kneser chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem familyChromatic_stable_two_pow_of_dvd {a r n k : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hdvd : 2 ^ a ∣ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable (2 ^ a) σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have h2 : 2 ≤ 2 ^ a := Nat.one_lt_two_pow (by omega)
  obtain ⟨q, hq⟩ := hdvd
  rw [Nat.mul_comm] at hq
  subst hq
  have h1 : StableKneserBound (2 ^ a) (2 ^ a) k :=
    stableKneserBound_of_familyChromatic h2 fun m hm => stableKneserConjecture_two_pow ha m k hk hm
  have h3 : StableKneserBound (q * 2 ^ a) (2 ^ a) k := by
    rcases (show q = 1 ∨ 2 ≤ q by
      rcases Nat.eq_zero_or_pos q with h | h
      · simp [h] at hr
      · omega) with rfl | hq
    · rwa [Nat.one_mul]
    · exact stableKneserBound_mul hq h2 hk h1
  exact familyChromatic_eq_of_subset_kSets (h2.trans (Nat.le_of_dvd hr (Nat.dvd_mul_left _ _))) hk
    hn (fun _ h => h.1) fun c hc => h3 n c hn hc

end TopComb
