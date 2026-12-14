module

public import TopComb.MassPartition.OddEquiparting

@[expose] public section

/-!
# arXiv:1509.02959, Theorems 1.4, 1.6 and Corollary 1.7: an odd number of equiparting matrices

`Δ(j, k)` is `TopComb.MassPartition.massDelta j k`, the least `d` such that any `j` masses in
`ℝ^d` (finite measures vanishing on affine hyperplanes) are equiparted by `k` affine hyperplanes;
`⌈(2^k − 1) j/k⌉` is `ramosBound j k`, the lower bound of Avis and Ramos; `numEquiparting j k d ℓ`
is the number of non-equivalent `ℓ`-equiparting matrices of Definition 1.1.

* `theorem_1_4`: for `k ≥ 3` and `j ≥ 1`, with `d = ⌈(2^k − 1) j/k⌉` and
  `ℓ = d k − (2^k − 1) j`, an odd number of `ℓ`-equiparting matrices gives `Δ(j, k) = d`. The
  library version `massDelta_eq_ramosBound_of_odd` holds for all `k ≥ 1`.
* `theorem_1_6`: `Δ(2, 3) = 5` and `Δ(4, 3) = 10`, from Proposition 4.8 and Enumeration 4.9.
* `corollary_1_7`: `4 ≤ Δ(1, 4) ≤ 5` and `8 ≤ Δ(2, 4) ≤ 10`, from `Δ(j, k + 1) ≤ Δ(2j, k)`.
-/

namespace HyperplaneEOT

open TopComb.MassPartition TopComb.GrayCode

/-- Theorem 1.4 of arXiv:1509.02959: let `k ≥ 3`, `j ≥ 1`, `d = ⌈(2^k − 1) j/k⌉` and
`ℓ = d k − (2^k − 1) j`. If the number of non-equivalent `ℓ`-equiparting matrices is odd, then
`Δ(j, k) = ⌈(2^k − 1) j/k⌉`. -/
theorem theorem_1_4 {j k : ℕ} (hk : 3 ≤ k) (hj : 1 ≤ j)
    (hodd : Odd (numEquiparting j k (ramosBound j k) (ramosBound j k * k - (2 ^ k - 1) * j))) :
    massDelta j k = ramosBound j k :=
  massDelta_eq_ramosBound_of_odd (by omega) hj hodd

/-- Theorem 1.6 of arXiv:1509.02959: `Δ(2, 3) = 5` and `Δ(4, 3) = 10`. -/
theorem theorem_1_6 : massDelta 2 3 = 5 ∧ massDelta 4 3 = 10 :=
  ⟨massDelta_two_three, massDelta_four_three⟩

/-- Corollary 1.7 of arXiv:1509.02959: `4 ≤ Δ(1, 4) ≤ 5` and `8 ≤ Δ(2, 4) ≤ 10`. -/
theorem corollary_1_7 :
    (4 ≤ massDelta 1 4 ∧ massDelta 1 4 ≤ 5) ∧ (8 ≤ massDelta 2 4 ∧ massDelta 2 4 ≤ 10) :=
  ⟨⟨four_le_massDelta_one_four, massDelta_one_four_le⟩,
    ⟨eight_le_massDelta_two_four, massDelta_two_four_le⟩⟩

end HyperplaneEOT
