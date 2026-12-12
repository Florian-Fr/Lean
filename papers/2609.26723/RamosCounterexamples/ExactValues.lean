module

public import RamosCounterexamples.Results
public import TopComb.MassPartition.TestMap
public import TopComb.MassPartition.Projection
public import TopComb.MassPartition.TwoHyperplanes

/-!
# Exact equipartition dimensions and the Ramos conjecture

The upper bound of Corollary 1.2 of arXiv:2609.26723 is the bound `Δ(m,2) ≤ m + 2^{⌊log₂ m⌋}` of
Mani-Levitska, Vrećica and Živaljević, proved in the library from the Fadell–Husseini criterion for
products of spheres (`TopComb.MassPartition.equipartProp_mlvz`). With it, the least dimension
`Δ(m,2)` exists for `m ≥ 1`; `Delta2 m` is that number, and Corollary 1.2 becomes the equality
`Delta2 (2^s − 2) = 3·2^{s−1} − 2`. Hadwiger's `Δ(2,2) = 3` is a case of the library's
`TopComb.MassPartition.delta2_two_pow`. Ramos' conjecture for two hyperplanes, `Δ(m,2) = ⌈3m/2⌉`,
is the proposition `RamosConjectureTwo`; Theorem 1.1 refutes it for every `m = 4n − 2`, `n ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace RamosCounterexamples

open TopComb.MassPartition

/-- `Δ(m,2)`, the least dimension `d` in which every `m` absolutely continuous probability
measures on `ℝ^d` have a common equipartition by two affine hyperplanes: the library's
`TopComb.MassPartition.delta2`, `sInf {d | EquipartProp m d}`. The set is nonempty for `m ≥ 1`
(`equipartProp_delta2`). -/
abbrev Delta2 (m : ℕ) : ℕ := TopComb.MassPartition.delta2 m

/-- The equipartition property holds in dimension `Delta2 m`. -/
theorem equipartProp_delta2 {m : ℕ} (hm : 1 ≤ m) : EquipartProp m (Delta2 m) :=
  TopComb.MassPartition.equipartProp_delta2 hm

/-- `Delta2 m` is a threshold: the equipartition property holds in dimension `d` exactly when
`d ≥ Delta2 m`. -/
theorem equipartProp_iff_delta2_le {m d : ℕ} (hm : 1 ≤ m) :
    EquipartProp m d ↔ Delta2 m ≤ d :=
  TopComb.MassPartition.equipartProp_iff_delta2_le hm

/-- The bound `Δ(m,2) ≤ m + 2^{⌊log₂ m⌋}` of Mani-Levitska, Vrećica and Živaljević
(arXiv:math/0310377, Theorem 39), cited in arXiv:2609.26723. -/
theorem delta2_le_mlvz {m : ℕ} (hm : 1 ≤ m) : Delta2 m ≤ m + 2 ^ Nat.log 2 m :=
  Nat.sInf_le (equipartProp_mlvz hm)

/-- The upper bound of Corollary 1.2 of arXiv:2609.26723, `Δ(2^s−2,2) ≤ 3·2^{s−1}−2`. -/
theorem corollary_1_2_upper {s : ℕ} (hs : 3 ≤ s) :
    EquipartProp (2 ^ s - 2) (3 * 2 ^ (s - 1) - 2) := by
  have hp : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 4 ≤ 2 ^ (s - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ s - 1)
  have hlog : Nat.log 2 (2 ^ s - 2) = s - 1 := by
    rw [Nat.log_eq_iff (by omega)]
    constructor
    · omega
    · rw [show s - 1 + 1 = s by omega]; omega
  have h := equipartProp_mlvz (m := 2 ^ s - 2) (by omega)
  rwa [hlog, show 2 ^ s - 2 + 2 ^ (s - 1) = 3 * 2 ^ (s - 1) - 2 by omega] at h

/-- **Corollary 1.2 of arXiv:2609.26723**: `Δ(2^s−2,2) = 3·2^{s−1}−2` for every `s ≥ 3`. -/
theorem corollary_1_2 {s : ℕ} (hs : 3 ≤ s) : Delta2 (2 ^ s - 2) = 3 * 2 ^ (s - 1) - 2 := by
  have h8 : 8 ≤ 2 ^ s := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
  refine le_antisymm (Nat.sInf_le (corollary_1_2_upper hs)) ?_
  by_contra hlt
  exact corollary_1_2_lower hs _ (not_le.mp hlt) (equipartProp_delta2 (by omega))

/-- The first new exact value from Corollary 1.2 of arXiv:2609.26723: `Δ(6,2) = 10`. -/
theorem delta2_six : Delta2 6 = 10 := by
  simpa using corollary_1_2 (s := 3) le_rfl

/-- Hadwiger's value `Δ(2,2) = 3`, cited in arXiv:2609.26723 (Section 1): the case `s = 1` of
`TopComb.MassPartition.delta2_two_pow`. -/
theorem delta2_two : Delta2 2 = 3 :=
  delta2_two_pow (s := 1) le_rfl

/-- Theorem 1.1 of arXiv:2609.26723 for the number `Δ`: `Δ(4n−2,2) ≥ 6n−2`. -/
theorem theorem_1_1_delta2 {n : ℕ} (hn : 2 ≤ n) : 6 * n - 2 ≤ Delta2 (4 * n - 2) := by
  by_contra hlt
  exact theorem_1_1_delta hn _ (by omega) (equipartProp_delta2 (by omega))

/-- **Ramos' conjecture for two hyperplanes** (E. A. Ramos, 1996), as stated in arXiv:2609.26723:
`Δ(m,2) = ⌈3m/2⌉` for every `m`. -/
def RamosConjectureTwo : Prop :=
  ∀ m : ℕ, Delta2 m = ⌈(3 * m : ℚ) / 2⌉₊

/-- Ramos' conjecture for two hyperplanes fails for every `m = 4n − 2` with `n ≥ 2`
(arXiv:2609.26723, Theorem 1.1): `Δ(4n−2,2) ≥ 6n−2 > 6n−3 = ⌈3(4n−2)/2⌉`. -/
theorem delta2_ne_ramos {n : ℕ} (hn : 2 ≤ n) :
    Delta2 (4 * n - 2) ≠ ⌈(3 * (4 * n - 2 : ℕ) : ℚ) / 2⌉₊ := by
  have hceil : ⌈(3 * (4 * n - 2 : ℕ) : ℚ) / 2⌉₊ = 6 * n - 3 := by
    rw [show (3 * (4 * n - 2 : ℕ) : ℚ) / 2 = ((6 * n - 3 : ℕ) : ℚ) by
      push_cast [show 2 ≤ 4 * n by omega, show 3 ≤ 6 * n by omega]
      ring]
    exact Nat.ceil_natCast _
  rw [hceil]
  have := theorem_1_1_delta2 hn
  omega

/-- The paper's title: Ramos' conjecture for two hyperplanes is false (arXiv:2609.26723). -/
theorem not_ramosConjectureTwo : ¬ RamosConjectureTwo := fun h =>
  delta2_ne_ramos (le_refl 2) (h _)

end RamosCounterexamples
