module

public import AdmissiblePrescribable.Spaces.Hocolim
public import AdmissiblePrescribable.Results.Volovikov

@[expose] public section

/-!
# Theorem 1.3 for the paper's model of `hocolim(G)`

`theorem_1_3` and its variants are stated for the join model `Hocolim r N dd = X_{N,k₁} * Y`.
Here they are restated for the paper's Bousfield–Kan quotient model `HocolimG r N dd`
(`Spaces/BKModel.lean`), with `𝔖_r`-maps `hocolim G → S(W_r^{⊕d})` as continuous maps that commute
with `bkAct` and `tupAct`. The transfer is `exists_srMap_HocolimG_iff`, which rests on
Proposition A.1 (`HocolimG.homeomorph`, Blueprint App. A).

The dimension `cellDim r N dd` is that of the cell structure of `hocolim G = G(1̂) * Δ(Q_{≺1̂})`
(Blueprint D5).
-/

noncomputable section

namespace AdmissiblePrescribable
open TopComb

theorem le_succ_of_mul_add_two_le {r d N : ℕ} (hN : r * (d + 2) ≤ N) : r ≤ N + 1 :=
  le_trans (Nat.le_mul_of_pos_right r (by omega)) (hN.trans (Nat.le_succ N))

/-- **Theorem 1.3** [paper] for the paper's model of `hocolim(G)`, with (OZ) and (AKS) as
hypotheses.

Superseded by `Final.theorem_1_3_bk` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3_bk {r d N : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N)
    (oz : OzaydinStatement r (d + 1)) (aks : AKSStatement r) :
    (¬ ∃ f : HocolimG r N dd → (Fin r → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW r d) ∧
        ∀ π z, f (bkAct r N dd π z) = tupAct π (f z)) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) := by
  rw [exists_srMap_HocolimG_iff (by omega) (X_nonempty (le_succ_of_mul_add_two_le hN)) d]
  exact theorem_1_3 hr hd dd hmono hle hN oz aks

/-- **Theorem 1.3 for prime `r`**, unconditional, for the paper's model of `hocolim(G)`.

Superseded by `Final.theorem_1_3_bk` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3_prime_bk {p d N : ℕ} (hp : p.Prime) (hd : 3 ≤ d) (dd : Fin p → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : p * (d + 2) ≤ N) :
    (¬ ∃ f : HocolimG p N dd → (Fin p → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW p d) ∧
        ∀ π z, f (bkAct p N dd π z) = tupAct π (f z)) ↔
      (((p - 1) * d : ℕ) ≤ cellDim p N dd) := by
  rw [exists_srMap_HocolimG_iff hp.one_lt.le (X_nonempty (le_succ_of_mul_add_two_le hN)) d]
  exact theorem_1_3_prime hp hd dd hmono hle hN

/-- **Theorem 1.3 for `r` a prime power**, unconditional, for the paper's model of
`hocolim(G)`.

Superseded by `Final.theorem_1_3_bk` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3_primePow_bk {r d N : ℕ} (hr : IsPrimePow r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) :
    (¬ ∃ f : HocolimG r N dd → (Fin r → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW r d) ∧
        ∀ π z, f (bkAct r N dd π z) = tupAct π (f z)) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd) := by
  rw [exists_srMap_HocolimG_iff hr.one_lt.le (X_nonempty (le_succ_of_mul_add_two_le hN)) d]
  exact theorem_1_3_primePow hr hd dd hmono hle hN

/-- **Theorem 1.3** with `AKSStatement r` as the only input, for the paper's model of
`hocolim(G)`.

Superseded by `Final.theorem_1_3_bk` (`Results/Final.lean`), the final form. -/
theorem theorem_1_3'_bk {r d N : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) (aks : AKSStatement r) :
    (¬ ∃ f : HocolimG r N dd → (Fin r → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW r d) ∧
        ∀ π z, f (bkAct r N dd π z) = tupAct π (f z)) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) := by
  rw [exists_srMap_HocolimG_iff (by omega) (X_nonempty (le_succ_of_mul_add_two_le hN)) d]
  exact theorem_1_3' hr hd dd hmono hle hN aks

end AdmissiblePrescribable

end
