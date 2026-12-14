module

public import AdmissiblePrescribable.OnlyIf.CaseA
public import AdmissiblePrescribable.OnlyIf.CaseB
public import AdmissiblePrescribable.If.Main
public import TopComb.Prime.Ozaydin

@[expose] public section

/-!
# Theorem 1.3 of arXiv:2612.02152

The statements of the main theorem and its prime case (Blueprint Thm. 9.1, Cor. 9.3). All
definitions are in `AdmissiblePrescribable/Statement.lean`.

`theorem_1_3` is proved from Blueprint Props. 6.5, 7.1 and 8.5, with (OZ) and (AKS) as
hypotheses. `theorem_1_3_prime` discharges (OZ) by `ozaydinInput_of_prime` (Blueprint App. C, via
the simplicial Dold theorem of the vendored PaperLib); (AKS) is vacuous for primes.

Both inputs are proved for every `r`: (OZ) is `not_exists_srMap_of_isPrimePow`
(`TopComb/Volovikov/Ozaydin.lean`, from Volovikov's theorem) and (AKS) is
`AKS.exists_srMap_offDiag_of_not_isPrimePow` (`TopComb/AKS/General.lean`). `Final.theorem_1_3` and
`Final.theorem_1_3_bk` (`Results/Final.lean`) state Theorem 1.3 without them.
-/

namespace AdmissiblePrescribable
open TopComb

/-- **Theorem 1.3** [paper], Blueprint Thm. 9.1. Let `r ≥ 2`, `d ≥ 3`,
`0 ≤ d₁ ≤ ⋯ ≤ d_r ≤ d`, and `N ≥ r(d + 2)`. Assume the literature inputs (OZ) and (AKS). Then
there is no `𝔖_r`-map `hocolim(G) → S(W_r^{⊕d})` if and only if `dim hocolim(G) ≥ (r - 1)d` and
`r` is a prime power. -/
theorem theorem_1_3 {r d N : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N)
    (oz : OzaydinStatement r (d + 1)) (aks : AKSStatement r) :
    (¬ ∃ f, IsSrMap hAct tupAct (Hocolim r N dd) (SW r d) f) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) := by
  rw [exists_srMap_SW_iff, cellDim_eq_sum_dhat_of_le hle hN, Nat.cast_le]
  constructor
  · intro h
    by_contra hcon
    rcases not_and_or.1 hcon with hlt | hnpp
    · exact h (exists_srMap_caseA hr (not_le.1 hlt))
    · exact h (exists_srMap_caseB hr hd dd hnpp aks)
  · rintro ⟨hge, hpp⟩
    have hN' : (r - 1) * (d + 2) ≤ N :=
      (Nat.mul_le_mul_right (d + 2) (Nat.sub_le r 1)).trans hN
    exact not_exists_srMap_of_le_sum_dhat hr hmono hge hN' hpp oz

/-- **Theorem 1.3 for prime `r`, unconditional** (Blueprint Cor. 9.3): (OZ) is proved for primes
(Blueprint App. C), and (AKS) is vacuous. -/
theorem theorem_1_3_prime {p d N : ℕ} (hp : p.Prime) (hd : 3 ≤ d) (dd : Fin p → ℕ)
    (hmono : Monotone dd) (hle : ∀ i, dd i ≤ d) (hN : p * (d + 2) ≤ N) :
    (¬ ∃ f, IsSrMap hAct tupAct (Hocolim p N dd) (SW p d) f) ↔
      (((p - 1) * d : ℕ) ≤ cellDim p N dd) := by
  have h := theorem_1_3 hp.two_le hd dd hmono hle hN (ozaydinInput_of_prime hp (d + 1))
    (fun _ hnpp => absurd hp.isPrimePow hnpp)
  rw [h, and_iff_left hp.isPrimePow]

end AdmissiblePrescribable

end
