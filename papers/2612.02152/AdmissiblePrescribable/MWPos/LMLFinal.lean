module

public import TopComb.MW.Main.LMLFinal
public import TopComb.PLTop.Surgery.SAsm
public import AdmissiblePrescribable.Results.R5C4
public import AdmissiblePrescribable.Results.AKS

@[expose] public section

/-! # The final results in codimension at least 3

The library proves `MWPosInput r d` for all `r`, `d` (`TopComb.mwPosInput`,
`TopComb/MW/Main/LMLFinal.lean`, from LML(k) for every `k`). With it, the general
codimension-3 forms of Theorems 4.3, 1.6 (a), 1.4 (a) and 1.2 (ii.a) and the "if" direction of
Theorem 4.3 (`MWInput`) hold with exactly the paper's hypotheses. They complete the final results
of `Results/Final.lean`, in the same namespace `AdmissiblePrescribable.Final`; there they are
stated with the hypothesis `MWPosInput r d` (`*_of_mwPosInput`), and their proofs here are those
with `TopComb.mwPosInput r d` for it.

They are not in `Results/Final.lean` because a module importing both it and the library's proof
of `MWPosInput` exceeds the memory-map limit of a default Linux system (`vm.max_map_count` 65530)
when `leanchecker` replays it: this module imports only the parts of the paper it needs. -/

namespace AdmissiblePrescribable

open TopComb

namespace Final

variable {N : ℕ}

/-- `MWInput` ([paper, Thm. 4.3, ⇐]), unconditionally: `MWPosInput r d` is `TopComb.mwPosInput`
(`mwInput_of_mwPosInput` with it). -/
theorem mwInput (r d : ℕ) : MWInput r d :=
  mwInput_of_codim2Inputs (Codim2Inputs.of_C12 (surgeryCone _)) (TopComb.mwPosInput r d)

variable {r d : ℕ}

/-- **Theorem 4.3** (the deleted-product criterion in codimension `≥ 3`), unconditionally. -/
theorem theorem_4_3 (hr : 2 ≤ r) (hd : 2 ≤ d)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.theorem_4_3 (mwInput r d) hr hd hdd K

/-- **Theorem 1.6 (a)**, unconditionally. -/
theorem theorem_1_6_a (hr : 2 ≤ r)
    (hd : 5 ≤ d) {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.theorem_1_6_a (mwInput r d) hr hd hdd K

/-- **Theorem 1.2 (ii.a)**, unconditionally. -/
theorem theorem_1_2_ii_a (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) : ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a_noAKS (mwInput r d) hr hadm hrange h

/-- **Theorem 1.4 (a)**, unconditionally. -/
theorem theorem_1_4_a (hr : 2 ≤ r)
    (hd : 5 ≤ d) {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d) (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a_noAKS (mwInput r d) hr hd hadm hrange h

end Final

namespace MWPos

/-- The full Mabillard–Wagner criterion, including the zero-dimensional
intersection case supplied by the paper's cone construction. -/
theorem mwInput_all (r d : ℕ) : TopComb.MWInput r d :=
  Final.mwInput r d

end MWPos

end AdmissiblePrescribable
