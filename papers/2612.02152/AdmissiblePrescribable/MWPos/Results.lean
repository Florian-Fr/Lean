module

public import AdmissiblePrescribable.Results.AKS
public import AdmissiblePrescribable.Results.CoreLemma
public import AdmissiblePrescribable.Results.Codim3Eq
public import AdmissiblePrescribable.Results.Existence
public import AdmissiblePrescribable.Results.MWSplit
public import AdmissiblePrescribable.Results.R5C4

@[expose] public section

/-!
# Aliases for the `Results/` endpoints of 2612.02152

Every use of an `AdmissiblePrescribable.Results.*` declaration by the MWPos bridge
(`AdmissiblePrescribable.MWPos`) and by `papers/1502.00947` goes through this file, as
`AdmissiblePrescribable.MWPos.Results.<name>`; when a name in `Results/` changes, only this file
needs an edit. Library declarations are named directly, as `TopComb` declarations.

The aliases are `abbrev`s for definitions (so they unfold to the originals) and `alias`es for
theorems. Each records the file it comes from.
-/

namespace AdmissiblePrescribable.MWPos.Results

open TopComb AdmissiblePrescribable

/-! ### Definitions -/

/-- `Codim2Inputs r d` (`Results/Codim2Cited.lean`): the cited inputs of the codimension-2 chain
of 2612.02152; `PLApproxStatement`, `ObstructionStatement`, `DifferenceCochainStatement` are proved
there, and the remaining cited input is C1 (`Codim2Inputs.of_C12`: C2, C4′, C5 are proved there). -/
abbrev Codim2Inputs (r d : ℕ) : Prop := AdmissiblePrescribable.Codim2Inputs r d

/-- `Results/Codim3.lean`: **Theorem 1.6 (a)** of 2612.02152, from `MWInput`. -/
alias theorem_1_6_a := AdmissiblePrescribable.theorem_1_6_a
/-- `Results/Codim3.lean`: **Theorem 4.2** of 2612.02152, from `MWInput`. -/
alias theorem_4_2 := AdmissiblePrescribable.theorem_4_2
/-- `Results/Codim3.lean`: **Theorem 1.4 (a)** of 2612.02152, from `MWInput` and `AKSStatement`. -/
alias theorem_1_4_a := AdmissiblePrescribable.theorem_1_4_a
/-- `Results/Codim3.lean`: **Theorem 1.2 (ii.a)** of 2612.02152, from `MWInput` and
`AKSStatement`. -/
alias theorem_1_2_ii_a := AdmissiblePrescribable.theorem_1_2_ii_a
/-- `Results/Codim3.lean`: **Theorem 4.3** of 2612.02152 (the deleted-product criterion of
Mabillard–Wagner/Skopenkov), from `MWInput`. -/
alias theorem_4_3 := AdmissiblePrescribable.theorem_4_3
/-- `Results/R5C4.lean`: `Codim2Inputs` from C1 (`SurgeryCone`) alone; C2 (`whitneyCone`), C4′
(`exists_pl_extension_into_ball`) and C5 (`exists_gpOn_approx_rel`) are proved in 2612.02152. -/
alias codim2Inputs_of_surgery := AdmissiblePrescribable.Codim2Inputs.of_C12
/-- `Results/Codim2Cited.lean`: Theorem 6.1 of 2612.02152 (global disjunction), from
`Codim2Inputs`. -/
alias globalDisjunction := AdmissiblePrescribable.Codim2Inputs.globalDisjunction
/-- `Results/AKS.lean`: Theorem 7.2 of 2612.02152 for `r` not a prime power, from `Codim2Inputs`
(AMSW's codimension-2 almost embeddings). -/
alias theorem_7_2_of_not_isPrimePow_cited_noAKS :=
  AdmissiblePrescribable.theorem_7_2_of_not_isPrimePow_cited_noAKS
/-- `Results/Codim3Eq.lean`: Theorem 4.3 of 2612.02152 for `∑ dᵢ = (r−1)d`, from
`Codim2Inputs`. -/
alias theorem_4_3_eq := AdmissiblePrescribable.theorem_4_3_eq
/-- `Results/Codim2Cited.lean`: `MWInput` from `Codim2Inputs` and `MWPosInput`. -/
alias mwInput_of_codim2Inputs := AdmissiblePrescribable.mwInput_of_codim2Inputs
/-- `Results/Existence.lean`: `𝔖_r`-maps `Π_r^{dd}(K) → S(W_r^{⊕d})` for `d ≥ 3`, in particular
for every `dd` when `r` is not a prime power (from `AKSStatement`). -/
alias exists_srMap_PiK_SW := AdmissiblePrescribable.exists_srMap_PiK_SW
/-- `Results/MWSplit.lean`: below the critical dimension, general position gives maps without
coincidences. -/
alias exists_noCoincidence_of_sum_lt := AdmissiblePrescribable.exists_noCoincidence_of_sum_lt

end AdmissiblePrescribable.MWPos.Results
