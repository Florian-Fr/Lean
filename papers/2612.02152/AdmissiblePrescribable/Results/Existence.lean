module

public import AdmissiblePrescribable.OnlyIf.CaseA
public import AdmissiblePrescribable.OnlyIf.CaseB
public import AdmissiblePrescribable.If.ToHocolim
public import TopComb.Prescribable.Defs

@[expose] public section

/-!
# Existence of equivariant maps on `Π_{N,r}^{d₁,…,d_r}` (Theorems 1.5 and 3.1)

**Theorem 3.1** (= Theorem 1.5) [paper]. If the balanced replacement satisfies
`d̂₁ + ⋯ + d̂_r < (r - 1)d`, then for every `N` there is an `𝔖_r`-map
`Π_{N,r}^{d₁,…,d_r} → S(W_r^{⊕d})`.

Proof: compose the map `Ψ : Π_{N,r}^{dd} → 𝓗` of Blueprint Prop. 8.1 (`psiH`, with `e = dd` and
`M = N`) with the Case A map `𝓗 → W_r^{⊕d} ∖ 0` (`exists_srMap_caseA`, the model-level
[paper, Lemma 3.4]), and normalize. This is the paper's route (Lemma 3.4 plus the map from
`Π` to `hocolim G`), with our join model `𝓗` of `hocolim G`.

The statement is slightly more general than the paper's: `dd` need not be sorted (`d̂` uses the
smallest entry), and `d ≥ 2` is not needed.

Companion (`exists_srMap_PiSet_SW_of_not_isPrimePow`): if `r` is not a prime power and `d ≥ 3`,
the same holds for every `dd`, via the Case B map (`exists_srMap_caseB`, which uses `AKSStatement`;
proved: `AKS.exists_srMap_offDiag_of_not_isPrimePow`).
In the paper this role is played by Özaydin's or AKS's existence theorems, case by case
(remarks after Theorems 4.3 and 7.2).

Both restrict to `Π_r(K)` for any complex `K` on the vertices of `Δ_N`; this is how the proof of
Theorem 7.2 applies Theorem 3.1 to an arbitrary `K`.
-/

noncomputable section

namespace AdmissiblePrescribable
open TopComb

open ToHocolim

variable {r d N : ℕ}

/-- The map `Ψ : Π_{N,r}^{dd} → 𝓗` (Blueprint Prop. 8.1, case `e = dd`). -/
theorem isSrMap_psiH_PiSet (hr : 1 ≤ r) (dd : Fin r → ℕ) :
    IsSrMap tupAct hAct (PiSet r N dd) (Hocolim r N dd) (psiH N dd) :=
  IsSrMap.of_continuous (continuous_psiH N dd)
    (fun _ hx => psiH_mem_Hocolim hr hx le_rfl fun _ hi => hi.le) (psiH_tupAct N dd)

/-- **Theorem 3.1** (= **Theorem 1.5**) [paper]. If `∑ d̂ᵢ < (r - 1)d`, there is an `𝔖_r`-map
`Π_{N,r}^{d₁,…,d_r} → S(W_r^{⊕d})`, for every `N`.

Superseded by `Final.theorem_1_5` (`Results/Final.lean`), the final form. -/
theorem theorem_3_1 (hr : 2 ≤ r) {dd : Fin r → ℕ} (hlt : ∑ i, dhat dd i < (r - 1) * d) :
    ∃ f, IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) f := by
  obtain ⟨F, hF⟩ := exists_srMap_caseA (N := N) hr hlt
  exact exists_srMap_SW_iff.2 ⟨F ∘ psiH N dd, hF.comp (isSrMap_psiH_PiSet (by omega) dd)⟩

/-- **Theorem 1.5** [paper] (identical to Theorem 3.1).

Superseded by `Final.theorem_1_5` (`Results/Final.lean`), the final form. -/
theorem theorem_1_5 (hr : 2 ≤ r) {dd : Fin r → ℕ} (hlt : ∑ i, dhat dd i < (r - 1) * d) :
    ∃ f, IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) f :=
  theorem_3_1 hr hlt

/-- If `r` is not a prime power and `d ≥ 3`, then (given `AKSStatement r`) there is an `𝔖_r`-map
`Π_{N,r}^{d₁,…,d_r} → S(W_r^{⊕d})` for every tuple and every `N`. -/
theorem exists_srMap_PiSet_SW_of_not_isPrimePow (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ)
    (hnpp : ¬ IsPrimePow r) (aks : AKSStatement r) :
    ∃ f, IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) f := by
  obtain ⟨F, hF⟩ := exists_srMap_caseB (N := N) hr hd dd hnpp aks
  exact exists_srMap_SW_iff.2 ⟨F ∘ psiH N dd, hF.comp (isSrMap_psiH_PiSet (by omega) dd)⟩

/-- The two existence results combined: an `𝔖_r`-map `Π_{N,r}^{dd} → S(W_r^{⊕d})` exists if
`∑ d̂ᵢ < (r - 1)d` or `r` is not a prime power. This is the existence input of the
counterexamples (Theorems 1.4, 4.2 and 7.2). -/
theorem exists_srMap_PiSet_SW (hr : 2 ≤ r) (hd : 3 ≤ d) {dd : Fin r → ℕ}
    (h : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r) (aks : AKSStatement r) :
    ∃ f, IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) f := by
  rcases h with hlt | hnpp
  · exact theorem_3_1 hr hlt
  · exact exists_srMap_PiSet_SW_of_not_isPrimePow hr hd dd hnpp aks

/-- Theorem 3.1 for a complex `K` on the vertices of `Δ_N`: restrict along `Π_r(K) ⊆ Π_r(Δ_N)`. -/
theorem theorem_3_1_cx (hr : 2 ≤ r) {dd : Fin r → ℕ} (hlt : ∑ i, dhat dd i < (r - 1) * d)
    (K : Cx N) : ∃ f, IsSrMap tupAct tupAct (PiK K dd) (SW r d) f := by
  obtain ⟨f, hf⟩ := theorem_3_1 (N := N) hr hlt
  exact ⟨f, hf.mono (PiK_subset K dd) subset_rfl⟩

/-- The combined existence result for a complex `K` on the vertices of `Δ_N`. -/
theorem exists_srMap_PiK_SW (hr : 2 ≤ r) (hd : 3 ≤ d) {dd : Fin r → ℕ}
    (h : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r) (aks : AKSStatement r) (K : Cx N) :
    ∃ f, IsSrMap tupAct tupAct (PiK K dd) (SW r d) f := by
  obtain ⟨f, hf⟩ := exists_srMap_PiSet_SW (N := N) hr hd h aks
  exact ⟨f, hf.mono (PiK_subset K dd) subset_rfl⟩

end AdmissiblePrescribable

end
