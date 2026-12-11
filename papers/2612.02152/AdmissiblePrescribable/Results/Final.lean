module

public import AdmissiblePrescribable.Results.AKS
public import TopComb.PLTop.Surgery.SAsm
public import AdmissiblePrescribable.Results.TheoremC
public import AdmissiblePrescribable.Results.R5C4
public import AdmissiblePrescribable.Results.Balanced
public import AdmissiblePrescribable.Results.Cyclic
public import AdmissiblePrescribable.Results.OrbitCollapse
public import AdmissiblePrescribable.Results.Existence
public import AdmissiblePrescribable.Results.NonShellable
public import TopComb.Por.Main
public import AdmissiblePrescribable.Results.Affine
public import TopComb.Spaces.Constraint
public import AdmissiblePrescribable.If.Main

@[expose] public section

/-!
# The final results

One theorem per result of the paper (and Theorem C, which is not in the paper), in its strongest
form. The names live in the namespace `AdmissiblePrescribable.Final`.

Every statement below is proved from the standard axioms only. The general codimension-3 forms
of Theorems 4.3, 1.6 (a), 1.4 (a) and 1.2 (ii.a), and `mwInput`, are stated here with the
hypothesis `MWPosInput r d` (`TopComb/Prescribable/Inputs.lean`), Skopenkov's theorem
[arXiv:1704.00143v5, Thm. 4.1] in the case `∑ dᵢ > (r-1)d`, as `*_of_mwPosInput`. It is proved in
the library (`TopComb.mwPosInput`, `TopComb/MW/Main/LMLFinal.lean`), and the forms without it,
`Final.theorem_4_3`, `Final.theorem_1_6_a`, `Final.theorem_1_4_a`, `Final.theorem_1_2_ii_a` and
`Final.mwInput` are in `MWPos/LMLFinal.lean`: a module that imports both this file and the
library's proof of `MWPosInput` exceeds the memory-map limit of a default Linux system in
`leanchecker`. The cases with `∑ dᵢ = (r-1)d` are also stated here without it (`*_eq`).

The intermediate forms in `Results/` take as hypotheses some inputs that are proved elsewhere in
the project; their docstrings name the final form here.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

namespace Final

variable {r d N : ℕ}

/-! ### Theorem 6.1, Lemma 5.1, Corollary 5.2, `MWInput` -/

/-- **Theorem 6.1** (global disjunction), counting form, unconditionally. -/
theorem theorem_6_1 : GlobalDisjunction r d :=
  (Codim2Inputs.of_C12 (surgeryCone _)).globalDisjunction

/-- **Theorem 6.1** (global disjunction), unconditionally: the coincidences of the new map,
with their signs and image points, are those of the old map except `x` and `y`. -/
theorem theorem_6_1_stmt : GlobalDisjunctionStmt r d :=
  (Codim2Inputs.of_C12 (surgeryCone _)).globalDisjunctionStmt

/-- **Lemma 5.1** (finger moves), unconditionally. -/
theorem lemma_5_1 (r d : ℕ) : FingerMove r d :=
  fingerMove_unconditional r d

/-- **Corollary 5.2**, unconditionally. -/
theorem corollary_5_2 (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) {K : Cx N}
    (hK : ∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) (hfs : IsStrongGP K f)
    (hφ : IsEqCoboundary K dd d ((r - 1) * d - 1) (phi K dd f)) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd g ∧ IsStrongGP K g ∧ phi K dd g = 0 :=
  TopComb.corollary_5_2 (fingerMove_unconditional r d) hr hmono hdd hsum hK hf hfs
    hφ

/-- `MWInput` ([paper, Thm. 4.3, ⇐]) from `MWPosInput`. -/
theorem mwInput_of_mwPosInput (mwp : MWPosInput r d) : MWInput r d :=
  mwInput_of_codim2Inputs (Codim2Inputs.of_C12 (surgeryCone _)) mwp

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3** (join model of `hocolim(G)`), unconditionally. -/
theorem theorem_1_3 (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ) (hmono : Monotone dd)
    (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) :
    (¬ ∃ f, IsSrMap hAct tupAct (Hocolim r N dd) (SW r d) f) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) :=
  theorem_1_3_unconditional hr hd dd hmono hle hN

/-- **Theorem 1.3** for the paper's Bousfield–Kan model `HocolimG`, unconditionally. -/
theorem theorem_1_3_bk (hr : 2 ≤ r) (hd : 3 ≤ d) (dd : Fin r → ℕ) (hmono : Monotone dd)
    (hle : ∀ i, dd i ≤ d) (hN : r * (d + 2) ≤ N) :
    (¬ ∃ f : HocolimG r N dd → (Fin r → Fin d → ℝ), Continuous f ∧ (∀ z, f z ∈ SW r d) ∧
        ∀ π z, f (bkAct r N dd π z) = tupAct π (f z)) ↔
      (((r - 1) * d : ℕ) ≤ cellDim r N dd ∧ IsPrimePow r) :=
  theorem_1_3_unconditional_bk hr hd dd hmono hle hN

/-! ### Theorems 3.1 = 1.5, Theorem C, Theorems 4.1, 4.2 -/

/-- **Theorem 3.1 = 1.5**, unconditionally. -/
theorem theorem_1_5 (hr : 2 ≤ r) {dd : Fin r → ℕ} (hlt : ∑ i, dhat dd i < (r - 1) * d) :
    ∃ f, IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) f :=
  AdmissiblePrescribable.theorem_1_5 hr hlt

/-- **Theorem C** (not in the paper): `∑ d̂ᵢ < (r-1)d` gives a map `Δ_N → ℝ^d` with no `r`-fold
coincidence on pairwise disjoint faces of dimensions `dᵢ`, unconditionally. -/
theorem theorem_C {dd : Fin r → ℕ} (hhat : ∑ i, dhat dd i < (r - 1) * d) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  AdmissiblePrescribable.theorem_C hhat N

/-- **Theorem 4.1**, unconditionally. -/
theorem theorem_4_1 {dd : Fin r → ℕ} (h : TopPrescribable r d dd) (i : Fin r) :
    (r - 1) * (d - 1) ≤ r * dd i :=
  theorem_4_1' h i

/-- **Theorem 4.2**, unconditionally and without the range hypothesis (Theorem C). -/
theorem theorem_4_2 {dd : Fin r → ℕ} (hhat : ∑ i, dhat dd i < (r - 1) * d) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  theorem_4_2_noMW hhat N

/-! ### Theorem 4.3 = 1.6 (a) -/

/-- **Theorem 4.3** (the deleted-product criterion in codimension `≥ 3`), from `MWPosInput`. -/
theorem theorem_4_3_of_mwPosInput (mwp : MWPosInput r d) (hr : 2 ≤ r) (hd : 2 ≤ d)
    {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.theorem_4_3 (mwInput_of_mwPosInput mwp) hr hd hdd K

/-- **Theorem 4.3** for `∑ dᵢ = (r-1)d`, unconditionally. -/
theorem theorem_4_3_eq (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.theorem_4_3_eq (Codim2Inputs.of_C12 (surgeryCone _)) hr hdd hsum K

/-- **Theorem 4.3 / 1.6, "only if"**, unconditionally and with no dimension hypotheses. -/
theorem theorem_4_3_onlyIf (K : Cx N) (dd : Fin r → ℕ) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space) (hno : NoCoincidence K dd f) :
    ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  exists_srMap_of_noCoincidence K dd hf hno

/-- **Theorem 1.6 (a)**, from `MWPosInput`. -/
theorem theorem_1_6_a_of_mwPosInput (mwp : MWPosInput r d) (hr : 2 ≤ r)
    (hd : 5 ≤ d) {dd : Fin r → ℕ} (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.theorem_1_6_a (mwInput_of_mwPosInput mwp) hr hd hdd K

/-- **Theorem 1.6 (a)** for `∑ dᵢ = (r-1)d`, unconditionally (and for every `d`). -/
theorem theorem_1_6_a_eq (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d) (hsum : ∑ i, dd i = (r - 1) * d)
    (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  AdmissiblePrescribable.theorem_1_6_a_eq (Codim2Inputs.of_C12 (surgeryCone _)) hr hdd hsum K

/-! ### Theorems 7.1, 7.2 = 1.6 (b) and codimension 2 -/

/-- **Theorem 7.1**, unconditionally. -/
theorem theorem_7_1 (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g :=
  theorem_7_1_C12 (surgeryCone _) hr hmono hdd h3 hsum K

/-- **Theorem 1.6 (b)**, unconditionally. -/
theorem theorem_1_6_b (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_1_6_b_C12 (surgeryCone _) hr hd hmono hdd hsum K

/-- **Theorem 7.2** (unbalanced tuples), unconditionally. -/
theorem theorem_7_2 (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ TopComb.Balanced dd) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_7_2_cited (Codim2Inputs.of_C12 (surgeryCone _)) hr hmono hdd h3 hsum hunb K

/-- **Theorem 7.2** for `r` not a prime power (every tuple), unconditionally. -/
theorem theorem_7_2_of_not_isPrimePow (hr : 2 ≤ r)
    (hnpp : ¬ IsPrimePow r) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  theorem_7_2_of_not_isPrimePow_cited_noAKS (Codim2Inputs.of_C12 (surgeryCone _)) hr hnpp hmono hdd h3
    hsum K

/-! ### Theorems 1.2, 1.4 -/

/-- **Theorem 1.2 (i)**: `d̂` admissible and `r` a prime power ⇒ prescribable,
unconditionally. -/
theorem theorem_1_2_i {dd : Fin r → ℕ} (hhat : Admissible r d (dhat dd))
    (hpp : IsPrimePow r) : TopPrescribable r d dd :=
  theorem_1_2_i' hhat hpp

/-- **Theorem 1.2 (ii.a)**, "`d̂` not admissible" case, unconditionally and with no range
hypothesis (Theorem C). -/
theorem theorem_1_2_ii_a_dhat {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (h : ¬ Admissible r d (dhat dd)) : ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a_noMW hadm h

/-- **Theorem 1.2 (ii.a)**, from `MWPosInput`. -/
theorem theorem_1_2_ii_a_of_mwPosInput (mwp : MWPosInput r d) (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) : ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a_noAKS (mwInput_of_mwPosInput mwp) hr hadm hrange h

/-- **Theorem 1.2 (ii.a)** for `∑ dᵢ = (r-1)d`, unconditionally. -/
theorem theorem_1_2_ii_a_eq (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_a_eq_C12 (surgeryCone _) hr hadm hrange hsum h

/-- **Theorem 1.2 (ii.b)** (codimension 2), unconditionally. -/
theorem theorem_1_2_ii_b (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd :=
  theorem_1_2_ii_b_cited_noAKS (Codim2Inputs.of_C12 (surgeryCone _)) hr hadm hrange hsum h

/-- **Theorem 1.4 (a)**, "`d̂` not admissible" case, unconditionally and with no range
hypothesis (Theorem C). -/
theorem theorem_1_4_a_dhat {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (h : ¬ Admissible r d (dhat dd)) : ¬ TopPrescribable r d dd :=
  theorem_1_4_a_noMW hadm h

/-- **Theorem 1.4 (a)**, from `MWPosInput`. -/
theorem theorem_1_4_a_of_mwPosInput (mwp : MWPosInput r d) (hr : 2 ≤ r)
    (hd : 5 ≤ d) {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d) (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a_noAKS (mwInput_of_mwPosInput mwp) hr hd hadm hrange h

/-- **Theorem 1.4 (a)** for `∑ dᵢ = (r-1)d`, unconditionally. -/
theorem theorem_1_4_a_eq (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_a_eq_C12 (surgeryCone _) hr hd hadm hrange hsum h

/-- **Theorem 1.4 (b)** (codimension 2), unconditionally. -/
theorem theorem_1_4_b (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) : ¬ TopPrescribable r d dd :=
  theorem_1_4_b_cited_noAKS (Codim2Inputs.of_C12 (surgeryCone _)) hr hd hadm hrange hsum h

/-! ### The explicit counterexamples to the topological AP-conjecture

Each tuple is admissible and not topologically prescribable; `not_topAPConjecture_*` derives the
failure of Conjecture 1.5 from it. -/

/-- `(4, 6, 6)` is admissible for `r = 3`, `d = 8` and not topologically prescribable
(codimension 2; Theorem 1.4 (b), since `dhat (4, 6, 6) = (4, 5, 5)` is not admissible). -/
theorem counterexample_3_8 :
    Admissible 3 8 ![4, 6, 6] ∧ ¬ TopPrescribable 3 8 ![4, 6, 6] := by
  have hmono : Monotone (![4, 6, 6] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hadm : Admissible 3 8 ![4, 6, 6] := ⟨hmono, by decide, by simp [Fin.sum_univ_three]⟩
  have hk1 : k1 (![4, 6, 6] : Fin 3 → ℕ) = 4 := (k1_eq_of_monotone hmono (by norm_num)).trans rfl
  have hnot : ¬ Admissible 3 8 (dhat ![4, 6, 6]) := fun h => by
    have := h.2.2
    simp [Fin.sum_univ_three, dhat, hk1] at this
  exact ⟨hadm, theorem_1_4_b (by norm_num) (by norm_num) hadm (by decide)
    (by simp [Fin.sum_univ_three]) (Or.inr hnot)⟩

/-- `(12, 14, 14)` is admissible for `r = 3`, `d = 20` and not topologically prescribable
(Theorem 1.4 (b), since `dhat (12, 14, 14) = (12, 13, 13)` is not admissible). -/
theorem counterexample_3_20 :
    Admissible 3 20 ![12, 14, 14] ∧ ¬ TopPrescribable 3 20 ![12, 14, 14] := by
  have hmono : Monotone (![12, 14, 14] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hadm : Admissible 3 20 ![12, 14, 14] := ⟨hmono, by decide, by simp [Fin.sum_univ_three]⟩
  have hk1 : k1 (![12, 14, 14] : Fin 3 → ℕ) = 12 :=
    (k1_eq_of_monotone hmono (by norm_num)).trans rfl
  have hnot : ¬ Admissible 3 20 (dhat ![12, 14, 14]) := fun h => by
    have := h.2.2
    simp [Fin.sum_univ_three, dhat, hk1] at this
  exact ⟨hadm, theorem_1_4_b (by norm_num) (by norm_num) hadm (by decide)
    (by simp [Fin.sum_univ_three]) (Or.inr hnot)⟩

/-- `(15, 15, 15, 15, 15, 15)` is admissible for `r = 6`, `d = 18` and not topologically
prescribable (Theorem 1.4 (b), since `6` is not a prime power). -/
theorem counterexample_6_18 :
    Admissible 6 18 (fun _ => 15) ∧ ¬ TopPrescribable 6 18 (fun _ => 15) := by
  have hadm : Admissible 6 18 (fun _ => 15) := ⟨monotone_const, by decide, by simp⟩
  have hnpp : ¬ IsPrimePow 6 := fun h => by
    have := (Nat.Coprime.isPrimePow_dvd_mul (by norm_num : Nat.Coprime 2 3) h).1 (by norm_num)
    omega
  exact ⟨hadm, theorem_1_4_b (by norm_num) (by norm_num) hadm (by decide) (by simp)
    (Or.inl hnpp)⟩

/-- The AP-conjecture fails: `r = 3`, `d = 8`, `(4, 6, 6)` (`counterexample_3_8`). -/
theorem not_topAPConjecture_3_8 : ¬ TopAPConjecture := fun h =>
  counterexample_3_8.2 (h 3 8 _ (by norm_num) (by norm_num) counterexample_3_8.1)

/-- The AP-conjecture fails: `r = 3`, `d = 20`, `(12, 14, 14)` (`counterexample_3_20`). -/
theorem not_topAPConjecture_3_20 : ¬ TopAPConjecture := fun h =>
  counterexample_3_20.2 (h 3 20 _ (by norm_num) (by norm_num) counterexample_3_20.1)

/-- The AP-conjecture fails: `r = 6`, `d = 18`, `(15, …, 15)` (`counterexample_6_18`). -/
theorem not_topAPConjecture_6_18 : ¬ TopAPConjecture := fun h =>
  counterexample_6_18.2 (h 6 18 _ (by norm_num) (by norm_num) counterexample_6_18.1)

/-! ### Theorems 8.1, 8.4, Lemma 8.2, Corollary 8.3 -/

/-- **Theorem 8.1** (balanced tuples, `r` a prime power), unconditionally. -/
theorem theorem_8_1 (hpp : IsPrimePow r) {dd : Fin r → ℕ} (hbal : TopComb.Balanced dd)
    (hsum : (r - 1) * d ≤ ∑ i, dd i) : TopPrescribableAt r d ((r - 1) * (d + 2)) dd :=
  theorem_8_1_of_le' hpp hbal hsum

/-- **Lemma 8.2**, unconditionally. -/
theorem lemma_8_2 (hr : 2 ≤ r) :
    ∃ Φ : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin r → Fin 1 → ℝ,
      IsSrMap tupAct tupAct (J r ((r - 1) * (d + 2))) (W r 1) Φ ∧
      ∀ z ∈ J r ((r - 1) * (d + 2)),
        (Φ z = 0 ↔ z ∈ SigmaSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d))) :=
  AdmissiblePrescribable.lemma_8_2 hr

/-- **Corollary 8.3**, unconditionally. -/
theorem corollary_8_3 (hdr : d ≤ r) :
    TopPrescribable r d (fun i : Fin r => if (i : ℕ) < d then d - 1 else d) :=
  AdmissiblePrescribable.corollary_8_3 hdr

/-- **Theorem 8.4** (along the paper's route, from a non-prescribable tuple), unconditionally. -/
theorem theorem_8_4 (hr : IsPrimePow r) {dd : Fin r → ℕ} (hsum : ∑ i, dd i = (r - 1) * d)
    (h : ¬ TopPrescribable r d dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) :=
  theorem_8_4' hr hsum h N

/-- **Theorem 8.4** for every unbalanced tuple with `∑ dᵢ = (r-1)d`, unconditionally. -/
theorem theorem_8_4_unbalanced (hr : IsPrimePow r) {dd : Fin r → ℕ}
    (hsum : ∑ i, dd i = (r - 1) * d) (hunb : ¬ TopComb.Balanced dd) (N : ℕ) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (sigmaCx r N dd).Realization ∧
      ¬ TopologicalSpace.IsNConnected ((r - 1) * (d + 1) - 1) (SigmaSet r N dd) ∧
      ((r - 1) * (d + 1) ≤ N →
        (sigmaCx r N dd).toPreAbstractSimplicialComplex.IsPure ((r - 1) * (d + 1)) ∧
          ∀ k, ¬ (sigmaCx r N dd).IsShellable k) :=
  theorem_8_4_unbalanced' hr hsum hunb N

/-! ### Section 9 -/

/-- **Theorem 9.2** (affine prescribability), unconditionally. -/
theorem theorem_9_2 (hr : 2 ≤ r) {dd : Fin r → ℕ} (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) :
    ∃ M : ℕ, ∀ p : Fin M → Fin d → ℝ, ∃ X : Fin r → Finset (Fin M),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = dd i + 1) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin M)))).Nonempty :=
  theorem_9_2' hr hdd hsum

/-- **Theorem 9.2** for admissible tuples, unconditionally. -/
theorem theorem_9_2_admissible (hr : 2 ≤ r) {dd : Fin r → ℕ} (hadm : Admissible r d dd) :
    AffPrescribable r d dd :=
  theorem_9_2_admissible' hr hadm

/-- **Theorem 1.8 = 9.2**: the affine AP-conjecture holds. -/
theorem theorem_1_8 : AffAPConjecture :=
  theorem_1_8'

/-- **Theorem 9.4** (Soberón), unconditionally. -/
theorem theorem_9_4 {n : ℕ} (hr : 1 ≤ r) (hn : (r - 1) * d ≤ n)
    (p : Fin r → Fin (n + 1) → Fin d → ℝ) :
    ∃ x : Fin r → Fin r → Fin (n + 1) → ℝ, (∀ a, x a ∈ J r n) ∧
      (∀ a b v, ∑ i, x a i v = ∑ i, x b i v) ∧
      (∀ a b, a ≠ b → ∀ i v, x a i v = 0 ∨ x b i v = 0) ∧
      ∀ a b, joinAff p (x a) = joinAff p (x b) :=
  AdmissiblePrescribable.theorem_9_4 hr hn p

/-- **Theorem 9.5** (affine orbit collapsing), unconditionally. -/
theorem theorem_9_5 {n : ℕ} (hr : 1 ≤ r) (hn : (r - 1) * d ≤ n)
    (p : Fin r → Fin (n + 1) → Fin d → ℝ) : ∃ z ∈ J r n, CollapsesOrbit (joinAff p) z :=
  AdmissiblePrescribable.theorem_9_5 hr hn p

/-- **Theorem 9.7** (orbit collapsing for `r` prime), unconditionally. -/
theorem theorem_9_7 {n : ℕ} (hr : r.Prime) (hn : (r - 1) * d ≤ n)
    {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (J r n)) :
    ∃ z ∈ J r n, CollapsesOrbit f z :=
  AdmissiblePrescribable.theorem_9_7 hr hn hf

/-- **Theorem 9.8** (orbit collapsing fails for composite `r`), unconditionally. -/
theorem theorem_9_8 {n : ℕ} (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 3 ≤ d)
    (hn : n ≤ (r - 1) * d) :
    ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
      ∀ z ∈ J r n, ¬ CollapsesOrbit f z :=
  theorem_9_8' hr hnp hd hn

end Final

end AdmissiblePrescribable
