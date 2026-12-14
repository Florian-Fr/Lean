module

public import TopComb.Tverberg.Tverberg
public import TopComb.PLTop.Surgery.SAsm
public import AdmissiblePrescribable.MWPos.Results

@[expose] public section

/-!
# Counterexamples to the topological Tverberg conjecture, and the `w = 0` deleted-product criterion

* **AMSW, Thm 1.3 (a)** (`TverbergCounterexamples.amsw_almost_embedding`): if `k ≥ 2` and `r` is not a prime power,
  every finite simplicial complex is almost `r`-embeddable in `ℝ^{kr}` on its faces of dimension
  `≤ k(r−1)`; in particular every `k(r−1)`-complex is almost `r`-embeddable in `ℝ^{kr}`.
* **Counterexamples to the topological Tverberg conjecture**
  (`TverbergCounterexamples.exists_isAlmostEmb_of_not_isPrimePow`)
  [Frick 2015 for `d ≥ 3r+1`; AMSW, Thm 1.1 for `d ≥ 2r+1`]: if `r` is not a prime power and
  `d ≥ 2r + 1`, there is an almost `r`-embedding `Δ_{(d+1)(r−1)} → ℝ^d`; for example
  `Δ₇₀ → ℝ¹³` for `r = 6` (`TverbergCounterexamples.exists_isAlmostEmb_six_thirteen`). Hence
  `¬ TopComb.TopTverbergConjecture` (`TverbergCounterexamples.not_topTverbergConjecture_of_codimTwoPL`).
* **MW14, Thm 7** (`TverbergCounterexamples.mw14_deleted_product_criterion`) [Mabillard–Wagner, arXiv:1508.02349]:
  for `(r−1)d = rm` and `d − m ≥ 3`, an `m`-complex `K` admits a map to `ℝ^d` without `r`-Tverberg
  points iff there is an `𝔖_r`-map `K^{×r}_Δ → S^{d(r−1)−1}`.

## Route

All three are corollaries of the 2612.02152 project:
* AMSW Thm 1.3 (a) is `theorem_7_2_of_not_isPrimePow_cited_noAKS` with a constant tuple;
* the counterexamples add the constraint lemma (`TopComb.constraint_lemma'`) at `d = 2r + 1`, and
  Lovász's join step (`TopComb.exists_isAlmostEmb_add`) for larger `d` [AMSW, §1.1];
* MW14 Thm 7 is `theorem_4_3_eq` with a constant tuple.

## C1 and the type class `CodimTwoPL`

They use the PL inputs of 2612.02152's codimension-2 chain, all proved there: **C1** (`SurgeryCone`,
AMSW's surgery of intersection, `PLTop/Surgery/Statement.lean`; proved as `surgeryCone`,
`PLTop/Surgery/SAsm.lean`), C2 (`whitneyCone`), C4′ (`exists_pl_extension_into_ball`), C5
(`exists_gpOn_approx_rel`). Each result comes in two forms:
* `…_of_inputs`, with `Codim2Inputs r d` (2612.02152's own bundle) as an explicit hypothesis;
* the main form, with the type class `[TverbergCounterexamples.CodimTwoPL d]`, which holds C1 at `d`. The instance
  `TverbergCounterexamples.codimTwoPL` (from `surgeryCone`) provides it at every `d`, so every main form is
  unconditional, with no change to the statements.

The counterexamples need the inputs only at the single dimension `2r` (`12` for `r = 6`).

## References

* [AMSW] S. Avvakumov, I. Mabillard, A. Skopenkov, U. Wagner, *Eliminating higher-multiplicity
  intersections, III. Codimension 2*, arXiv:1511.03501 (Israel J. Math. 2021).
* [MW14] I. Mabillard, U. Wagner, *Eliminating higher-multiplicity intersections, I. A Whitney trick
  for Tverberg-type problems*, arXiv:1508.02349.
* F. Frick, *Counterexamples to the topological Tverberg conjecture*, Oberwolfach Rep. 12 (2015).
* [Sk16] A. Skopenkov, *A user's guide to the topological Tverberg conjecture*, arXiv:1605.05141.
-/

noncomputable section

open Finset TopComb AdmissiblePrescribable

namespace TverbergCounterexamples
open TopComb AdmissiblePrescribable.MWPos

variable {r : ℕ}

/-- The PL input **C1** of the 2612.02152 project at dimension `d` (`SurgeryCone d`,
`PLTop/Surgery/Statement.lean`): AMSW's surgery of intersection [AMSW, Lemma 2.1 (a)], strengthened.
Proved in 2612.02152 (`surgeryCone`, `PLTop/Surgery/SAsm.lean`), so the instance `codimTwoPL` below
holds at every `d`. The other PL inputs of its codimension-2 chain are proved there too: C2
(`whitneyCone`), C4′ (`exists_pl_extension_into_ball`), C5 (`exists_gpOn_approx_rel`). A type class,
so that the theorems stated with `[CodimTwoPL d]` are unconditional through that instance. -/
class CodimTwoPL (d : ℕ) : Prop where
  /-- C1: surgery of intersection [AMSW, Lemma 2.1 (a)], as stated in 2612.02152. -/
  surgery : SurgeryCone d

/-- **C1 holds at every `d`**: 2612.02152's `surgeryCone` (`PLTop/Surgery/SAsm.lean`). This makes
every theorem stated with `[CodimTwoPL d]` unconditional. -/
instance codimTwoPL (d : ℕ) : CodimTwoPL d :=
  ⟨surgeryCone d⟩

/-- The inputs bundle of 2612.02152 for any `r`, from C1 at `d` (C2, C4′, C5 are proved there:
`Codim2Inputs.of_C12`). -/
theorem CodimTwoPL.codim2Inputs (d r : ℕ) [h : CodimTwoPL d] : Results.Codim2Inputs r d :=
  Results.codim2Inputs_of_surgery h.surgery

/-- The smallest integer `≥ 2` that is not a prime power is `6`. -/
theorem six_le_of_not_isPrimePow (hr : 2 ≤ r) (h : ¬ IsPrimePow r) : 6 ≤ r := by
  by_contra hlt
  interval_cases r
  · exact h Nat.prime_two.isPrimePow
  · exact h Nat.prime_three.isPrimePow
  · exact h ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · exact h Nat.prime_five.isPrimePow

theorem not_isPrimePow_six : ¬ IsPrimePow 6 := by decide

/-! ### AMSW, Thm 1.3 (a) -/

/-- **AMSW, Thm 1.3 (a)**, from `Codim2Inputs r (kr)`: for `k ≥ 2` and `r` not a prime power,
every complex `K` has a map `|K| → ℝ^{kr}` mapping no `r` pairwise disjoint faces of dimension
`≤ k(r−1)` to a common point. -/
theorem amsw_almost_embedding_of_inputs {k N : ℕ} (h : Results.Codim2Inputs r (k * r))
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 2 ≤ k) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (k * r) → ℝ, ContinuousOn f K.space ∧
      NoCoincidence K (fun _ : Fin r => k * (r - 1)) f := by
  have h6 := six_le_of_not_isPrimePow hr hnpp
  refine Results.theorem_7_2_of_not_isPrimePow_cited_noAKS h hr hnpp (fun _ _ _ => le_rfl)
    (fun _ => ?_) ⟨⟨0, by omega⟩, ?_⟩ ?_ K
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  · nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega)]
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

/-- **AMSW, Thm 1.3 (a)** [AMSW, arXiv:1511.03501]: for `k ≥ 2` and `r` not a prime power, every
complex `K` has a map `|K| → ℝ^{kr}` mapping no `r` pairwise disjoint faces of dimension
`≤ k(r−1)` to a common point. For a `k(r−1)`-complex, that is an almost `r`-embedding. Depends on
C1 at `kr` (`CodimTwoPL (k * r)`). -/
theorem amsw_almost_embedding {k N : ℕ} [CodimTwoPL (k * r)] (hr : 2 ≤ r)
    (hnpp : ¬ IsPrimePow r) (hk : 2 ≤ k) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (k * r) → ℝ, ContinuousOn f K.space ∧
      NoCoincidence K (fun _ : Fin r => k * (r - 1)) f :=
  amsw_almost_embedding_of_inputs (CodimTwoPL.codim2Inputs _ r) hr hnpp hk K

/-! ### Counterexamples to the topological Tverberg conjecture -/

/-- **Counterexamples to the topological Tverberg conjecture** [AMSW, Thm 1.1], from
`Codim2Inputs r (2r)`: if `r` is not a prime power and `d ≥ 2r + 1`, there is an almost
`r`-embedding `Δ_{(r−1)(d+1)} → ℝ^d`. -/
theorem exists_isAlmostEmb_of_not_isPrimePow_of_inputs (h : Results.Codim2Inputs r (2 * r))
    (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r) {d : ℕ} (hd : 2 * r + 1 ≤ d) :
    ∃ f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r f := by
  have h6 := six_le_of_not_isPrimePow hr hnpp
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  -- the codimension-2 almost embedding of the `2r'`-skeleton [AMSW, Thm 1.3 (a), `k = 2`]
  obtain ⟨f, hf, hno⟩ := Results.theorem_7_2_of_not_isPrimePow_cited_noAKS h hr hnpp
    (dd := fun _ => 2 * r') (fun _ _ _ => le_rfl) (fun _ => by omega)
    ⟨⟨0, by omega⟩, by omega⟩ (by simp; ring) (Cx.full ((2 * r' + 2) * (r' + 1) - 2))
  rw [TopComb.Cx.full_space] at hf
  have hnot : ¬ TopPrescribableAt (r' + 1) (2 * (r' + 1)) ((2 * r' + 2) * (r' + 1) - 2)
      (fun _ => 2 * r') := fun hp => by
    obtain ⟨σ, hσ, hm⟩ := hp f hf
    exact hno σ hσ (fun i => (hσ.1 i).1) hm
  -- the constraint lemma: an almost embedding `Δ_{(2r+2)(r-1)} → ℝ^{2r+1}`
  obtain ⟨F, hF⟩ := exists_isAlmostEmb_of_eq
    (show (2 * r' + 2) * (r' + 1) - 2 = (r' + 1 - 1) * (2 * (r' + 1) + 1 + 1) by
      rw [show (2 * r' + 2) * (r' + 1) = r' * (2 * (r' + 1) + 1 + 1) + 2 by ring]; simp)
    (constraint_lemma' (r := r' + 1) (k := 2 * r') (d := 2 * (r' + 1)) (by omega) rfl hnot)
  -- the join steps
  obtain ⟨n, rfl⟩ : ∃ n, d = 2 * (r' + 1) + 1 + n := ⟨d - (2 * (r' + 1) + 1), by omega⟩
  exact exists_isAlmostEmb_add (by omega) ⟨F, hF⟩ n

/-- **Counterexamples to the topological Tverberg conjecture** [Frick 2015; AMSW, Thm 1.1]: if `r`
is not a prime power and `d ≥ 2r + 1`, there is an almost `r`-embedding `Δ_{(r−1)(d+1)} → ℝ^d`.
Depends on C1 at the single dimension `2r` (`CodimTwoPL (2 * r)`). -/
theorem exists_isAlmostEmb_of_not_isPrimePow [CodimTwoPL (2 * r)] (hr : 2 ≤ r)
    (hnpp : ¬ IsPrimePow r) {d : ℕ} (hd : 2 * r + 1 ≤ d) :
    ∃ f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r f :=
  exists_isAlmostEmb_of_not_isPrimePow_of_inputs (CodimTwoPL.codim2Inputs _ r) hr hnpp hd

set_option linter.concreteInstances false in
/-- **An almost `6`-embedding `Δ₇₀ → ℝ¹³`** [AMSW, Thm 1.1], the lowest-dimensional known
counterexample to the topological Tverberg conjecture [Sk16, §1.1]. Depends on C1 at
dimension `12`.

The linter `linter.concreteInstances` asks for a global instance instead of the local assumption
`[CodimTwoPL 12]`. The global instance exists (`codimTwoPL`, C1 at every `d`), so the theorem is
unconditional; the assumption keeps the dependence on C1 visible in the statement. -/
theorem exists_isAlmostEmb_six_thirteen [CodimTwoPL 12] :
    ∃ f : (Fin 71 → ℝ) → Fin 13 → ℝ, IsAlmostEmb 6 f :=
  exists_isAlmostEmb_of_not_isPrimePow (r := 6) (d := 13) (by norm_num) not_isPrimePow_six
    (by norm_num)

set_option linter.concreteInstances false in
/-- **The topological Tverberg conjecture is false** [Frick 2015; Mabillard–Wagner; AMSW]. Depends
on C1 at dimension `12`; the conjecture holds for prime powers
(`TopComb.topTverbergConjecture_of_isPrimePow`). See `TverbergCounterexamples.exists_isAlmostEmb_six_thirteen` for
the local instance assumption. -/
theorem not_topTverbergConjecture_of_codimTwoPL [CodimTwoPL 12] : ¬ TopTverbergConjecture := by
  intro h
  obtain ⟨f, hf, hno⟩ := exists_isAlmostEmb_six_thirteen
  obtain ⟨σ, hne, hdisj, hm⟩ := h 6 13 (by norm_num) (by norm_num) f hf
  exact hno σ hne hdisj hm

/-! ### MW14, Thm 7 -/

/-- **MW14, Thm 7**, from `Codim2Inputs r d`: for `(r−1)d = rm` and `d − m ≥ 3`, a complex `K`
whose faces have dimension `≤ m` admits `f : |K| → ℝ^d` without `r`-Tverberg points iff there is an
`𝔖_r`-map `K^{×r}_Δ = Π_r^{m,…,m}(K) → S(W_r^{⊕d})`. -/
theorem mw14_deleted_product_criterion_of_inputs {d m N : ℕ} (h : Results.Codim2Inputs r d)
    (hr : 2 ≤ r)
    (hm : (r - 1) * d = r * m) (hcod : m + 3 ≤ d) (K : Cx N)
    (_hK : ∀ σ ∈ K.faces, #σ ≤ m + 1) :
    (∃ g, IsSrMap tupAct tupAct (PiK K (fun _ : Fin r => m)) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧
        NoCoincidence K (fun _ : Fin r => m) f := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  refine Results.theorem_4_3_eq h hr (fun _ => ⟨?_, ?_⟩) ?_ K
  · nlinarith
  · nlinarith
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel]
    linarith

/-- **MW14, Thm 7** (sufficiency and necessity of the deleted-product criterion in codimension
`≥ 3`) [Mabillard–Wagner, arXiv:1508.02349]: for `(r−1)d = rm` and `d − m ≥ 3`, an `m`-complex `K`
admits `f : |K| → ℝ^d` without `r`-Tverberg points iff there is an `𝔖_r`-map
`K^{×r}_Δ → S^{d(r−1)−1}` (here `Π_r^{m,…,m}(K) → S(W_r^{⊕d})`). The hypothesis `hK` (`dim K ≤ m`)
records the classical statement; without it the result is the statement for the `m`-skeleton.
Depends on C1 at `d` (`CodimTwoPL d`). -/
theorem mw14_deleted_product_criterion {d m N : ℕ} [CodimTwoPL d] (hr : 2 ≤ r)
    (hm : (r - 1) * d = r * m) (hcod : m + 3 ≤ d) (K : Cx N) (hK : ∀ σ ∈ K.faces, #σ ≤ m + 1) :
    (∃ g, IsSrMap tupAct tupAct (PiK K (fun _ : Fin r => m)) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧
        NoCoincidence K (fun _ : Fin r => m) f :=
  mw14_deleted_product_criterion_of_inputs (CodimTwoPL.codim2Inputs d r) hr hm hcod K hK

end TverbergCounterexamples
