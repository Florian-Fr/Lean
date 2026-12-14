module

public import TopComb.Tverberg.VanKampenFlores
public import TopComb.Tverberg.Constraints.RainbowComplex
public import TverbergCounterexamples.Results

@[expose] public section

/-!
# Sections 3–4 of arXiv:1510.07984

The topological Tverberg and generalized van Kampen–Flores theorems,
equivariant maps outside the prime-power case, and the resulting
counterexamples. Numbering follows the paper.

Theorem 3.4 uses the already proved Avvakumov–Karasev–Skopenkov construction
through `AdmissiblePrescribable.MWPos.Results.exists_srMap_PiK_SW`; the paper
instead factors through Özaydin's map from a finite classifying space.
Theorem 3.3 is the repository's proved Mabillard–Wagner criterion. Its
dimension hypothesis is an upper bound, slightly more general than the
equality in the paper.
-/

noncomputable section

open Finset TopComb

namespace TverbergViaConstraints

variable {r d N k : ℕ}

/-- `TverbergAt` at the affine threshold is the earlier package's
`TopTverberg` statement. -/
theorem tverbergAt_iff_topTverberg :
    TverbergAt r d ((r - 1) * (d + 1)) ↔ TverbergCounterexamples.TopTverberg r d :=
  Iff.rfl

/-- **Theorem 3.1** (Bárány–Shlosman–Szűcs and Özaydin, cited):
topological Tverberg holds for prime powers. -/
theorem theorem_3_1 (hpp : IsPrimePow r) (d : ℕ) :
    TverbergAt r d ((r - 1) * (d + 1)) :=
  tverbergAt_of_isPrimePow hpp le_rfl

/-- **Theorem 3.2** (Sarkaria and Volovikov): generalized van Kampen–Flores
with the sharp uniform skeleton bound in every dimension. -/
theorem theorem_3_2 (_hd : 1 ≤ d) (hpp : IsPrimePow r)
    (hk : (r - 1) * d ≤ r * k) :
    TopPrescribableAt r d ((r - 1) * (d + 2)) (fun _ => k) :=
  van_kampen_flores_general hpp hk

/-- **Theorem 3.3** (Mabillard–Wagner, cited), for finite complexes of
dimension at most `(r - 1)k`. -/
theorem theorem_3_3 (hr : 2 ≤ r) (hk : 3 ≤ k) (K : Cx N)
    (hK : ∀ σ ∈ K.faces, σ.card ≤ (r - 1) * k + 1) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (r * k) → ℝ,
      IsSrMap tupAct tupAct (TverbergCounterexamples.deletedProduct K) (SW r (r * k)) g) ↔
    ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ, ContinuousOn f K.space ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ :=
  TverbergCounterexamples.theorem_1 hr hk K hK

/-- **Theorem 3.4**: the deleted product admits the required equivariant
map for every multiplicity that is not a prime power. -/
theorem theorem_3_4 (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k)
    (K : Cx N) (hK : ∀ σ ∈ K.faces, σ.card ≤ (r - 1) * k + 1) :
    ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (r * k) → ℝ,
      IsSrMap tupAct tupAct (TverbergCounterexamples.deletedProduct K) (SW r (r * k)) g := by
  obtain ⟨g, hg⟩ := AdmissiblePrescribable.MWPos.Results.exists_srMap_PiK_SW
    (d := r * k) (dd := fun _ : Fin r => (r - 1) * k)
    (by omega) (by nlinarith) (Or.inr hnpp) (AKS.exists_srMap_offDiag_of_not_isPrimePow r) K
  rw [TverbergCounterexamples.PiK_eq_deletedProduct K hK] at hg
  exact ⟨g, hg⟩

/-- **Theorem 4.1**: every finite complex of dimension at most `(r - 1)k`
admits an almost `r`-embedding in `ℝ^(rk)` when `r` is not a prime power
and `k ≥ 3`. -/
theorem theorem_4_1 (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k)
    (K : Cx N) (hK : ∀ σ ∈ K.faces, σ.card ≤ (r - 1) * k + 1) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ, ContinuousOn f K.space ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ :=
  (theorem_3_3 (by omega) hk K hK).mp (theorem_3_4 hr hnpp hk K hK)

/-- **Theorem 4.2**: a counterexample to topological Tverberg in dimension
`rk + 1`, on the simplex of dimension `(r - 1)(rk + 2)`. -/
theorem theorem_4_2 (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k) :
    ∃ F : (Fin ((r - 1) * (r * k + 2) + 1) → ℝ) → Fin (r * k + 1) → ℝ,
      IsAlmostEmb r F :=
  TverbergCounterexamples.theorem_4 hr hnpp hk

/-- The dimension-reduction observation after Theorem 4.2. -/
theorem tverbergAt_of_succ
    (h : TverbergAt r (d + 1) ((r - 1) * (d + 1 + 1))) :
    TverbergAt r d ((r - 1) * (d + 1)) :=
  TverbergCounterexamples.remark_1 h

/-- Counterexamples exist in every dimension at least `3r + 1`. -/
theorem counterexamples_in_higher_dimensions (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r)
    (hd : 3 * r + 1 ≤ d) :
    ∃ F : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r F :=
  TverbergCounterexamples.remark_2 hr hnpp hd

/-- The smallest counterexample supplied by the paper's construction:
an almost `6`-embedding `Δ₁₀₀ → ℝ¹⁹`. -/
theorem counterexample_six_nineteen :
    ∃ F : (Fin 101 → ℝ) → Fin 19 → ℝ, IsAlmostEmb 6 F :=
  TverbergCounterexamples.remark_3

/-- Minimality within the construction with `d ≥ 3r + 1`. -/
theorem counterexample_six_nineteen_least (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r)
    (hd : 3 * r + 1 ≤ d) : 6 ≤ r ∧ 19 ≤ d ∧ 100 ≤ (r - 1) * (d + 1) :=
  TverbergCounterexamples.remark_3_least hr hnpp hd

/-- The topological Tverberg conjecture is false. -/
theorem not_topTverbergConjecture : ¬ TopComb.TopTverbergConjecture :=
  TverbergCounterexamples.not_topTverbergConjecture

/-! ## The colored counterexamples of Remark 4.3 -/

/-- **Remark 4.3**, in a stronger form allowing arbitrary color-class
sizes: with `(r - 1)k + 1` colors there is a continuous map on the rainbow
complex to `ℝ^(rk)` with no `r`-fold coincidence on disjoint rainbow faces.
Taking all classes to have `2r - 1` vertices is precisely the paper's
counterexample on `[2r - 1]^{*((r - 1)k + 1)}`. -/
theorem remark_4_3 (hr : 6 ≤ r) (hnpp : ¬ IsPrimePow r) (hk : 3 ≤ k)
    (col : Fin (N + 1) → Fin ((r - 1) * k + 1)) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ,
      ContinuousOn f (rainbowComplex col).space ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)),
        (∀ i, (σ i).Nonempty ∧ Set.InjOn col (σ i : Set (Fin (N + 1)))) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ :=
  theorem_4_1 hr hnpp hk (rainbowComplex col)
    (fun _ hσ => card_le_of_mem_rainbowComplex col hσ)

end TverbergViaConstraints
