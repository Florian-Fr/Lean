module

public import TopComb.PL.Moves
public import TverbergCounterexamples.Counterexample

@[expose] public section

/-!
# ℤ-almost embeddings are almost embeddings (AMSW, Thm 1.5)

[AMSW, Thm 1.5]: if `k ≥ 2`, `k + r ≥ 5`, and a finite `k(r−1)`-dimensional complex `K` is
**ℤ-almost `r`-embeddable** in `ℝ^{kr}`, then it is almost `r`-embeddable in `ℝ^{kr}`
(`TverbergCounterexamples.amsw_almost_embedding_of_integer`). A general-position PL map `f : |K| → ℝ^{kr}` is a
ℤ-almost `r`-embedding if the algebraic intersection number `fσ₁ · ⋯ · fσ_r` vanishes for all
pairwise disjoint simplices `σ₁, …, σ_r`; equivalently, the intersection cocycle `φ_f` vanishes.

## Route

This is the repeated cancellation of pairs of `r`-fold points of opposite signs by the Global
Disjunction Theorem [AMSW, Thm 1.11 (a), (b)], which in 2612.02152 is Theorem 6.1
(`GlobalDisjunction`, proved there from C1); the iteration is
`exists_noCoincidence_of_phi_eq_zero` (2612.02152, `PL/Moves.lean`).

## Conventions (argued here, not machine-checked)

* "General position" is 2612.02152's `IsGP K dd f ∧ IsStrongGP K f` (PL on `K`, transverse
  `r`-fold points, and the dimension bounds of all multiple-point sets), the hypothesis of its
  Theorem 6.1. AMSW's "general position PL map" is the standard notion, which (we believe, as
  in 2612.02152's Thm 6.1) includes these bounds.
* Intersection numbers are 2612.02152's `interNum f σ = ∑_x localSign f σ x`. AMSW orient each
  simplex arbitrarily and take the sign of the frame of normal bases. For a fixed `σ`, the two
  signs differ at every point by the same factor `±1`, which depends only on the chosen
  orientations of the `σᵢ`: both are signs of determinants of frames built from the affine
  structure of `f` on the `σᵢ`, and changing the orientation of one `σᵢ` flips all signs on `σ`
  together. So the *vanishing* of `fσ₁ · ⋯ · fσ_r` does not depend on the convention, and the
  statement below is AMSW's. (This settles the sign-convention risk of `PAPERS.md` §3.3; only the
  vanishing, not the value, enters the statement.)
* The cells of `Π_r^{k(r−1),…}(K)` of dimension `(r−1)kr` are exactly the `r`-tuples of pairwise
  disjoint `k(r−1)`-simplices of `K`.

The result depends on C1 at `kr`.

## References

* [AMSW] S. Avvakumov, I. Mabillard, A. Skopenkov, U. Wagner, *Eliminating higher-multiplicity
  intersections, III. Codimension 2*, arXiv:1511.03501, Thm 1.5, Thm 1.11.
-/

noncomputable section

open Finset TopComb AdmissiblePrescribable

namespace TverbergCounterexamples
open TopComb AdmissiblePrescribable.MWPos

variable {r : ℕ}

/-- **[AMSW, Thm 1.5]**, from `Codim2Inputs r (kr)`: for `k ≥ 2` and `k + r ≥ 5`, a
general-position PL map `f` of a `k(r−1)`-dimensional complex `K` to `ℝ^{kr}` all of whose
algebraic `r`-fold intersection numbers `interNum f σ` vanish (over the top cells `σ` of the deleted
product) can be replaced by a general-position map without `r`-fold coincidences on pairwise
disjoint faces. -/
theorem amsw_almost_embedding_of_integer_of_inputs {k N : ℕ} (h : Results.Codim2Inputs r (k * r))
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hkr : 5 ≤ k + r) {K : Cx N}
    (hK : ∀ σ ∈ K.faces, #σ ≤ k * (r - 1) + 1) {f : (Fin (N + 1) → ℝ) → Fin (k * r) → ℝ}
    (hf : IsGP K (fun _ : Fin r => k * (r - 1)) f) (hfs : IsStrongGP K f)
    (hz : ∀ σ, IsCell K (fun _ : Fin r => k * (r - 1)) ((r - 1) * (k * r)) σ →
      interNum f σ = 0) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin (k * r) → ℝ, IsGP K (fun _ : Fin r => k * (r - 1)) g ∧
      IsStrongGP K g ∧ NoCoincidence K (fun _ : Fin r => k * (r - 1)) g := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hφ : phi K (fun _ : Fin (r' + 1) => k * (r' + 1 - 1)) f = 0 := by
    funext μ
    simp only [phi]
    split_ifs with hμ
    · exact hz μ hμ
    · rfl
  refine exists_noCoincidence_of_phi_eq_zero (Results.globalDisjunction h) hr ?_
    (fun _ _ _ => le_rfl) (fun _ => ?_) ⟨0, ?_⟩ ?_ (fun σ hσ => ⟨0, hK σ hσ⟩) hf hfs hφ
  · simp only [Nat.add_sub_cancel] at *
    nlinarith
  · simp only [Nat.add_sub_cancel]
    nlinarith
  · simp only [Nat.add_sub_cancel]
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · have hk2 : k = 2 := by omega
      subst hk2
      omega
    · nlinarith
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel]
    ring

/-- **[AMSW, Thm 1.5]** (ℤ-almost `r`-embeddable implies almost `r`-embeddable): for `k ≥ 2` and
`k + r ≥ 5`, a general-position PL map of a `k(r−1)`-dimensional complex to `ℝ^{kr}` whose
algebraic `r`-fold intersection numbers all vanish can be replaced by an almost `r`-embedding.
Depends on C1 at `kr` (`CodimTwoPL (k * r)`). -/
theorem amsw_almost_embedding_of_integer {k N : ℕ} [CodimTwoPL (k * r)] (hr : 2 ≤ r)
    (hk : 2 ≤ k) (hkr : 5 ≤ k + r) {K : Cx N} (hK : ∀ σ ∈ K.faces, #σ ≤ k * (r - 1) + 1)
    {f : (Fin (N + 1) → ℝ) → Fin (k * r) → ℝ}
    (hf : IsGP K (fun _ : Fin r => k * (r - 1)) f) (hfs : IsStrongGP K f)
    (hz : ∀ σ, IsCell K (fun _ : Fin r => k * (r - 1)) ((r - 1) * (k * r)) σ →
      interNum f σ = 0) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin (k * r) → ℝ, IsGP K (fun _ : Fin r => k * (r - 1)) g ∧
      IsStrongGP K g ∧ NoCoincidence K (fun _ : Fin r => k * (r - 1)) g :=
  amsw_almost_embedding_of_integer_of_inputs (CodimTwoPL.codim2Inputs _ r) hr hk hkr hK hf hfs hz

end TverbergCounterexamples
