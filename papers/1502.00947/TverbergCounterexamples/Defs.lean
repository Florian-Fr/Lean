module

public import TverbergCounterexamples.Counterexample

@[expose] public section

/-!
# The paper's notions

Definitions that state the results of arXiv:1502.00947 in the paper's own words, and their
translations into the vocabulary of the library `TopComb`.

* `deletedProduct K`: the `2`-wise deleted product `K^{×r}_{Δ(2)}` of a complex `K ⊆ Δ_N`. For a
  complex of dimension `≤ m` it is the library's `Π_r^{m,…,m}(K)` (`PiK_eq_deletedProduct`).
* `TopTverberg r d`: the topological Tverberg conjecture for `r` faces in dimension `d`. The
  conjecture, for all `r ≥ 2`, `d ≥ 1`, is `TopComb.TopTverbergConjecture`
  (`topTverbergConjecture_iff`); it holds for `r` and `d` exactly when there is no almost
  `r`-embedding `Δ_{(r-1)(d+1)} → ℝ^d` (`topTverberg_iff_not_exists_isAlmostEmb`).

A simplicial complex is a subcomplex `K : Cx N` of a simplex `Δ_N`, a map `|K| → ℝ^d` is a function
`(Fin (N + 1) → ℝ) → Fin d → ℝ` continuous on `K.space`, and a face is a nonempty vertex set
`σ : Finset (Fin (N + 1))` with closed face `face σ`; `ImagesMeet f σ` says
`f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅` (library `TopComb`, `Prescribable/Defs.lean`).
-/

noncomputable section

open Finset TopComb

namespace TverbergCounterexamples

variable {r N : ℕ}

/-- The **`2`-wise deleted product** `K^{×r}_{Δ(2)}` of a complex `K ⊆ Δ_N`: the `r`-tuples
`(x₁, …, x_r) ∈ σ₁ × ⋯ × σ_r` with `σᵢ` faces of `K` and `σᵢ ∩ σⱼ = ∅` for `i ≠ j`. -/
def deletedProduct (K : Cx N) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) ∧
    (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ∀ i, x i ∈ face (σ i)}

/-- For a complex `K` of dimension `≤ m`, the deleted product `K^{×r}_{Δ(2)}` is the library's
`Π_r^{m,…,m}(K)`. -/
theorem PiK_eq_deletedProduct {m : ℕ} (K : Cx N) (hK : ∀ σ ∈ K.faces, #σ ≤ m + 1) :
    PiK K (fun _ : Fin r => m) = deletedProduct K := by
  ext x
  constructor
  · rintro ⟨⟨hS, hdisj, -⟩, hsK⟩
    exact ⟨fun i => supp (x i), hsK, hdisj, fun i => ⟨hS i, subset_rfl⟩⟩
  · rintro ⟨σ, hσ, hdisj, hx⟩
    have hsK : ∀ i, supp (x i) ∈ K.faces := fun i =>
      K.down_closed _ (hσ i) _ (hx i).2 (supp_nonempty_of_mem_Simplex (hx i).1)
    exact ⟨⟨fun i => (hx i).1, fun i j hij => (hdisj i j hij).mono (hx i).2 (hx j).2,
      1, fun i => hK _ (hsK i)⟩, hsK⟩

/-- For a complex `K` of dimension `≤ m`, `NoCoincidence K (m, …, m) f` says that `f` maps no `r`
pairwise disjoint faces of `K` to sets with a common point. -/
theorem noCoincidence_iff {m d : ℕ} (K : Cx N) (hK : ∀ σ ∈ K.faces, #σ ≤ m + 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) :
    NoCoincidence K (fun _ : Fin r => m) f ↔
      ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces) →
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ := by
  constructor
  · intro h σ hσ hdisj
    exact h σ ⟨fun i => ⟨K.nonempty_of_mem _ (hσ i), hK _ (hσ i)⟩, hdisj⟩ hσ
  · intro h σ hσ hσK
    exact h σ hσK hσ.2

/-- **The topological Tverberg conjecture for `r` and `d`** [the paper, first paragraph]: for
`N = (r−1)(d+1)`, every continuous map `f : Δ_N → ℝ^d` maps some `r` pairwise disjoint faces
`σ₁, …, σ_r` of `Δ_N` to sets with `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`. -/
def TopTverberg (r d : ℕ) : Prop :=
  ∀ f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ,
    ContinuousOn f (Simplex ((r - 1) * (d + 1))) →
      ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ i, (σ i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ

/-- The topological Tverberg conjecture (`TopComb.TopTverbergConjecture`) is `TopTverberg r d` for
all `r ≥ 2` and `d ≥ 1`. -/
theorem topTverbergConjecture_iff :
    TopComb.TopTverbergConjecture ↔ ∀ r d, 2 ≤ r → 1 ≤ d → TopTverberg r d :=
  Iff.rfl

/-- The conjecture holds for `r` and `d` iff there is no almost `r`-embedding
`Δ_{(r−1)(d+1)} → ℝ^d` (`TopComb.IsAlmostEmb`). -/
theorem topTverberg_iff_not_exists_isAlmostEmb {d : ℕ} :
    TopTverberg r d ↔
      ¬ ∃ F : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ, TopComb.IsAlmostEmb r F := by
  constructor
  · rintro h ⟨F, hF, hno⟩
    obtain ⟨σ, hne, hdisj, hm⟩ := h F hF
    exact hno σ hne hdisj hm
  · intro h f hf
    by_contra hc
    push Not at hc
    exact h ⟨f, hf, hc⟩

end TverbergCounterexamples

end
