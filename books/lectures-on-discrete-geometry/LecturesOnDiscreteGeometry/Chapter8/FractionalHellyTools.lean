module

public import TopComb.Convex.FractionalHellySharp
public import TopComb.Convex.LexMinimum

/-!
# Chapter 8: The best constant in the fractional Helly theorem, and lexicographic minima

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.1, pp. 196–198.

`TopComb.IsLexMin K v` says that `v` is the smallest point of `K ⊆ ℝ^d` in the lexicographic order
of the coordinates.
-/

public section

open Finset

namespace LecturesOnDiscreteGeometry

/-- **The best constant in the fractional Helly theorem** (p. 196). The number
`1 - (1 - α)^{1/(d+1)}` cannot be replaced by a larger one: for `0 < α ≤ 1`, every larger `β` and
all large `n` there are `n ≥ d + 1` convex sets in `ℝ^d` such that at least `α · C(n, d + 1)` of the
subfamilies of `d + 1` sets have a common point, but no point belongs to `β n` of the sets. -/
theorem page_196_best_constant (d : ℕ) {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 1 - (1 - α) ^ (1 / (d + 1 : ℝ)) < β) :
    ∃ N : ℕ, ∀ n ≥ N, d + 1 ≤ n ∧ ∃ F : Fin n → Set (Fin d → ℝ), (∀ i, Convex ℝ (F i)) ∧
      α * n.choose (d + 1) ≤
        {I : Finset (Fin n) | #I = d + 1 ∧ (⋂ i ∈ I, F i).Nonempty}.ncard ∧
      ∀ x, ({i | x ∈ F i}.ncard : ℝ) < β * n :=
  TopComb.exists_family_forall_ncard_lt d hα0.le hα1 hβ

/-- **Lemma 8.1.2** (p. 196). Let `F_1, …, F_n` be compact convex sets in `ℝ^d`, and let `I` be a
nonempty set of indices such that `F_I = ⋂_{i ∈ I} F_i` is not empty. Then `F_I` has a unique
lexicographically smallest point `v`, and there is a set `J ⊆ I` with at most `d` elements such that
`v` is also the lexicographically smallest point of `F_J`. -/
theorem lemma_8_1_2 {d n : ℕ} {F : Fin n → Set (Fin d → ℝ)} (hF : ∀ i, Convex ℝ (F i))
    (hc : ∀ i, IsCompact (F i)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (hne : (⋂ i ∈ I, F i).Nonempty) :
    ∃! v, TopComb.IsLexMin (⋂ i ∈ I, F i) v ∧
      ∃ J ⊆ I, #J ≤ d ∧ TopComb.IsLexMin (⋂ i ∈ J, F i) v := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hcI : IsCompact (⋂ i ∈ I, F i) :=
    (hc i₀).of_isClosed_subset (isClosed_biInter fun i _ => (hc i).isClosed)
      (Set.biInter_subset_of_mem hi₀)
  obtain ⟨v, hv, huniq⟩ := TopComb.existsUnique_isLexMin hcI hne
  exact ⟨v, ⟨hv, hv.exists_subset_card_le fun i _ => hF i⟩, fun w hw => huniq w hw.1⟩

/-- **Exercise 8.1.1** (p. 198). Every nonempty compact set in `ℝ^d` has a unique lexicographically
smallest point. -/
theorem exercise_8_1_1 {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃! v, TopComb.IsLexMin K v :=
  TopComb.existsUnique_isLexMin hK hne

end LecturesOnDiscreteGeometry
