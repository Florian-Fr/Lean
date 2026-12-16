module

public import ColorfulWords.Tverberg
public import TopComb.Convex.StrongGeneralPosition

@[expose] public section

/-!
# Strong general position and full independence (arXiv:2205.04776)

Definition 10 and Theorem 11 of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg
Complexes*.

* Definition 10, strong general position, is `TopComb.StrongGeneralPosition`, and full
  independence is `TopComb.FullyIndependent` (`TopComb/Convex/StrongGeneralPosition.lean`).
* `theorem_11`: large sets in general position contain `n` points in strong general position
  that are fully independent, from the library
  (`TopComb.exists_subset_strongGeneralPosition_fullyIndependent`).
-/

namespace ColorfulWords

/-- **Theorem 11 of arXiv:2205.04776**: for every `n ≥ 1` and `d ≥ 1` there is `N ≥ 1` such
that every set of `N` points in general position in `ℝ^d` contains a subset of `n` points that is
in strong general position and fully independent. -/
theorem theorem_11 (n d : ℕ) (_hn : 1 ≤ n) (_hd : 1 ≤ d) :
    ∃ N ≥ 1, ∀ X : Finset (Fin d → ℝ), X.card = N → GeneralPosition d X →
      ∃ P ⊆ X, P.card = n ∧ TopComb.StrongGeneralPosition d P ∧
        TopComb.FullyIndependent d P :=
  TopComb.exists_subset_strongGeneralPosition_fullyIndependent d n

end ColorfulWords
