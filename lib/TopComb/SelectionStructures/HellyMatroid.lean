module

public import TopComb.SelectionStructures.Helly
public import TopComb.SelectionStructures.Matroid

/-!
# The theorem of Kalai and Meshulam for convex sets

* `exists_mem_eRk_compl_le_of_convex` (G. Kalai, R. Meshulam): let `F w`, `w ∈ W`, be finitely many
  convex sets in a real vector space of dimension `d`, and let `M` be a matroid on `W`. If
  `⋂ F w`, `w ∈ I`, is not empty for every independent set `I`, then there is a set `W'` whose
  complement has rank at most `d` such that `⋂ F w`, `w ∈ W'`, is not empty.

The proof applies Helly's theorem for selection structures to the selection structure of the
matroid. This is Theorem 13 of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832. For all `d`-Leray complexes see `TopComb.Leray.IsLeray.exists_eRk_compl_le`.
-/

@[expose] public section

open Module Set

namespace TopComb.SelectionStructures

/-- **The theorem of Kalai and Meshulam for convex sets** (G. Kalai, R. Meshulam, *A topological
colorful Helly theorem*, Adv. Math. 191 (2005); Theorem 13 of P. Soberón, *KKM theorems and discrete
geometry beyond matroids*, arXiv:2606.16832). Let `F w`, `w ∈ W`, be finitely many convex sets in a
real vector space of dimension `d`, and let `M` be a matroid on `W` such that the sets `F w`,
`w ∈ I`, have a common point for every independent set `I`. Then there is a set `W'` whose
complement has rank at most `d` such that the sets `F w`, `w ∈ W'`, have a common point. -/
theorem exists_mem_eRk_compl_le_of_convex {W : Type*} [Finite W] {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (M : Matroid W) {F : W → Set E}
    (hF : ∀ w, Convex ℝ (F w)) (hM : ∀ I : Set W, M.Indep I → (⋂ w ∈ I, F w).Nonempty) :
    ∃ W' : Set W, (⋂ w ∈ W', F w).Nonempty ∧ M.eRk W'ᶜ ≤ finrank ℝ E := by
  classical
  have := Fintype.ofFinite W
  by_cases hr : ((finrank ℝ E + 1 : ℕ) : ℕ∞) ≤ M.eRank
  · by_contra! hcon
    obtain ⟨I, hI, hIF⟩ :=
      (isSelectionStructure_matroidComplex M hr).exists_iInter_eq_empty_of_convex hF
      fun W' hW' => by
        by_contra hne
        refine hW' ?_
        have h := hcon W' (by simpa using nonempty_iff_ne_empty.2 hne)
        rw [mem_ofPred_eq, Finset.coe_compl]
        exact_mod_cast Order.add_one_le_of_lt h
    have hind := (mem_matroidComplex.1 (PreAbstractSimplicialComplex.mem_skeleton.1 hI).1).2
    exact (hM I hind).ne_empty (by simpa using hIF)
  · refine ⟨∅, by simp, ?_⟩
    rw [compl_empty, M.eRk_univ_eq]
    exact Order.le_of_lt_add_one (by exact_mod_cast not_le.1 hr)

end TopComb.SelectionStructures
