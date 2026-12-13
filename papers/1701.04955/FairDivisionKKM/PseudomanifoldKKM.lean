module

public import TopComb.Combinatorics.Pseudomanifold.KKM
public import FairDivisionKKM.RainbowFacets

/-!
# A colorful quantitative KKM theorem for pseudomanifolds (Section 4)

Theorem 4.9 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner,
*Fair division and generalizations of Sperner- and KKM-type results*, arXiv:1701.04955, proved by
the library's `TopComb.Pseudomanifold.numFacets_le_kkm`.

The geometric realization `|K|` of a complex `K` on a finite vertex type `ι` is its standard
realization in `ι → ℝ`, the union of the simplices spanned by the standard basis vectors of the
vertices of each face (`TopComb.Pseudomanifold.realization K stdBasisVector`). A KKM cover
(`TopComb.Pseudomanifold.IsKKMCover`) is a family of closed subsets `C i` of `ι → ℝ` indexed by
the vertices `i` of `∂K` that covers `|K|`, such that the simplex of every face `τ` of `∂K` is
covered by the `C i`, `i ∈ τ`.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold

namespace FairDivisionKKM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard basis vector of `ι → ℝ` at `i`, the position of the vertex `i` in the standard
realization. -/
def stdBasisVector (i : ι) : ι → ℝ := Pi.single i 1

/-- **Theorem 4.9.** Let `K` be a `d`-pseudomanifold with boundary whose boundary `∂K` is a
`(d - 1)`-pseudomanifold, and let `C 0, …, C d` be `d + 1` KKM covers of `|K|`. Then there are
`m ≥ (f_{d-1}(∂K) - 2) / (d - 1)` distinct `(d + 1)`-element sets `I` of vertices of `∂K`, each
with a bijection `π : {0, …, d} → I` such that `C 0 (π 0) ∩ ⋯ ∩ C d (π d) ≠ ∅` (in `|K|`);
`kkmColorSets K d stdBasisVector C` is the set of these `I`. -/
theorem theorem_4_9 {d : ℕ} (hd : 2 ≤ d) {K : PreAbstractSimplicialComplex ι}
    (hK : IsPseudomanifoldWithBoundary K d)
    (hB : IsClosedPseudomanifold (K.pseudomanifoldBoundary d) (d - 1))
    {C : Fin (d + 1) → ι → Set (ι → ℝ)} (hC : ∀ j, IsKKMCover K d stdBasisVector (C j)) :
    ((numFacets (K.pseudomanifoldBoundary d) (d - 1) : ℚ) - 2) / (d - 1) ≤
      (kkmColorSets K d stdBasisVector C).ncard := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hB ⊢
  have hn : 1 ≤ n := by omega
  have h := numFacets_le_kkm hn hK.2.1.isWeakPseudomanifold hK.1 hB stdBasisVector hC
  have hsub : ((n + 1 : ℕ) : ℚ) - 1 = n := by push_cast; ring
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn
  rw [hsub, div_le_iff₀ hpos]
  have : (numFacets (K.pseudomanifoldBoundary (n + 1)) n : ℚ) ≤
      n * (kkmColorSets K (n + 1) stdBasisVector C).ncard + 2 := by exact_mod_cast h
  linarith

end FairDivisionKKM
