module

public import KneserBoxicity.UpperBound
public import KneserBoxicity.LowerBound

/-!
# Theorem 1.2 and Corollary 1.3 of arXiv:2611.17183

* `theorem_1_2`: the Kneser graph `K(n,k)` has intersection dimension `n - 2k` for the class of
  graphs without induced cycles of length `4`.
* `theorem_1_2_of_subset`: for a class of `C₄`-free graphs the intersection dimension of `K(n,k)`
  is at least `n - 2k`.
* `corollary_1_3`: the boxicity of `K(n,k)` is at least `n - 2k`.
-/

@[expose] public section

open SimpleGraph Finset TopComb TopComb.Boxicity

namespace KneserBoxicity

variable {n k : ℕ}

/-- **Theorem 1.2 of arXiv:2611.17183.** For `k ≥ 2` and `n ≥ 2k + 1` the intersection dimension of
the Kneser graph `K(n,k)` with respect to the class of `C₄`-free graphs is `n - 2k`. -/
theorem theorem_1_2 (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    intersectionDim {H | IsC4Free H} (K n k) = n - 2 * k := by
  have h : intersectionDim {H | IsC4Free H} (K n k) =
      coveringNumber {H | IsTwoK2Free H} (K n k)ᶜ := by
    rw [coveringNumber_eq, compl_compl]
    congr 1
    ext H
    exact isC4Free_iff_isTwoK2Free_compl
  rw [h]
  exact le_antisymm (lemma_3_1 hk hn) (lemma_3_4 hk hn)

/-- **The remark after Theorem 1.2 of arXiv:2611.17183.** Let `𝒜` be a class of `C₄`-free graphs
that contains all complete graphs without one edge. For `k ≥ 2` and `n ≥ 2k + 1` the intersection
dimension of `K(n,k)` with respect to `𝒜` is at least `n - 2k`. -/
theorem theorem_1_2_of_subset (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {𝒜 : Set (SimpleGraph {A : Finset (Fin n) // #A = k})} (h : ∀ H ∈ 𝒜, IsC4Free H)
    (h𝒜 : ∀ A B, ⊤ \ edge A B ∈ 𝒜) : n - 2 * k ≤ intersectionDim 𝒜 (K n k) :=
  (theorem_1_2 hk hn).symm.le.trans (intersectionDim_isC4Free_le h h𝒜 _)

/-- **Corollary 1.3 of arXiv:2611.17183.** For `k ≥ 2` and `n ≥ 2k + 1` the boxicity of the Kneser
graph `K(n,k)` is at least `n - 2k`. -/
theorem corollary_1_3 (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) : n - 2 * k ≤ boxicity (K n k) := by
  rw [boxicity_eq]
  exact theorem_1_2_of_subset hk hn (fun H hH => hH.isC4Free) isIntervalGraph_top_sdiff_edge

/-- **Corollary 1.3 of arXiv:2611.17183, box representations.** For `k ≥ 2` and `n ≥ 2k + 1`, if the
Kneser graph `K(n,k)` is the intersection graph of boxes in `ℝ^d`, then `d ≥ n - 2k`. -/
theorem corollary_1_3_of_isBoxRepresentation (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) {d : ℕ}
    {a b : {A : Finset (Fin n) // #A = k} → Fin d → ℝ} (h : IsBoxRepresentation (K n k) a b) :
    n - 2 * k ≤ d :=
  (corollary_1_3 hk hn).trans (Nat.sInf_le ⟨a, b, h⟩)

end KneserBoxicity
