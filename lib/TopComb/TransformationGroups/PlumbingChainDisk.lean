module

public import TopComb.TransformationGroups.PlumbingChainTheorem
public import TopComb.TransformationGroups.LensClassificationTheorem

/-!
# The boundary of the plumbing over the disk

For Theorem V.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 271–272, `n ≥ 2`, `k ≥ 1`: the orbit space of the `O(n)`-space `∂P^{2n}(A_k)` is `D²`,
with orbit type `O(n)/O(n - 1)` over the circle and `O(n)/O(n - 2)` over the interior; the first
homology group of the fixed set of `O(n - 2)` is cyclic of order `k + 1`; and over `D²`, for every
identification of the orbit space with `D²`, the space `∂P^{2n}(A_k)` is equivalent to
`Σ_{k+1}^{2n-1}`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix

namespace TopComb

variable {n k : ℕ}

/-- **`∂P^{2n}(A_k)` is an `O(n)`-space over `D²`** (Bredon, p. 272), with orbit types
`O(n)/O(n - 1)` over the circle and `O(n)/O(n - 2)` over the interior. -/
theorem nonempty_plumbingBoundary_spaceOver (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Nonempty (SpaceOver (diskOrbitStructure n) (PlumbingBoundary n k)) := by
  obtain ⟨θ⟩ := nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace n hk
  exact ⟨(sigmaSpaceOver hn _).comap θ⟩

/-- **`H₁(F(O(n - 2), ∂P^{2n}(A_k)); ℤ)` is cyclic of order `k + 1`** (Bredon, pp. 271–272). -/
theorem nonempty_addEquiv_singularH₁_plumbingBoundary (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) (PlumbingBoundary n k)) ≃+
      ZMod (k + 1)) := by
  obtain ⟨θ⟩ := nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace n hk
  obtain ⟨e⟩ := nonempty_addEquiv_singularH₁_fixedPoints θ (orthogonalStabilizer n 2)
  obtain ⟨e'⟩ := nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace hn (k + 1)
  exact ⟨e.trans e'⟩

/-- **`∂P^{2n}(A_k) ≈ Σ_{k+1}^{2n-1}` over `D²`**, for every identification of the orbit space of
`∂P^{2n}(A_k)` with `D²`. -/
theorem sigmaSpaceOver_equivalent_plumbingBoundary (hn : 2 ≤ n) (hk : 1 ≤ k)
    (s : SpaceOver (diskOrbitStructure n) (PlumbingBoundary n k)) :
    (sigmaSpaceOver hn ((k + 1 : ℕ) : ℤ)).Equivalent s := by
  obtain ⟨j, hj, ⟨e⟩⟩ := exists_sigmaSpaceOver_equivalent_addEquiv hn s
  obtain ⟨e'⟩ := nonempty_addEquiv_singularH₁_plumbingBoundary hn hk
  have h : j = k + 1 := eq_of_addEquiv_zmod (e.symm.trans e')
  rwa [h] at hj

end TopComb
