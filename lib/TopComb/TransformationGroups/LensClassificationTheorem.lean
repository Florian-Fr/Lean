module

public import TopComb.TransformationGroups.LensClassificationBrieskorn
public import TopComb.TransformationGroups.HalfTurnExhaust

/-!
# The classification of `O(n)`-spaces over `D²` and `Σ_k^{2n-1} ≅ W_k^{2n-1}`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.6.4
(p. 260) and Theorem V.9.2 (p. 275). Every Hausdorff `O(n)`-space `Y` over `D²` with isotropy types
`O(n - 1)` on `S¹` and `O(n - 2)` on `int(D²)` is equivalent over `D²` to `Σ_k^{2n-1}` for some
`k ≥ 0` (`TopComb.exists_sigmaSpaceOver_equivalent_of_spaceOver`), and `H₁(Y^{O(n-2)}; ℤ) ≅ ℤ_k`
determines `k`:

* `TopComb.existsUnique_sigmaSpaceOver_equivalent`: `k` is unique;
* `TopComb.exists_sigmaSpaceOver_equivalent_addEquiv`: `Y ≅ Σ_k` over `D²` with
  `H₁(Y^{O(n-2)}; ℤ) ≅ ℤ_k`;
* `TopComb.equivalent_iff_nonempty_addEquiv_singularH₁`: two such spaces are equivalent over `D²`
  if and only if the first homology groups of their fixed point sets of `O(n-2)` are isomorphic;
* `TopComb.sigmaSpaceOver_equivalent_orthBrieskornSpaceOver`: `Σ_k^{2n-1} ≅ W_k^{2n-1}` over `D²`
  for `k ≥ 1`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix

namespace TopComb

variable {n : ℕ}

variable {W W' : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
  [TopologicalSpace W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W'] [T2Space W']

/-- **Every `O(n)`-space over `D²` is a unique `Σ_k`, `k ≥ 0`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.6.4 (p. 260)). -/
theorem existsUnique_sigmaSpaceOver_equivalent (hn : 2 ≤ n)
    (s : SpaceOver (diskOrbitStructure n) W) :
    ∃! k : ℕ, (sigmaSpaceOver hn (k : ℤ)).Equivalent s := by
  obtain ⟨k, hk⟩ := exists_sigmaSpaceOver_equivalent_of_spaceOver hn s
  exact ⟨k, hk, fun l hl => (sigmaSpaceOver_equivalent_iff_eq hn l k).1 (hl.trans hk.symm)⟩

/-- **Theorem V.6.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.6.4
(p. 260)): an `O(n)`-space `Y` over `D²` is equivalent over `D²` to `Σ_k^{2n-1}` for some `k ≥ 0`,
and `H₁(Y^{O(n-2)}; ℤ) ≅ ℤ_k` (`ℤ` when `k = 0`). -/
theorem exists_sigmaSpaceOver_equivalent_addEquiv (hn : 2 ≤ n)
    (s : SpaceOver (diskOrbitStructure n) W) :
    ∃ k : ℕ, (sigmaSpaceOver hn (k : ℤ)).Equivalent s ∧
      Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) W) ≃+ ZMod k) := by
  obtain ⟨k, hk⟩ := exists_sigmaSpaceOver_equivalent_of_spaceOver hn s
  exact ⟨k, hk, nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent hn hk⟩

/-- **Classification by the first homology of the fixed set of `O(n - 2)`** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.6.4 (p. 260)): two `O(n)`-spaces over
`D²` are equivalent over `D²` if and only if the first homology groups of their fixed point sets
of `O(n - 2)` are isomorphic. -/
theorem equivalent_iff_nonempty_addEquiv_singularH₁ (hn : 2 ≤ n)
    (s : SpaceOver (diskOrbitStructure n) W)
    (s' : SpaceOver (diskOrbitStructure n) W') :
    s.Equivalent s' ↔ Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) W) ≃+
      SingularH₁ (fixedPoints (orthogonalStabilizer n 2) W')) := by
  obtain ⟨k, hk⟩ := exists_sigmaSpaceOver_equivalent_of_spaceOver hn s
  obtain ⟨l, hl⟩ := exists_sigmaSpaceOver_equivalent_of_spaceOver hn s'
  exact equivalent_iff_nonempty_addEquiv_singularH₁_fixedPoints hn hk hl

/-- **Theorem V.9.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.9.2
(p. 275)): for `k ≥ 1`, `Σ_k^{2n-1}` and `W_k^{2n-1}` are equivalent `O(n)`-spaces over `D²`. -/
theorem sigmaSpaceOver_equivalent_orthBrieskornSpaceOver (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (sigmaSpaceOver hn (k : ℤ)).Equivalent (orthBrieskornSpaceOver hn hk) := by
  obtain ⟨j, hj⟩ := exists_sigmaSpaceOver_equivalent_of_spaceOver hn
    (orthBrieskornSpaceOver hn hk)
  obtain rfl := eq_of_sigmaSpaceOver_equivalent_orthBrieskornSpaceOver hn hk hj
  exact hj

/-- **`Σ_k^{2n-1} ≅ W_k^{2n-1}` as `O(n)`-spaces** for `k ≥ 1` (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.9.2 (p. 275)). -/
theorem nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k)
      (OrthBrieskorn n k 1)) := by
  obtain ⟨θ, -⟩ := sigmaSpaceOver_equivalent_orthBrieskornSpaceOver hn hk
  exact ⟨θ⟩

end TopComb
