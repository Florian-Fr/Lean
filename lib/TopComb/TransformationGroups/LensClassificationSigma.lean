module

public import TopComb.TransformationGroups.LensSpaceSigma
public import TopComb.TransformationGroups.SigmaSpaceFixed
public import TopComb.TransformationGroups.HalfTurnClassify

/-!
# The `O(n)`-spaces `Σ_k^{2n-1}` over `D²` and the first homology of `F(O(n-2), Σ_k^{2n-1})`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.6.4
(p. 260). For `H = O(n-2) ⊆ O(n)` (the matrices fixing `e₀` and `e₁`,
`TopComb.orthogonalStabilizer n 2`), the fixed point set of `H` on `Σ_k^{2n-1}` is `Σ_k^3`, which
is the lens space `L(k, 1)` for `k ≥ 1` and `S¹ × S²` for `k = 0`. Hence:

* `TopComb.nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace`:
  `H₁(F(O(n-2), Σ_k^{2n-1}); ℤ) ≅ ℤ_k` for `k ≥ 0`, with `ℤ_0 = ZMod 0 = ℤ`;
* `TopComb.nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent`: an `O(n)`-space `Y` over
  `D²` equivalent to `Σ_k^{2n-1}` has `H₁(Y^{O(n-2)}; ℤ) ≅ ℤ_k`;
* `TopComb.sigmaSpaceOver_equivalent_iff_eq`: the `Σ_k^{2n-1}`, `k ≥ 0`, are pairwise
  inequivalent over `D²`;
* `TopComb.equivalent_iff_nonempty_addEquiv_singularH₁_fixedPoints`: two `O(n)`-spaces over `D²`
  equivalent to some `Σ_k^{2n-1}` and `Σ_l^{2n-1}` are equivalent over `D²` if and only if the
  first homology groups of their fixed point sets of `O(n-2)` are isomorphic.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix

namespace TopComb

/-! ### Fixed point sets of equivariant homeomorphisms -/

section Fixed

variable {G W W' : Type*} [Group G] [TopologicalSpace W] [TopologicalSpace W'] [MulAction G W]
  [MulAction G W']

/-- **Fixed point sets of an equivariant homeomorphism.** An equivariant homeomorphism
`θ : W ≅ W'` restricts to a homeomorphism `F(H, W) ≅ F(H, W')` for every subgroup `H`. -/
def fixedPointsHomeomorph (θ : EquivariantHomeomorph G W W') (H : Subgroup G) :
    fixedPoints H W ≃ₜ fixedPoints H W' :=
  θ.toHomeomorph.subtype fun w => by
    constructor
    · intro hw A
      change (A : G) • θ w = θ w
      rw [← θ.map_smul]
      exact congrArg θ (hw A)
    · intro hw A
      change (A : G) • w = w
      apply θ.injective
      change θ ((A : G) • w) = θ w
      rw [θ.map_smul]
      exact hw A

theorem coe_fixedPointsHomeomorph (θ : EquivariantHomeomorph G W W') (H : Subgroup G)
    (w : fixedPoints H W) : (fixedPointsHomeomorph θ H w : W') = θ w :=
  rfl

end Fixed

/-- **`ℤ_k ≅ ℤ_l` only for `k = l`.** -/
theorem eq_of_addEquiv_zmod {k l : ℕ} (e : ZMod k ≃+ ZMod l) : k = l := by
  rw [← Nat.card_zmod k, ← Nat.card_zmod l]
  exact Nat.card_congr e.toEquiv

variable {n : ℕ}

/-- **`H₁(F(O(n-2), Σ_k^{2n-1}); ℤ) ≅ ℤ_k`** for `k ≥ 0`, where `ℤ_0 = ℤ` (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.6.4 (p. 260)). -/
theorem nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace (hn : 2 ≤ n) (k : ℕ) :
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) (SigmaSpace n k)) ≃+
      ZMod k) := by
  have e := (SigmaSpace.fixedOrthogonalHomeomorph hn (k : ℤ)).symm
  rcases k with _ | k
  · obtain ⟨f⟩ := nonempty_addEquiv_singularH₁_sigmaSpace_zero
    exact ⟨(SingularH₁.addEquivOfHomeomorph e).trans f⟩
  · obtain ⟨f⟩ := nonempty_addEquiv_singularH₁_sigmaSpace (k + 1)
    exact ⟨(SingularH₁.addEquivOfHomeomorph e).trans f⟩

/-- **The first homology of the fixed point set is an invariant.** Equivalent `G`-spaces have
isomorphic first homology groups of their fixed point sets of `H`. -/
theorem nonempty_addEquiv_singularH₁_fixedPoints {G W W' : Type} [Group G] [TopologicalSpace W]
    [TopologicalSpace W'] [MulAction G W] [MulAction G W'] (θ : EquivariantHomeomorph G W W')
    (H : Subgroup G) : Nonempty (SingularH₁ (fixedPoints H W) ≃+ SingularH₁ (fixedPoints H W')) :=
  ⟨SingularH₁.addEquivOfHomeomorph (fixedPointsHomeomorph θ H)⟩

variable {W W' : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [TopologicalSpace W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']

/-- **`H₁(Y^{O(n-2)}; ℤ) ≅ ℤ_k`** for an `O(n)`-space `Y` over `D²` equivalent to `Σ_k^{2n-1}`,
`k ≥ 0`, where `ℤ_0 = ℤ` (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.6.4 (p. 260)). -/
theorem nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent (hn : 2 ≤ n)
    {s : SpaceOver (diskOrbitStructure n) W} {k : ℕ}
    (h : (sigmaSpaceOver hn (k : ℤ)).Equivalent s) :
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) W) ≃+ ZMod k) := by
  obtain ⟨θ, -⟩ := h
  obtain ⟨e⟩ := nonempty_addEquiv_singularH₁_fixedPoints θ (orthogonalStabilizer n 2)
  obtain ⟨f⟩ := nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace hn k
  exact ⟨e.symm.trans f⟩

/-- **The `Σ_k^{2n-1}`, `k ≥ 0`, are pairwise inequivalent over `D²`** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem V.6.4 (p. 260)). -/
theorem sigmaSpaceOver_equivalent_iff_eq (hn : 2 ≤ n) (k l : ℕ) :
    (sigmaSpaceOver hn (k : ℤ)).Equivalent (sigmaSpaceOver hn (l : ℤ)) ↔ k = l := by
  rw [sigmaSpaceOver_equivalent_iff, Nat.abs_cast, Nat.abs_cast, Nat.cast_inj]

/-- **Classification by the first homology of `F(O(n-2), ·)`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.6.4 (p. 260)): two `O(n)`-spaces `Y`, `Y'` over `D²`, equivalent
to `Σ_k^{2n-1}` and to `Σ_l^{2n-1}` for some `k, l ≥ 0`, are equivalent over `D²` if and only if
`H₁(Y^{O(n-2)}; ℤ) ≅ H₁(Y'^{O(n-2)}; ℤ)`. -/
theorem equivalent_iff_nonempty_addEquiv_singularH₁_fixedPoints (hn : 2 ≤ n)
    {s : SpaceOver (diskOrbitStructure n) W} {s' : SpaceOver (diskOrbitStructure n) W'} {k l : ℕ}
    (hk : (sigmaSpaceOver hn (k : ℤ)).Equivalent s)
    (hl : (sigmaSpaceOver hn (l : ℤ)).Equivalent s') :
    s.Equivalent s' ↔ Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) W) ≃+
      SingularH₁ (fixedPoints (orthogonalStabilizer n 2) W')) := by
  obtain ⟨ek⟩ := nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent hn hk
  obtain ⟨el⟩ := nonempty_addEquiv_singularH₁_fixedPoints_of_equivalent hn hl
  constructor
  · rintro ⟨θ, -⟩
    exact nonempty_addEquiv_singularH₁_fixedPoints θ _
  · rintro ⟨e⟩
    have hkl : k = l := eq_of_addEquiv_zmod ((ek.symm.trans e).trans el)
    subst hkl
    exact hk.symm.trans hl

end TopComb
