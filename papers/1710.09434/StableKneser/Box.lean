module

public import TopComb.Kneser.CompleteBox
public import TopComb.Volovikov.Representation

/-!
# The box-complex bound for chromatic numbers

Lemma 5.1 for linear representation spheres, Theorem 5.2, and the chromatic, affine, and
prime-power nonexistence assertions of Example 5.3 of arXiv:1710.09434, in join coordinates.
Connectivity in degree `-1` is represented by nonemptiness through
`TopologicalSpace.IsConnBelow`.
-/

@[expose] public section

noncomputable section

open TopComb

namespace StableKneser

/-- Lemma 5.1 of arXiv:1710.09434 (Volovikov), for `Y = S(V)` a linear representation sphere
and an `n`-connected `X`: let `G` be a finite commutative group of exponent `p`, `p` prime (so
`G ≅ (ℤ/p)^k`), acting linearly on a real vector space `V` of dimension `n + 1` without nonzero
fixed vectors (so without fixed points on `S(V)`), and continuously on an `n`-connected space
`X`. Then there is no `G`-map `X → S(V)`: every `G`-map `X → V` has a zero. -/
theorem lemma_5_1 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) {n : ℕ} (hV : Module.finrank ℝ V = n + 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : TopologicalSpace.IsNConnected n X) :
    ¬ ∃ Φ : X → V, Continuous Φ ∧ (∀ x, Φ x ≠ 0) ∧
      ∀ (g : G) (x : X), Φ (g • x) = ρ g (Φ x) := by
  rintro ⟨Φ, hΦ, hne, hΦe⟩
  obtain ⟨x, hx⟩ := exists_eq_zero_of_representation hcomm hexp ρ hfix
    (by rw [hV, Nat.add_sub_cancel]; exact hX) hΦ hΦe
  exact hne x hx

/-- Theorem 5.2 of arXiv:1710.09434: a proper coloring gives an affine equivariant
map from the box complex to the reduced permutation representation with zero removed. -/
theorem theorem_5_2 {V : Type} [Fintype V] [DecidableEq V] {r c : ℕ}
    (H : Set (Finset V)) (hH : ∀ e ∈ H, e.card = r) (hc : HypergraphColorable H c) :
    ∃ g : (Fin r → V → ℝ) →ᵃ[ℝ] (Fin r → Fin c → ℝ),
      IsSrMap tupAct tupAct (boxSpace r H) (Wne r c) g := by
  obtain ⟨g, hg⟩ := exists_linear_boxMap_of_colorable H hH hc
  exact ⟨g.toAffineMap, hg⟩

/-- The chromatic-number conclusion of Theorem 5.2 of arXiv:1710.09434. -/
alias theorem_5_2_chromatic := TopComb.le_hypergraphChromatic_of_box_connBelow

/-- The colorability form of Theorem 5.2 of arXiv:1710.09434. -/
alias theorem_5_2_not_colorable := TopComb.not_hypergraphColorable_of_box_connBelow

/-- The chromatic assertion of Example 5.3 of arXiv:1710.09434. -/
theorem example_5_3_chromatic {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) :
    hypergraphChromatic
      {e : Finset (Fin ((r - 1) * (c - 1) + 1)) | e.card = r} = c :=
  hypergraphChromatic_complete hr hc (by simp)

/-- The affine assertion of Example 5.3 of arXiv:1710.09434, for the target
`W_r^{⊕(c-1)}` and parameters `r, c ≥ 2`. -/
alias example_5_3_affine := TopComb.not_exists_affine_complete_boxMap

/-- The prime-power nonexistence assertion of Example 5.3 of arXiv:1710.09434: for prime-power
`r` and `c ≥ 2`, the complete `r`-uniform hypergraph on `(r - 1) * (c - 1) + 1` vertices has no
continuous `𝔖_r`-equivariant map from its box complex to `W_r^{⊕(c-1)} ∖ {0}`. -/
theorem example_5_3_no_map {r c : ℕ} (hr : IsPrimePow r) (hc : 2 ≤ c) :
    ¬ ∃ f : (Fin r → Fin ((r - 1) * (c - 1) + 1) → ℝ) → (Fin r → Fin (c - 1) → ℝ),
      IsSrMap tupAct tupAct
        (boxSpace r {e : Finset (Fin ((r - 1) * (c - 1) + 1)) | e.card = r})
        (Wne r (c - 1)) f := by
  have hr2 := hr.two_le
  have hverts : r ≤ (r - 1) * (c - 1) + 1 := by
    have h := Nat.mul_le_mul_left (r - 1) (show 1 ≤ c - 1 by omega)
    simp only [Nat.mul_one] at h
    omega
  intro hf
  rw [boxSpace_complete_eq_J hverts] at hf
  have hs := exists_srMap_SW_iff.mpr hf
  have hdim : c - 1 = (c - 2) + 1 := by omega
  rw [hdim] at hs
  exact not_exists_srMap_of_isPrimePow r (c - 2) hr hs

end StableKneser
