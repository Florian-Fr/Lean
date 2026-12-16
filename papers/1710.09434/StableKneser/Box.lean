module

public import TopComb.Kneser.CompleteBox
public import TopComb.Volovikov.Representation
public import TopComb.AKS.Ozaydin
public import TopComb.Spaces.JoinLift

/-!
# The box-complex bound for chromatic numbers

Lemma 5.1 for linear representation spheres, Theorem 5.2, and the chromatic, affine,
prime-power nonexistence and (for `c ≥ 3`) existence assertions of Example 5.3 of
arXiv:1710.09434, in join coordinates. The existence of a continuous `𝔖_r`-map for `r` not a
prime power comes from Özaydin's existence theorem on the deleted product
(`TopComb.AKS.exists_srMap_X_Wne_of_not_isPrimePow_of_one_le`, target `W_r^{⊕d}` with `d ≥ 1`),
lifted to the deleted join by `TopComb.exists_srMap_Sigma_of_Pi`, which raises the target
dimension by one.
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

/-- The symmetric multiple chessboard set with all `kᵢ = N` is the whole deleted join. -/
theorem sigmaSet_const_eq_J (r N : ℕ) : SigmaSet r N (fun _ => N) = J r N := by
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, 1, fun i => ?_⟩⟩
  simpa using Finset.card_le_univ (supp (z i))

/-- The existence assertion of Example 5.3 of arXiv:1710.09434, for `c ≥ 3`: if `r ≥ 2` is not
a prime power (equivalently, `r` has two distinct prime divisors), the complete `r`-uniform
hypergraph on `(r - 1) * (c - 1) + 1` vertices has a continuous `𝔖_r`-equivariant map from its
box complex to `W_r^{⊕(c-1)} ∖ {0}`. -/
theorem example_5_3_map {r c : ℕ} (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r) (hc : 3 ≤ c) :
    ∃ f : (Fin r → Fin ((r - 1) * (c - 1) + 1) → ℝ) → (Fin r → Fin (c - 1) → ℝ),
      IsSrMap tupAct tupAct
        (boxSpace r {e : Finset (Fin ((r - 1) * (c - 1) + 1)) | e.card = r})
        (Wne r (c - 1)) f := by
  have hverts : r ≤ (r - 1) * (c - 1) + 1 := by
    have h := Nat.mul_le_mul_left (r - 1) (show 1 ≤ c - 1 by omega)
    simp only [Nat.mul_one] at h
    omega
  rw [boxSpace_complete_eq_J hverts]
  set N := (r - 1) * (c - 1)
  obtain ⟨e, he⟩ : ∃ e, c - 1 = e + 1 := ⟨c - 2, by omega⟩
  rw [he]
  obtain ⟨g, hg⟩ := AKS.exists_srMap_X_Wne_of_not_isPrimePow_of_one_le (d := e) hr hnp (by omega)
    (le_of_eq (by show (r - 1) * (c - 1) = _; rw [he])) N
  rw [X_eq_PiSet] at hg
  obtain ⟨L, hL⟩ := exists_srMap_Sigma_of_Pi (by omega) hg
  rw [sigmaSet_const_eq_J] at hL
  exact ⟨L, hL⟩

/-- Example 5.3 of arXiv:1710.09434 for `c ≥ 3`, both directions: for `r ≥ 2`, the box complex
of the complete `r`-uniform hypergraph on `(r - 1) * (c - 1) + 1` vertices has a continuous
`𝔖_r`-equivariant map to `W_r^{⊕(c-1)} ∖ {0}` if and only if `r` is not a prime power. -/
theorem example_5_3_map_iff {r c : ℕ} (hr : 2 ≤ r) (hc : 3 ≤ c) :
    (∃ f : (Fin r → Fin ((r - 1) * (c - 1) + 1) → ℝ) → (Fin r → Fin (c - 1) → ℝ),
      IsSrMap tupAct tupAct
        (boxSpace r {e : Finset (Fin ((r - 1) * (c - 1) + 1)) | e.card = r})
        (Wne r (c - 1)) f) ↔ ¬ IsPrimePow r :=
  ⟨fun h hpp => example_5_3_no_map hpp (by omega) h, fun hnp => example_5_3_map hr hnp hc⟩

end StableKneser
