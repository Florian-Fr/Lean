module

public import FanCovering.Colorful
public import FanCovering.Masses

@[expose] public section

/-!
# The colorful ham sandwich theorem: Corollary 5.3

`corollary_5_3` follows from Theorem 2.6 (`theorem_2_6_eq`) with
`A_i^{(j)} = {(z, b) ∈ Sᵈ | μ_i^{(j)}(H⁺) − μ_i^{(j)}(H⁻) ≥ c}`, as Corollary 5.1 follows from
Theorem 1.2. Theorem 2.6 needs `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ`, so the statement
assumes that no hyperplane has `μ_i^{(j)}(H⁺) − μ_i^{(j)}(H⁻) ≥ c` and
`μ_i^{(ℓ)}(H⁻) − μ_i^{(ℓ)}(H⁺) ≥ c` for an index `i` and colors `j ≠ ℓ`, together with the
covering condition `|μ_ℓ^{(j)}(H⁺) − μ_ℓ^{(j)}(H⁻)| ≥ c` of Corollary 5.1 for every color.
The printed hypothesis, with the two alternatives for a color `j` exclusive, holds for no
masses (`corollary_5_3_hypothesis_empty`): the two alternatives split the connected
sphere of parameters into two disjoint nonempty closed sets.
-/

noncomputable section

open Set MeasureTheory TopComb TopComb.Examples

namespace FanCovering

/-- **Corollary 5.3 (colorful ham sandwich).** Let `x₀, …, x_M ∈ ℝᵉ` and let `μ_i^{(j)}`
(`j ∈ [e + 2]`, `i ∈ [M + 1]`) be masses on `ℝ^{e+1}`, and let `c > 0` be such that every
affine hyperplane `H` and every color `j` have an `ℓ` with
`|μ_ℓ^{(j)}(H⁺) − μ_ℓ^{(j)}(H⁻)| ≥ c`, and no `H`, `i` and `j ≠ ℓ` have both
`μ_i^{(j)}(H⁺) − μ_i^{(j)}(H⁻) ≥ c` and `μ_i^{(ℓ)}(H⁻) − μ_i^{(ℓ)}(H⁺) ≥ c`. Then there are an
affine hyperplane `H`, disjoint `S, T` with `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅` and an
injective `π : S ∪ T → [e + 2]` with `μ_i^{(π i)}(H⁺) − μ_i^{(π i)}(H⁻) ≥ c` for `i ∈ S` and
`μ_i^{(π i)}(H⁻) − μ_i^{(π i)}(H⁺) ≥ c` for `i ∈ T`. Corollary 5.3 of arXiv:2509.07247. -/
theorem corollary_5_3 {e M : ℕ} (x : Fin (M + 1) → Fin e → ℝ)
    (μ : Fin (e + 2) → Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (e + 1))))
    (hμ : ∀ j i, IsMass (μ j i)) (c : ℝ) (hc : 0 < c)
    (hcov : ∀ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 → ∀ b : ℝ, ∀ j, ∃ ℓ,
      c ≤ |(μ j ℓ).real (upperHalf z b) - (μ j ℓ).real (lowerHalf z b)|)
    (hcross : ∀ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 → ∀ b : ℝ, ∀ i j ℓ, j ≠ ℓ →
      ¬(c ≤ (μ j i).real (upperHalf z b) - (μ j i).real (lowerHalf z b) ∧
        c ≤ (μ ℓ i).real (lowerHalf z b) - (μ ℓ i).real (upperHalf z b))) :
    ∃ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 ∧ ∃ b : ℝ, ∃ S T : Finset (Fin (M + 1)),
      Disjoint S T ∧ (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ π : Fin (M + 1) → Fin (e + 2), Set.InjOn π ↑(S ∪ T) ∧
      (∀ i ∈ S, c ≤ (μ (π i) i).real (upperHalf z b) - (μ (π i) i).real (lowerHalf z b)) ∧
      ∀ i ∈ T, c ≤ (μ (π i) i).real (lowerHalf z b) - (μ (π i) i).real (upperHalf z b) := by
  have hc1 : c ≤ 1 := by
    obtain ⟨ℓ, hℓ⟩ := hcov (EuclideanSpace.single 0 1) (by simp) 0 0
    exact hℓ.trans (abs_halfDiff_le_one (hμ 0 ℓ) _ _)
  -- the degenerate parameters `z = 0` give `±1` for every mass
  have hdeg : ∀ zb : Sphere (e + 1), zvec zb = 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j i, halfDiff (μ j i) (zvec zb) (bval zb) = s := fun zb hz => by
    rcases (bval_ne_zero_of_zvec_eq_zero hz).lt_or_gt with hb | hb
    · exact ⟨1, Or.inl rfl, fun j i => by rw [hz, halfDiff_zero_of_neg (hμ j i) hb]⟩
    · exact ⟨-1, Or.inr rfl, fun j i => by rw [hz, halfDiff_zero_of_pos (hμ j i) hb]⟩
  let A : Fin (e + 2) → Fin (M + 1) → Set (Sphere (e + 1)) :=
    fun j i => {zb | c ≤ halfDiff (μ j i) (zvec zb) (bval zb)}
  have hneg : ∀ j i (zb : Sphere (e + 1)), -zb ∈ A j i ↔
      c ≤ -halfDiff (μ j i) (zvec zb) (bval zb) := fun j i zb => by
    change c ≤ halfDiff _ (zvec (-zb)) (bval (-zb)) ↔ _
    rw [zvec_neg, bval_neg, halfDiff_neg]
  have hA : ∀ j i, IsClosed (A j i) := fun j i =>
    isClosed_le continuous_const (continuous_halfDiff (hμ j i))
  have hcovA : ∀ j zb, ∃ i, zb ∈ A j i ∨ -zb ∈ A j i := fun j zb => by
    by_cases hz : zvec zb = 0
    · obtain ⟨s, hs, hs'⟩ := hdeg zb hz
      refine ⟨0, ?_⟩
      rw [hneg]
      change c ≤ halfDiff _ _ _ ∨ c ≤ -halfDiff _ _ _
      rw [hs']
      rcases hs with rfl | rfl
      · exact Or.inl hc1
      · exact Or.inr (by rw [neg_neg]; exact hc1)
    · obtain ⟨ℓ, hℓ⟩ := hcov _ hz (bval zb) j
      refine ⟨ℓ, ?_⟩
      rw [hneg]
      rcases le_abs'.1 hℓ with h | h
      · right; rw [halfDiff_def]; linarith
      · left; exact h
  have hC : CrossDisjoint A := fun i j ℓ hjl zb h h' => by
    rw [hneg] at h'
    change c ≤ halfDiff _ _ _ at h
    by_cases hz : zvec zb = 0
    · obtain ⟨s, hs, hs'⟩ := hdeg zb hz
      rw [hs'] at h h'
      linarith
    · refine hcross _ hz (bval zb) i j ℓ hjl ⟨h, ?_⟩
      rw [halfDiff_def] at h'
      linarith
  obtain ⟨S, T, hST, hmeet, π, hπ, zb, hzS, hzT⟩ := theorem_2_6_eq A hA hcovA hC x
  have hT' : ∀ i ∈ T, c ≤ -halfDiff (μ (π i) i) (zvec zb) (bval zb) := fun i hi =>
    (hneg _ _ _).1 (hzT i hi)
  have hz : zvec zb ≠ 0 := by
    intro hz
    obtain ⟨p, hpS, hpT⟩ := hmeet
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hpS
    have hT : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hpT
    obtain ⟨i, hi⟩ := hS
    obtain ⟨k, hk⟩ := hT
    obtain ⟨s, -, hs'⟩ := hdeg zb hz
    have h₁ : c ≤ halfDiff _ _ _ := hzS i hi
    have h₂ := hT' k hk
    rw [hs'] at h₁ h₂
    linarith
  refine ⟨zvec zb, hz, bval zb, S, T, hST, hmeet, π, hπ, fun i hi => hzS i hi, fun i hi => ?_⟩
  have := hT' i hi
  rw [halfDiff_def] at this
  linarith

/-- The hypothesis of Corollary 5.3 as printed, with the two alternatives for a color exclusive,
holds for no masses: there is a hyperplane `H` and a color `j` such that either some
`ℓ` has `μ_ℓ^{(j)}(H⁺) − μ_ℓ^{(j)}(H⁻) ≥ c` and some `k` has `μ_k^{(j)}(H⁻) − μ_k^{(j)}(H⁺) ≥ c`,
or neither. -/
theorem corollary_5_3_hypothesis_empty {e M : ℕ}
    (μ : Fin (e + 2) → Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (e + 1))))
    (hμ : ∀ j i, IsMass (μ j i)) (c : ℝ) (hc : 0 < c) :
    ¬∀ z : EuclideanSpace ℝ (Fin (e + 1)), z ≠ 0 → ∀ b : ℝ, ∀ j,
      ((∃ ℓ, c ≤ (μ j ℓ).real (upperHalf z b) - (μ j ℓ).real (lowerHalf z b)) ↔
        ¬∃ k, c ≤ (μ j k).real (lowerHalf z b) - (μ j k).real (upperHalf z b)) := by
  intro H
  have hc1 : c ≤ 1 := by
    have h := H (EuclideanSpace.single 0 1) (by simp) 0 0
    by_cases h1 : ∃ ℓ, c ≤ (μ 0 ℓ).real (upperHalf (EuclideanSpace.single 0 1) 0) -
        (μ 0 ℓ).real (lowerHalf (EuclideanSpace.single 0 1) 0)
    · obtain ⟨ℓ, hℓ⟩ := h1
      exact hℓ.trans ((le_abs_self _).trans (abs_halfDiff_le_one (hμ 0 ℓ) _ _))
    · obtain ⟨ℓ, hℓ⟩ := not_not.1 (mt h.2 h1)
      have := abs_halfDiff_le_one (hμ 0 ℓ) (EuclideanSpace.single 0 1) 0
      rw [halfDiff_def, abs_le] at this
      linarith
  let P : Set (Sphere (e + 1)) := {zb | ∃ ℓ, c ≤ halfDiff (μ 0 ℓ) (zvec zb) (bval zb)}
  let N : Set (Sphere (e + 1)) := {zb | ∃ k, c ≤ -halfDiff (μ 0 k) (zvec zb) (bval zb)}
  have hP : IsClosed P := by
    have : P = ⋃ ℓ, {zb | c ≤ halfDiff (μ 0 ℓ) (zvec zb) (bval zb)} := by ext; simp [P]
    rw [this]
    exact isClosed_iUnion_of_finite fun ℓ =>
      isClosed_le continuous_const (continuous_halfDiff (hμ 0 ℓ))
  have hN : IsClosed N := by
    have : N = ⋃ k, {zb | c ≤ -halfDiff (μ 0 k) (zvec zb) (bval zb)} := by ext; simp [N]
    rw [this]
    exact isClosed_iUnion_of_finite fun k =>
      isClosed_le continuous_const (continuous_halfDiff (hμ 0 k)).neg
  -- off the degenerate parameters, `P` and `N` are complementary by the hypothesis
  have hPN : ∀ zb, zb ∈ P ↔ zb ∉ N := fun zb => by
    by_cases hz : zvec zb = 0
    · rcases (bval_ne_zero_of_zvec_eq_zero hz).lt_or_gt with hb | hb
      · simp only [P, N, mem_ofPred_eq, hz, halfDiff_zero_of_neg (hμ 0 _) hb]
        constructor
        · rintro - ⟨k, hk⟩; linarith
        · exact fun _ => ⟨0, hc1⟩
      · simp only [P, N, mem_ofPred_eq, hz, halfDiff_zero_of_pos (hμ 0 _) hb]
        constructor
        · rintro ⟨k, hk⟩; linarith
        · exact fun h => absurd ⟨0, by rw [neg_neg]; exact hc1⟩ h
    · have h := H _ hz (bval zb) 0
      have e1 : ∀ k, (c ≤ (μ 0 k).real (lowerHalf (zvec zb) (bval zb)) -
          (μ 0 k).real (upperHalf (zvec zb) (bval zb))) ↔
          c ≤ -halfDiff (μ 0 k) (zvec zb) (bval zb) := fun k => by
        rw [halfDiff_def, neg_sub]
      simp only [e1] at h
      exact h
  have hclopen : IsClopen P := by
    refine ⟨hP, ?_⟩
    have : P = Nᶜ := by ext zb; rw [mem_compl_iff, hPN]
    rw [this]
    exact hN.isOpen_compl
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (e + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
    omega
  have : PathConnectedSpace (Sphere (e + 1)) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨zb, r, hr, hzr, hbr⟩ := exists_sphere_param (0 : EuclideanSpace ℝ (Fin (e + 1)))
    (-1) (Or.inr (by norm_num))
  rw [smul_zero] at hzr
  have hb : bval zb < 0 := by rw [hbr]; linarith
  have hmem : zb ∈ P := ⟨0, by rw [hzr, halfDiff_zero_of_neg (hμ 0 0) hb]; exact hc1⟩
  have hnot : -zb ∉ P := by
    rw [hPN, not_not]
    refine ⟨0, ?_⟩
    rw [zvec_neg, bval_neg, halfDiff_neg, neg_neg, hzr, halfDiff_zero_of_neg (hμ 0 0) hb]
    exact hc1
  rcases isClopen_iff.1 hclopen with h | h
  · rw [h] at hmem; exact hmem
  · exact hnot (h ▸ mem_univ _)

end FanCovering
