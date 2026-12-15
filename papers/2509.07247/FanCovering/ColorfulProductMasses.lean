module

public import FanCovering.ColorfulProduct
public import FanCovering.Masses

@[expose] public section

/-!
# Colorful chessboard partitions: Theorem 6.5

`theorem_6_5` follows from Theorem 6.4 (`theorem_6_4`) with
`A_i^{(j)} = {(H₁, H₂) | ρ_{μ_i^{(j)}}(H₁, H₂) ≥ c}` on the parameter space `Sᵈ × S^{d−1}` of
Theorem 6.3 (`theorem_6_3_sphere`). Theorem 6.4 needs `A_i^{(j)} ∩ g₁A_i^{(k)} = ∅` and
`A_i^{(j)} ∩ g₂A_i^{(k)} = ∅` for `j ≠ k`, so the statement assumes that no pair `(H₁, H₂)` has
`ρ_{μ_i^{(j)}}(H₁, H₂) ≥ c` and `ρ_{μ_i^{(k)}}(H₁, H₂) ≤ −c` for an index `i` and colors `j ≠ k`,
together with the covering condition `|ρ_{μ_ℓ^{(j)}}(H₁, H₂)| ≥ c` of Theorem 6.3 for every color.
The printed hypothesis, with the two alternatives for a color `j` exclusive, holds for no
masses (`theorem_6_5_hypothesis_empty`): for a fixed `H₂`, the two alternatives split the
connected sphere of parameters of `H₁` into two disjoint nonempty closed sets.
-/

noncomputable section

open Set MeasureTheory TopComb TopComb.Examples

namespace FanCovering

/-- **Theorem 6.5.** Let `d = 2ᵗ`, `x₀, …, x_M ∈ ℝ^{2d−2}`, let `μ_i^{(j)}` (`j ∈ [2d]`) be masses
on `ℝᵈ`, and let `c ∈ ℝ` be such that for every hyperplane `H₁ = H(z, b)`, every hyperplane
`H₂ = H(w, 0)` through the origin and every color `j` some `ℓ` has `|ρ_{μ_ℓ^{(j)}}(H₁, H₂)| ≥ c`,
and no such pair, index `i` and colors `j ≠ k` have both `ρ_{μ_i^{(j)}}(H₁, H₂) ≥ c` and
`ρ_{μ_i^{(k)}}(H₁, H₂) ≤ −c`. Then there are hyperplanes `H₁` and `H₂ = H(w, 0)`, disjoint `S`,
`T` with `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`, and `π` injective on `S ∪ T` with
`ρ_{μ_i^{(π i)}}(H₁, H₂) ≥ c` for `i ∈ S` and `ρ_{μ_i^{(π i)}}(H₁, H₂) ≤ −c` for `i ∈ T`.
Theorem 6.5 of arXiv:2509.07247. -/
theorem theorem_6_5 (t M : ℕ) (x : Fin (M + 1) → Fin (2 * 2 ^ t - 2) → ℝ)
    (μ : Fin (2 * 2 ^ t) → Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (2 ^ t))))
    (hμ : ∀ j i, IsMass (μ j i)) (c : ℝ)
    (hcov : ∀ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 → ∀ (b : ℝ)
      (w : EuclideanSpace ℝ (Fin (2 ^ t))), w ≠ 0 → ∀ j, ∃ ℓ, c ≤ |chess (μ j ℓ) z b w|)
    (hcross : ∀ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 → ∀ (b : ℝ)
      (w : EuclideanSpace ℝ (Fin (2 ^ t))), w ≠ 0 → ∀ i j k, j ≠ k →
        ¬(c ≤ chess (μ j i) z b w ∧ chess (μ k i) z b w ≤ -c)) :
    ∃ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 ∧ ∃ (b : ℝ) (w : EuclideanSpace ℝ (Fin (2 ^ t))),
      w ≠ 0 ∧ ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
        (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
        ∃ π : Fin (M + 1) → Fin (2 * 2 ^ t), Set.InjOn π ↑(S ∪ T) ∧
          (∀ i ∈ S, c ≤ chess (μ (π i) i) z b w) ∧ ∀ i ∈ T, chess (μ (π i) i) z b w ≤ -c := by
  have hd : 0 < 2 ^ t := Nat.two_pow_pos t
  let ρ : Fin (2 * 2 ^ t) → Fin (M + 1) → Sphere (2 ^ t) × Sphere (2 ^ t - 1) → ℝ :=
    fun j i v => chess (μ j i) (zvec v.1) (bval v.1) (wvec v.2)
  -- every parameter has a hyperplane `H₁ = H(z, b)` with the same defects
  have htr : ∀ v : Sphere (2 ^ t) × Sphere (2 ^ t - 1), ∃ z : EuclideanSpace ℝ (Fin (2 ^ t)),
      z ≠ 0 ∧ ∃ b : ℝ, ∀ j i, chess (μ j i) z b (wvec v.2) = ρ j i v := fun v => by
    obtain ⟨z, hz, b, hzb⟩ := exists_hyperplane_ae_eq hd (μ := fun p : Fin (2 * 2 ^ t) ×
      Fin (M + 1) => μ p.1 p.2) (fun p => hμ p.1 p.2) v.1
    exact ⟨z, hz, b, fun j i => chess_congr (hzb (j, i)).1 (hzb (j, i)).2 _⟩
  have hg₁ : ∀ j i v, ρ j i (g₁ v) = -ρ j i v := fun j i v => by
    simp only [ρ, g₁, zvec_neg, bval_neg, chess_neg_left]
  have hg₂ : ∀ j i v, ρ j i (g₂ v) = -ρ j i v := fun j i v => by
    simp only [ρ, g₂, wvec_neg, chess_neg_right]
  let A : Fin (2 * 2 ^ t) → Fin (M + 1) → Set (Sphere (2 ^ t) × Sphere (2 ^ t - 1)) :=
    fun j i => {v | c ≤ ρ j i v}
  have hA : ∀ j i, IsClosed (A j i) := fun j i =>
    isClosed_le continuous_const (continuous_chess hd (hμ j i))
  have hcross' : ∀ i j k, j ≠ k → ∀ v, c ≤ ρ j i v → ρ k i v ≤ -c → False :=
    fun i j k hjk v h h' => by
      obtain ⟨z, hz, b, hzb⟩ := htr v
      exact hcross z hz b _ (wvec_ne_zero hd v.2) i j k hjk ⟨by rwa [hzb], by rwa [hzb]⟩
  have hdA : ∀ i j k, j ≠ k → ∀ v ∈ A j i, g₁ v ∉ A k i ∧ g₂ v ∉ A k i := by
    intro i j k hjk v hv
    refine ⟨fun h => hcross' i j k hjk v hv ?_, fun h => hcross' i j k hjk v hv ?_⟩
    · have h' : c ≤ ρ k i (g₁ v) := h
      rw [hg₁] at h'; linarith
    · have h' : c ≤ ρ k i (g₂ v) := h
      rw [hg₂] at h'; linarith
  have hcovA : ∀ j v, ∃ i, v ∈ A j i ∨ g₁ v ∈ A j i ∨ g₂ v ∈ A j i ∨ g₁ (g₂ v) ∈ A j i := by
    intro j v
    obtain ⟨z, hz, b, hzb⟩ := htr v
    obtain ⟨ℓ, hℓ⟩ := hcov z hz b _ (wvec_ne_zero hd v.2) j
    rw [hzb] at hℓ
    refine ⟨ℓ, ?_⟩
    rcases le_abs'.1 hℓ with h | h
    · right; left
      show c ≤ ρ j ℓ (g₁ v)
      rw [hg₁]; linarith
    · left; exact h
  obtain ⟨S, T, hST, hmeet, π, hπ, α, β, v, hS, hT⟩ := theorem_6_4 t M A hA hdA hcovA x
  have hS' : ∀ i ∈ S, ρ (π i) i v ≤ -c := fun i hi => by
    have := hS i hi
    simp only [act₁₂] at this
    split_ifs at this
    · have h' : c ≤ ρ (π i) i (g₁ v) := this
      rw [hg₁] at h'; linarith
    · have h' : c ≤ ρ (π i) i (g₂ v) := this
      rw [hg₂] at h'; linarith
  have hT' : ∀ i ∈ T, c ≤ ρ (π i) i v := fun i hi => by
    have := hT i hi
    simp only [act₀₃] at this
    split_ifs at this
    · have h' : c ≤ ρ (π i) i (g₁ (g₂ v)) := this
      rwa [hg₁, hg₂, neg_neg] at h'
    · exact this
  obtain ⟨z, hz, b, hzb⟩ := htr v
  refine ⟨z, hz, b, wvec v.2, wvec_ne_zero hd v.2, T, S, hST.symm, by rwa [Set.inter_comm], π,
    by rwa [Finset.union_comm], fun i hi => ?_, fun i hi => ?_⟩
  · rw [hzb]; exact hT' i hi
  · rw [hzb]; exact hS' i hi

/-- The hypothesis of Theorem 6.5 as printed, with the two alternatives for a color exclusive,
holds for no masses: there are hyperplanes `H₁`, `H₂` and a color `j` such that either some `ℓ`
has `ρ_{μ_ℓ^{(j)}}(H₁, H₂) ≥ c` and some `k` has `ρ_{μ_k^{(j)}}(H₁, H₂) ≤ −c`, or neither. -/
theorem theorem_6_5_hypothesis_empty (t M : ℕ)
    (μ : Fin (2 * 2 ^ t) → Fin (M + 1) → Measure (EuclideanSpace ℝ (Fin (2 ^ t))))
    (hμ : ∀ j i, IsMass (μ j i)) (c : ℝ) :
    ¬∀ z : EuclideanSpace ℝ (Fin (2 ^ t)), z ≠ 0 → ∀ (b : ℝ)
      (w : EuclideanSpace ℝ (Fin (2 ^ t))), w ≠ 0 → ∀ j,
        ((∃ ℓ, c ≤ chess (μ j ℓ) z b w) ↔ ¬∃ k, chess (μ j k) z b w ≤ -c) := by
  intro H
  have hd : 0 < 2 ^ t := Nat.two_pow_pos t
  let j₀ : Fin (2 * 2 ^ t) := ⟨0, by positivity⟩
  obtain ⟨w₀⟩ := sphere_nonempty (2 ^ t - 1)
  let ρ : Fin (M + 1) → Sphere (2 ^ t) → ℝ := fun ℓ u =>
    chess (μ j₀ ℓ) (zvec u) (bval u) (wvec w₀)
  have hρc : ∀ ℓ, Continuous (ρ ℓ) := fun ℓ =>
    (continuous_chess hd (hμ j₀ ℓ)).comp (f := fun u : Sphere (2 ^ t) => (u, w₀))
      (continuous_id.prodMk continuous_const)
  have hρneg : ∀ ℓ u, ρ ℓ (-u) = -ρ ℓ u := fun ℓ u => by
    simp only [ρ, zvec_neg, bval_neg, chess_neg_left]
  let P : Set (Sphere (2 ^ t)) := {u | ∃ ℓ, c ≤ ρ ℓ u}
  let N : Set (Sphere (2 ^ t)) := {u | ∃ k, ρ k u ≤ -c}
  have hP : IsClosed P := by
    have : P = ⋃ ℓ, {u | c ≤ ρ ℓ u} := by ext; simp [P]
    rw [this]
    exact isClosed_iUnion_of_finite fun ℓ => isClosed_le continuous_const (hρc ℓ)
  have hN : IsClosed N := by
    have : N = ⋃ k, {u | ρ k u ≤ -c} := by ext; simp [N]
    rw [this]
    exact isClosed_iUnion_of_finite fun k => isClosed_le (hρc k) continuous_const
  have hPN : ∀ u, u ∈ P ↔ u ∉ N := fun u => by
    obtain ⟨z, hz, b, hzb⟩ := exists_hyperplane_ae_eq hd (hμ j₀) u
    have h := H z hz b (wvec w₀) (wvec_ne_zero hd w₀) j₀
    have e : ∀ ℓ, chess (μ j₀ ℓ) z b (wvec w₀) = ρ ℓ u := fun ℓ =>
      chess_congr (hzb ℓ).1 (hzb ℓ).2 _
    simp only [e] at h
    exact h
  have hPneg : ∀ u, -u ∈ P ↔ u ∈ N := fun u => by
    simp only [P, N, mem_ofPred_eq, hρneg]
    constructor
    · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, by linarith⟩
    · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, by linarith⟩
  have hclopen : IsClopen P := by
    refine ⟨hP, ?_⟩
    have : P = Nᶜ := by ext u; rw [mem_compl_iff, hPN]
    rw [this]
    exact hN.isOpen_compl
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 ^ t + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
    omega
  have : PathConnectedSpace (Sphere (2 ^ t)) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨u₀⟩ := sphere_nonempty (2 ^ t)
  rcases isClopen_iff.1 hclopen with h | h
  · have hN0 : u₀ ∈ N := by
      by_contra hn
      have := (hPN u₀).2 hn
      rw [h] at this
      exact this
    have := (hPneg u₀).2 hN0
    rw [h] at this
    exact this
  · have h1 : u₀ ∈ P := h ▸ mem_univ _
    have h2 : -u₀ ∈ P := h ▸ mem_univ _
    exact (hPN u₀).1 h1 ((hPneg u₀).1 h2)

end FanCovering
