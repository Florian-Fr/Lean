module

public import TopComb.TransformationGroups.BrieskornOrthogonal
public import TopComb.TransformationGroups.BrieskornVariety

/-!
# Actions on Brieskorn varieties: Section V.9

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Lemma V.9.1 (p. 273), Theorem V.9.4 (p. 279) and Corollary V.9.5 (p. 280).

Encodings. `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, acting on `ℂⁿ = EuclideanSpace ℂ (Fin n)`
as a subgroup of `U(n)`: `(A z)ᵢ = ∑ⱼ Aᵢⱼ zⱼ` (the instance
`TopComb.orthogonalGroupComplexMulAction`, scoped in `TopComb.OrthogonalComplex`, which acts on
real and imaginary parts). The orbit map
is the projection to `orbitRel.Quotient`, and "the orbit map can be identified with `f`" is a
homeomorphism of the orbit space with the target of `f` carrying the orbit of `z` to `f(z)`.

For `a = (a₀, …, aₙ)` the Brieskorn variety `W_a^{2n-1} ⊆ ℂⁿ⁺¹` is the subspace
`TopComb.Brieskorn a` of `EuclideanSpace ℂ (Fin (n + 1))` of the points with `‖z‖ = 1` and
`z₀^{a₀} + ⋯ + zₙ^{aₙ} = 0`. Homology is read as Čech cohomology with integer coefficients
`TopComb.Cech.cohomology PUnit.{1} X ∅ TopComb.Cech.intCoeff i`, and an integral (co)homology
`m`-sphere is `TopComb.Cech.IsIntCohomologySphere X m` (`Ȟⁱ(X; ℤ)` free of rank `1` for `i = 0`
and `i = m`, zero otherwise).

* Lemma V.9.1: `lemma_V_9_1`.
* Theorem V.9.4: `theorem_V_9_4`.
* Corollary V.9.5: `corollary_V_9_5`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix TopComb TopComb.Cech
open scoped TopComb.OrthogonalComplex

namespace CompactTransformationGroups

/-- **Lemma V.9.1** (p. 273). For the action of `O(n)` on `ℂⁿ` as a subgroup of `U(n)`, `n ≥ 2`,
the orbit map can be identified with the map `ℂⁿ → V = {(r, μ) ∈ ℝ × ℂ | |μ| ≤ r}` given by
`(z₁, …, zₙ) ↦ (|z₁|² + ⋯ + |zₙ|², z₁² + ⋯ + zₙ²)`. -/
theorem lemma_V_9_1 {n : ℕ} (hn : 2 ≤ n) :
    (∀ (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n),
      (A • z) i = ∑ j, ((A : Matrix (Fin n) (Fin n) ℝ) i j : ℂ) * z j) ∧
    ∃ e : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℂ (Fin n)) ≃ₜ
        {p : ℝ × ℂ // ‖p.2‖ ≤ p.1},
      ∀ z, (e (Quotient.mk _ z) : ℝ × ℂ) = (∑ j, ‖z j‖ ^ 2, ∑ j, z j ^ 2) :=
  ⟨orthogonalGroup_smul_apply, orthogonalOrbitHomeomorph hn, orthogonalOrbitHomeomorph_mk hn⟩

/-- **Theorem V.9.4** (p. 279). Let `a = (a₀, …, aₙ)` with the `aᵢ` positive integers. If `a₀` is
relatively prime to each `aⱼ` for `j ≠ 0`, then `a₀ β = 0` for every element
`β ∈ Ȟⁱ(W_a^{2n-1}; ℤ)` with `0 < i < 2n - 1`. -/
theorem theorem_V_9_4 {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (h₀ : ∀ j, j ≠ 0 → Nat.Coprime (a 0) (a j)) {i : ℕ} (hi₀ : 0 < i) (hi : i < 2 * n - 1)
    (β : cohomology PUnit.{1} (Brieskorn a) ∅ intCoeff.{0} i) : a 0 • β = 0 := by
  have hn : 1 ≤ n := by omega
  exact Brieskorn.smul_eq_zero ha h₀ (by simp; omega) hi₀ (by simpa using hi) β

/-- **Corollary V.9.5** (p. 280). Let `a = (a₀, …, aₙ)` with the `aᵢ` positive integers. If there
are at least two values of `i` for which `aᵢ` is relatively prime to all `aⱼ` for `j ≠ i`, then
`W_a^{2n-1}` is an integral (Čech) cohomology `(2n - 1)`-sphere. -/
theorem corollary_V_9_5 {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (h : ∃ k l, k ≠ l ∧ (∀ j, j ≠ k → Nat.Coprime (a k) (a j)) ∧
      ∀ j, j ≠ l → Nat.Coprime (a l) (a j)) :
    IsIntCohomologySphere (Brieskorn a) (2 * n - 1) := by
  obtain ⟨k, l, hkl, hk, hl⟩ := h
  have hcard : 2 ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    rcases n with _ | n
    · exact absurd (Fin.ext (by have := k.2; have := l.2; omega)) hkl
    · omega
  simpa using Brieskorn.isIntCohomologySphere ha hkl hk hl hcard

end CompactTransformationGroups
