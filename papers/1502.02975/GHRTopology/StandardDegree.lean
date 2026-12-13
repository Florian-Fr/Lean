module

public import TopComb.MassPartition.MomentCurve.StandardDegree

@[expose] public section

/-!
# Lemma 5.6: the degree of the restricted test map of the standard configuration

Write the paper's `d` as `n + 1`, so that `2d = 3j + 1` reads `2(n + 1) = 3j + 1`. The standard
configuration of `j` masses along the moment curve in `ℝᵈ` is `TopComb.MassPartition.stdMass`
(the `l`-th mass is the length measure of the curve parameter on `[2l + 2, 2l + 3]`), and the
normalized restriction `φ̃ : (Sⁿ)² → S(U₂^{⊕j})` of its test map to pairs of linear hyperplanes is
`TopComb.MassPartition.restrictedTestMap`. Degrees are TauCeti's homological degrees, for
arbitrary orientations of `(Sⁿ)²` and of `S(U₂^{⊕j})`.

The degree is computed in the library (`TopComb.MassPartition.degree_restrictedTestMap`) as
`κ (1 − (−1)ⁿ) [j, (j + 1)/2]_{q=−1}` for a sign `κ = ±1`. Here this is evaluated:
`2κ C((j − 1)/2, (j − 1)/4)` for `d` even and `0` for `d` odd (`lemma_5_6`), and `≡ 4 mod 8` for
`j = 2^t + 1`, `t ≥ 2` (`lemma_5_6_two_pow_add_one`). The paper prints `2 C(j, (j − 1)/2)` for
`d` even; see "Differences from the paper" in `README.md`.
-/

noncomputable section

open Module TauCeti TopComb TopComb.SphereDegree TopComb.MassPartition

namespace GHRTopology

/-- **Lemma 5.6 of arXiv:1502.02975** (with `d = n + 1`). Let
`2d = 3j + 1` with `j ≥ 3`. For every pair of orientations of `Y_{d−1,2} = (S^{d−1})²` and of
`S(U₂^{⊕j})`, the normalized restriction `φ̃` of the test map of the standard configuration to
pairs of linear hyperplanes has degree `2κ C((j − 1)/2, (j − 1)/4)` for a sign `κ = ±1` if `d` is
even, and degree `0` if `d` is odd. -/
theorem lemma_5_6 {j n : ℕ} [NeZero j] (hdim : 2 * (n + 1) = 3 * j + 1) (hj : 3 ≤ j)
    (o : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (2 * n))
    (o' : HomologicalOrientation (testSphere j 2) (EuclideanSpace ℝ (Fin ((2 ^ 2 - 1) * j - 1)))
      (2 * n)) :
    (Even (n + 1) → ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
      o.degree o' (finrank_spherePowModel 2 n) (restrictedTestMap hdim) =
        2 * κ * (((j - 1) / 2).choose ((j - 1) / 4) : ℤ)) ∧
    (Odd (n + 1) → o.degree o' (finrank_spherePowModel 2 n) (restrictedTestMap hdim) = 0) := by
  obtain ⟨κ, hκ, h⟩ :=
    degree_restrictedTestMap hdim (by omega) o (finrank_spherePowModel 2 n) o'
  refine ⟨fun he => ⟨κ, hκ, ?_⟩, fun ho => ?_⟩
  · obtain ⟨s, hs⟩ := he
    have hn : Odd n := ⟨s - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, j = 4 * r + 1 := ⟨j / 4, by omega⟩
    have hc : signedCount (4 * r + 1) ((4 * r + 1 + 1) / 2) = ((2 * r).choose r : ℤ) := by
      rw [signedCount_eq, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega,
        show 4 * r + 1 = 2 * (2 * r) + 1 by ring, negOneBinom_odd,
        show (2 * r + 1) / 2 = r by omega]
    rw [h, hn.neg_one_pow, hc, show (4 * r + 1 - 1) / 2 = 2 * r by omega,
      show (4 * r + 1 - 1) / 4 = r by omega]
    ring
  · have hn : Even n := by
      obtain ⟨s, hs⟩ := ho
      exact ⟨s, by omega⟩
    rw [h, hn.neg_one_pow]
    ring

/-- **Lemma 5.6 of arXiv:1502.02975 for `j = 2^t + 1`** (with `d = n + 1`): for `t ≥ 2` and
`2d = 3j + 1`, the degree of `φ̃` is `≡ 4 mod 8`, for every pair of orientations. In particular it
is not divisible by `8`, which is what the proof of Theorem 5.1 uses. -/
theorem lemma_5_6_two_pow_add_one {t n : ℕ} (ht : 2 ≤ t)
    (hdim : 2 * (n + 1) = 3 * (2 ^ t + 1) + 1)
    (o : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (2 * n))
    (o' : HomologicalOrientation (testSphere (2 ^ t + 1) 2)
      (EuclideanSpace ℝ (Fin ((2 ^ 2 - 1) * (2 ^ t + 1) - 1))) (2 * n)) :
    o.degree o' (finrank_spherePowModel 2 n) (restrictedTestMap hdim) ≡ 4 [ZMOD 8] := by
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ t = 4 * a ∧ 2 ^ (t - 1) = 2 * a := by
    refine ⟨2 ^ (t - 2), ?_, ?_⟩
    · rw [show t = t - 2 + 2 by omega, pow_add]
      norm_num [mul_comm]
    · rw [show t - 1 = t - 2 + 1 by omega, pow_succ, mul_comm]
  have ha1 : 1 ≤ a := by
    have := Nat.one_le_two_pow (n := t)
    omega
  obtain ⟨κ, hκ, h⟩ :=
    degree_restrictedTestMap hdim (by omega) o (finrank_spherePowModel 2 n) o'
  have hn : Odd n := ⟨3 * a, by omega⟩
  have hsc : signedCount (2 ^ t + 1) ((2 ^ t + 1 + 1) / 2) ≡ 2 [ZMOD 4] := by
    rw [show (2 ^ t + 1 + 1) / 2 = 2 ^ (t - 1) + 1 by omega]
    exact signedCount_two_pow_add_one ht
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hsc.symm
  rw [h, hn.neg_one_pow, show signedCount (2 ^ t + 1) ((2 ^ t + 1 + 1) / 2) = 2 + 4 * m by omega]
  refine Int.modEq_iff_dvd.2 ?_
  rcases hκ with rfl | rfl
  · exact ⟨-m, by ring⟩
  · exact ⟨1 + m, by ring⟩

end GHRTopology
