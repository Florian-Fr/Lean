module

public import TopComb.Index.SphereDegree

@[expose] public section

/-!
# Lemma 5.2: the restriction to the products of equators has degree `0`

Write the paper's `d` as `n + 1`. The products of equators `Y_{n,k} = (Sⁿ)ᵏ ⊂ Y_{n+1,k} = (Sⁿ⁺¹)ᵏ`
(the `k`-tuples of oriented linear hyperplanes) are included by `SphereDegree.equatorPow`, and the
test sphere `S(U_k^{⊕j})` is `SphereDegree.testSphere j k`. Degrees are TauCeti's homological
degrees, for arbitrary orientations of `(Sⁿ)ᵏ` and of `S(U_k^{⊕j})` (they exist for `n ≥ 2`,
`SphereDegree.nonempty_orientation_spherePow`, `SphereDegree.nonempty_orientation_testSphere`).

The paper proves Lemma 5.2 by the vanishing of `H_{k(d−1)}((S^d)^k)` when `d ∤ k(d − 1)`. Here the
inclusion of the equators is homotopic to a constant (`SphereDegree.equatorPow_homotopic_const`),
which gives the degree `0` for every map `ψ` on `Y_{d,k}`, without the divisibility hypothesis
(`lemma_5_2'`).
-/

noncomputable section

open Module TauCeti TopComb TopComb.SphereDegree

namespace GHRTopology

/-- **Lemma 5.2 of arXiv:1502.02975 without the divisibility hypothesis** (with `d = n + 1`):
for `k(d − 1) = (2^k − 1) j − 1 ≥ 1`, the restriction of every continuous map
`ψ : Y_{d,k} → S(U_k^{⊕j})` to the products of equators has degree `0`. -/
theorem lemma_5_2' {j k n : ℕ} [NeZero j] [NeZero k] (hdim : k * n = (2 ^ k - 1) * j - 1)
    (hkn : 1 ≤ k * n)
    (o : HomologicalOrientation (Fin k → Examples.Sphere n) (Fin k → EuclideanSpace ℝ (Fin n))
      (k * n))
    (o' : HomologicalOrientation (testSphere j k) (EuclideanSpace ℝ (Fin ((2 ^ k - 1) * j - 1)))
      (k * n))
    (ψ : C(Fin k → Examples.Sphere (n + 1), testSphere j k)) :
    o.degree o' (finrank_spherePowModel k n) (ψ.comp (equatorPow k n)) = 0 := by
  have hfin : finrank ℝ (testSpace j k) = (2 ^ k - 1) * j - 1 + 1 := Fact.out
  have : Nontrivial (testSpace j k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial (testSphere j k) := nontrivial_sphere
  have : PreconnectedSpace (testSphere j k) := preconnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (by omega : 1 < (2 ^ k - 1) * j - 1 + 1))
  exact degree_comp_equatorPow_eq_zero o o' (by simp [hdim]) ψ

/-- **Lemma 5.2 of arXiv:1502.02975** (with `d = n + 1`). Let `k(d − 1) = (2^k − 1) j − 1` and
`d ∤ k(d − 1)`. For every continuous map `ψ : Y_{d,k} → S(U_k^{⊕j})`, in particular for the
`W_k`-map given by `Δ(j, k) > d`, the restriction `ψ̃ = ψ ∘ ι` to the products of equators
`Y_{d−1,k}` has degree `0`, for every pair of orientations. -/
theorem lemma_5_2 {j k n : ℕ} [NeZero j] [NeZero k] (hdim : k * n = (2 ^ k - 1) * j - 1)
    (hdiv : ¬ (n + 1) ∣ k * n)
    (o : HomologicalOrientation (Fin k → Examples.Sphere n) (Fin k → EuclideanSpace ℝ (Fin n))
      (k * n))
    (o' : HomologicalOrientation (testSphere j k) (EuclideanSpace ℝ (Fin ((2 ^ k - 1) * j - 1)))
      (k * n))
    (ψ : C(Fin k → Examples.Sphere (n + 1), testSphere j k)) :
    o.degree o' (finrank_spherePowModel k n) (ψ.comp (equatorPow k n)) = 0 := by
  have hn : n ≠ 0 := by rintro rfl; exact hdiv (by simp)
  have hk : k ≠ 0 := NeZero.ne k
  exact lemma_5_2' hdim (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hk hn)) o o' ψ

end GHRTopology
