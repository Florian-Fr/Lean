module

public import TopComb.MassPartition.Scheme

@[expose] public section

/-!
# Section 2: the configuration space / test map scheme

Section 2 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Topology of the
Grünbaum–Hadwiger–Ramos hyperplane mass partition problem* (arXiv:1502.02975). Oriented affine
hyperplanes of `ℝ^d`, including the two at infinity, are the points of `S^d`
(`TopComb.Examples.Sphere d`); `Y_{d,k} = (S^d)^k`, and the free part
`Z_{d,k} = {x | x_r ≠ ±x_s for r ≠ s}` is `TopComb.MassPartition.freeConfig d k`. The group
`W_k = (ℤ/2)^k ⋊ 𝔖_k` (`Wk k`) acts by `wkAct` on `Y_{d,k}` and by `tgtAct` on
`WkTarget j k = (ℝ^{(ℤ/2)^k})^j`; a `W_k`-map on `S ⊆ Y_{d,k}` (`IsWkMapOn S F`) is continuous on
`S`, takes values in `U_k^{⊕j}` there (coordinate sum zero in each block) and is equivariant. The
test map of `j` masses is `testMap μ`, with `ψ_M` its restriction to `Z_{d,k}`.

"There is no `W_k`-map `Y_{d,k} → S(U_k^{⊕j})`" is stated as "every `W_k`-map `Y_{d,k} → U_k^{⊕j}`
has a zero"; the two are equivalent by
`TopComb.MassPartition.forall_exists_zero_iff_not_exists_sphere`.

* `proposition_2_1_1`, `proposition_2_1_2`: Proposition 2.1;
* `testMap_isWkMap`: the test map is a `W_k`-map;
* `exists_zero_testMap_iff_free`: for masses that are not all zero, `0 ∈ im φ_M` iff
  `0 ∈ im ψ_M` (the remark after Proposition 2.1);
* `forall_exists_zero_of_free`: if every `W_k`-map on `Z_{d,k}` has a zero, so does every
  `W_k`-map on `Y_{d,k}` (the same remark).
-/

noncomputable section

open MeasureTheory Set TopComb.MassPartition

namespace GHRTopology

variable {d k j : ℕ}

/-- The test map `φ_M` of `j` masses is a `W_k`-map `Y_{d,k} → U_k^{⊕j}` (Section 2.4 of
arXiv:1502.02975). -/
theorem testMap_isWkMap (μ : Fin j → Measure (E d)) (hμ : ∀ l, IsMass (μ l)) :
    IsWkMapOn univ (testMap (k := k) μ) :=
  isWkMapOn_testMap hμ

/-- **Proposition 2.1(1)** of arXiv:1502.02975: for `d ≥ 1`, if the test map `φ_M` of `j` masses has
a zero on `Y_{d,k}`, or its restriction `ψ_M` has one on `Z_{d,k}`, then `k` affine hyperplanes
equipartition all `j` masses. -/
theorem proposition_2_1_1 (hd : 1 ≤ d) (μ : Fin j → Measure (E d)) (hμ : ∀ l, IsMass (μ l))
    (h : (∃ x : Fin k → TopComb.Examples.Sphere d, testMap μ x = 0) ∨
      ∃ x ∈ freeConfig d k, testMap μ x = 0) :
    ∃ (u : Fin k → E d) (a : Fin k → ℝ), ∀ l, IsEquipartitionK (μ l) u a := by
  obtain ⟨x, hx⟩ : ∃ x : Fin k → TopComb.Examples.Sphere d, testMap μ x = 0 := by
    rcases h with h | ⟨x, -, hx⟩
    · exact h
    · exact ⟨x, hx⟩
  exact exists_isEquipartitionK_of_testMap_eq_zero hd hμ hx

/-- **Proposition 2.1(2)** of arXiv:1502.02975 ("no `W_k`-map into the sphere `S(U_k^{⊕j})`"
stated as "every `W_k`-map into `U_k^{⊕j}` has a zero"): for `d ≥ 1`, if every `W_k`-map
`Y_{d,k} → U_k^{⊕j}` has a zero, or every `W_k`-map `Z_{d,k} → U_k^{⊕j}` has a zero, then
`Δ(j, k) ≤ d`. -/
theorem proposition_2_1_2 (hd : 1 ≤ d)
    (h : (∀ F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k, IsWkMapOn univ F →
        ∃ x ∈ univ, F x = 0) ∨
      ∀ F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k, IsWkMapOn (freeConfig d k) F →
        ∃ x ∈ freeConfig d k, F x = 0) :
    massDelta j k ≤ d := by
  refine Nat.sInf_le ?_
  rcases h with h | h
  · exact massEquipartPropK_of_forall_exists_zero hd h
  · exact massEquipartPropK_of_forall_exists_zero hd h

/-- The remark after Proposition 2.1 of arXiv:1502.02975: for masses that are not all zero, the
test map `φ_M` has a zero on `Y_{d,k}` exactly when its restriction `ψ_M` has one on `Z_{d,k}`; on
the non-free part two hyperplanes agree up to orientation and some orthant is empty. -/
theorem exists_zero_testMap_iff_free (μ : Fin j → Measure (E d)) (hμ : ∀ l, IsMass (μ l))
    (hne : ∃ l, μ l univ ≠ 0) :
    (∃ x : Fin k → TopComb.Examples.Sphere d, testMap μ x = 0) ↔
      ∃ x ∈ freeConfig d k, testMap μ x = 0 :=
  exists_testMap_eq_zero_iff_free hμ hne

/-- The remark after Proposition 2.1 of arXiv:1502.02975: if every `W_k`-map
`Z_{d,k} → U_k^{⊕j}` has a zero, so does every `W_k`-map `Y_{d,k} → U_k^{⊕j}` (restrict it). -/
theorem forall_exists_zero_of_free
    (h : ∀ F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k,
      IsWkMapOn (freeConfig d k) F → ∃ x ∈ freeConfig d k, F x = 0) :
    ∀ F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k, IsWkMapOn univ F →
      ∃ x ∈ univ, F x = 0 :=
  forall_exists_zero_of_subset (subset_univ _) h

end GHRTopology
