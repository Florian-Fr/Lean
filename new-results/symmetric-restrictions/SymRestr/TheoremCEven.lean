module

public import SymRestr.TheoremC
public import SymRestr.Lib.SchurProducts

/-!
# Theorem C for all `m ≥ 1`

Let `m, r ≥ 1` and `n₀ = ⌈((m + 3)r + m + 1) / 2⌉`. The upper bound of Theorem C for even `m`
follows, as for odd `m`, from the fact that the product of the weights of `m` quadratic forms with
the factor of the Stiefel manifold is not in the ideal `(x₁ⁿ, …, xᵣⁿ)`. For even `m` this uses a
positive coefficient of `(∏_{i<j} (x_i + x_j))^{m+1} ∏_{i<j} (x_i - x_j)`, which comes from a case
of the Littlewood–Richardson rule (`SymRestr.Lib.SchurProducts`).

* `SymRestr.quadratic_even_not_mem`: the product of the weights for even `m`;
* `SymRestr.theorem_C_fields_even`: for even `m ≥ 2` and `n ≥ n₀`, any continuous fields
  `q₁, …, qₘ` of quadratic forms over the oriented `2r`-dimensional subspaces of `ℝⁿ` have a common
  symmetric restriction for the circle of `ℂʳ`;
* `SymRestr.theorem_C_all_fields`: the same for all `m ≥ 1`;
* `SymRestr.theorem_C_all_upper`: the first assertion of Theorem C, with a subspace `V` and an
  orthogonal complex structure `J` on `V` such that `q_{i,V}(Jy) = q_{i,V}(y)`. The second assertion
  is `SymRestr.theorem_C_lower`;
* `SymRestr.theorem_C_all`: all `m`-tuples of quadratic forms on `ℝⁿ` have such `V` and `J` if and
  only if `n ≥ n₀`;
* `SymRestr.threshold_circle_quadratic_all`: the least `n` is `n₀`.

For `m = 0` the condition `n ≥ n₀` does not imply `n ≥ 2r` if `r ≥ 2`, so `m ≥ 1` is needed.
-/

@[expose] public section

noncomputable section

open Set Topology Module MvPolynomial

namespace SymRestr

variable {r : ℕ}

/-- The product of the weights of `m = 2t ≥ 2` quadratic forms, with the factor of the Stiefel
manifold, is not in the ideal `(x₁ⁿ, …, xᵣⁿ)` if `2n ≥ (m + 3)r + m + 1`. -/
theorem quadratic_even_not_mem {t n : ℕ} (hr : 0 < r) (ht : 0 < t)
    (hn : (2 * t + 3) * r + 2 * t + 1 ≤ 2 * n) :
    (∏ p : {p : Fin r × Fin r // p.1 ≤ p.2}, (X p.1.1 + X p.1.2)) ^ (2 * t) *
      stiefelProd r ℚ ∉ powIdeal (Fin r) ℚ n := by
  rw [prod_le_eq (fun i j => X i + X j)]
  exact even_not_mem hr ht hn

/-- **Theorem C, upper bound for even `m ≥ 2`, isometries.** Let `m ≥ 2` be even, `r ≥ 1` and
`n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. Then any continuous fields `q₁, …, qₘ` of quadratic forms over the
oriented `2r`-dimensional subspaces of `ℝⁿ` have a common symmetric restriction for the circle of
`ℂʳ`, for each orientation of `ℂʳ`. -/
theorem theorem_C_fields_even {n m : ℕ} (hm : Even m) (hm0 : 0 < m) (hr : 0 < r)
    (hn : (m + 3) * r + m + 1 ≤ 2 * n) (o : Orientation ℝ (CSpace r) (Fin (2 * r)))
    (q : Fin m → FormField (EuclideanSpace ℝ (Fin n)) (2 * r) 2) :
    FormField.HasCommonRestriction (circleGroup r) (finrank_cspace r) o q := by
  obtain ⟨t, rfl⟩ := hm.two_dvd
  refine exists_circle_restriction
    (fun l : Fin (2 * t) × {p : Fin r × Fin r // p.1 ≤ p.2} => l.1)
    (fun l => quadPair l.2.1) (fun i a ha hpos => ?_) ?_ o q
  · obtain ⟨p, hp, rfl⟩ := exists_quadPair ha hpos
    exact ⟨(i, ⟨p, hp⟩), rfl, rfl⟩
  · have h := quadratic_even_not_mem (t := t) hr (by omega) hn
    convert h using 2
    rw [Fintype.prod_prod_type]
    simp only [sum_weight_quadPair]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Theorem C, upper bound, isometries.** Let `m, r ≥ 1` and `n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. Then
any continuous fields `q₁, …, qₘ` of quadratic forms over the oriented `2r`-dimensional subspaces of
`ℝⁿ` have a common symmetric restriction for the circle of `ℂʳ`, for each orientation of `ℂʳ`. -/
theorem theorem_C_all_fields {n m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hn : (m + 3) * r + m + 1 ≤ 2 * n) (o : Orientation ℝ (CSpace r) (Fin (2 * r)))
    (q : Fin m → FormField (EuclideanSpace ℝ (Fin n)) (2 * r) 2) :
    FormField.HasCommonRestriction (circleGroup r) (finrank_cspace r) o q := by
  rcases Nat.even_or_odd m with h | h
  · exact theorem_C_fields_even h hm hr hn o q
  · exact theorem_C_fields h hn o q

/-- **Theorem C, upper bound.** Let `m, r ≥ 1` and `n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. Then for any
continuous fields `q₁, …, qₘ` of quadratic forms over the oriented `2r`-dimensional subspaces of
`ℝⁿ` there are a subspace `V` and an orthogonal complex structure `J` on `V` with
`q_{i,V}(Jy) = q_{i,V}(y)` for all `i` and all `y ∈ V`. -/
theorem theorem_C_all_upper {n m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hn : ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ n)
    (q : Fin m → FormField (EuclideanSpace ℝ (Fin n)) (2 * r) 2) :
    ∃ (V : OrientedSubspace (EuclideanSpace ℝ (Fin n)) (2 * r)) (J : V.space →L[ℝ] V.space),
      IsOrthogonalComplexStructure J ∧ ∀ i y, (q i).form V (J y) = (q i).form V y := by
  have hn' : (m + 3) * r + m + 1 ≤ 2 * n := by
    rw [Nat.ceil_le, div_le_iff₀ two_pos] at hn
    rw [mul_comm 2]
    exact_mod_cast hn
  obtain ⟨V, J, hJ, h⟩ := (theorem_C_all_fields hm hr hn'
    (finBasisOfFinrankEq ℝ (CSpace r) (finrank_cspace r)).orientation q).exists_complexStructure
  exact ⟨V, J, hJ, fun i => (quadratic_invariant_iff hJ _).1 (h i)⟩

theorem alwaysRestricts_circle_quadratic_all {n m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hn : (m + 3) * r + m + 1 ≤ 2 * n) :
    AlwaysRestricts (circleGroup r) (fun _ : Fin m => 2) n := by
  intro q
  obtain ⟨X, hX⟩ := theorem_C_all_fields hm hr hn
    (finBasisOfFinrankEq ℝ (CSpace r) (finrank_cspace r)).orientation
    fun i => FormField.ofForm (q i) (2 * r)
  exact ⟨X, hX⟩

/-- **Theorem C, the least dimension.** For all `m, r ≥ 1`, the least `n` such that any `m`
quadratic forms on `ℝⁿ` have a common symmetric restriction for the circle of `ℂʳ` is
`⌈((m + 3)r + m + 1) / 2⌉`. -/
theorem threshold_circle_quadratic_all {m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    threshold (circleGroup r) (fun _ : Fin m => 2) = ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ := by
  refine le_antisymm (threshold_le (alwaysRestricts_circle_quadratic_all hm hr ?_))
    (le_threshold_circle_quadratic m hr)
  have h := Nat.le_ceil ((((m + 3) * r + m + 1 : ℕ) : ℝ) / 2)
  rw [div_le_iff₀ two_pos] at h
  rw [mul_comm 2]
  exact_mod_cast h

/-- **Theorem C for forms on `ℝⁿ`.** Let `m, r ≥ 1`. Any quadratic forms `q₁, …, qₘ` on `ℝⁿ` have a
common subspace `V` of dimension `2r` with an orthogonal complex structure `J` such that
`qᵢ(Jy) = qᵢ(y)` for all `i` and `y ∈ V` if and only if `n ≥ ⌈((m + 3)r + m + 1) / 2⌉`. -/
theorem theorem_C_all {n m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∀ q : Fin m → Form (EuclideanSpace ℝ (Fin n)) 2,
      ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : V →L[ℝ] V), finrank ℝ V = 2 * r ∧
        IsOrthogonalComplexStructure J ∧ ∀ i, ∀ y : V, q i (J y) = q i y) ↔
      ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ n := by
  have h1 : ⌈(((m + 3) * r + m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ n ↔ (m + 3) * r + m + 1 ≤ 2 * n := by
    rw [Nat.ceil_le, div_le_iff₀ two_pos]
    norm_cast
    rw [mul_comm n]
  rw [h1]
  refine ⟨fun h => not_lt.1 fun hn => not_alwaysRestricts_circle_quadratic (m := m) hr hn
    fun q => hasCommonRestriction_quadratic_iff.2 (h q), fun hn q => ?_⟩
  exact hasCommonRestriction_quadratic_iff.1 (alwaysRestricts_circle_quadratic_all hm hr hn q)

end SymRestr
