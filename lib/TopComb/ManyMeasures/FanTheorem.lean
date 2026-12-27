module

public import TopComb.ManyMeasures.FanDensity
public import TopComb.ManyMeasures.FanEquipartition

/-!
# Convex fans with parts of positive measure for many measures

Let `d ≥ 2`, `n ≥ 2`, `c ≥ d` and `m ≥ n (c - d) + d`. For `m` nonzero finite absolutely continuous
measures on `ℝ^d` there is a convex `n`-fan such that every part has positive measure for at least
`c` of the measures (Theorem 1.3 of P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler,
*Cutting a part from many measures*, arXiv:1710.05118). The parts form a convex partition.

Moreover, any `d - 1` of the measures can be prescribed such that they are positive on all parts.

## Proof

For each of the `d - 1` prescribed measures choose a point `v` such that every convex set with
nonempty interior that contains `v` has positive measure (a density point, see
`exists_forall_convex_measure_pos`), and let `A` be an affine subspace of codimension two through
these points. The other `N ≥ n (c - d) + 1` measures are scaled to total mass one. Their sum has an
equipartition by a convex `n`-fan about `A`. Each part has measure `N / n > c - d`, and each summand
contributes at most one, so at least `c - d + 1` of these measures are positive on it.

* `exists_isConvexFan_forall_pos_and_card_le`: the statement with prescribed measures.
* `exists_isConvexFan_le_card_measure_pos`: Theorem 1.3 of arXiv:1710.05118.
-/

public section

open Set MeasureTheory Module

namespace TopComb.ManyMeasures

/-- If finitely many measures of mass one have a sum that exceeds `k` on `C`, then more than `k` of
them are positive on `C`. The measures are given by `μ j` divided by the total mass of `μ j`. -/
theorem lt_card_of_lt_sum_measure {E ι : Type*} [MeasurableSpace E] (s : Finset ι)
    (μ : ι → Measure E) (C : Set E) {k : ℕ}
    (h : (k : ENNReal) < ∑ j ∈ s, (μ j univ)⁻¹ * μ j C) :
    k < (s.filter fun j => 0 < μ j C).card := by
  have h1 : ∑ j ∈ s, (μ j univ)⁻¹ * μ j C ≤ ((s.filter fun j => 0 < μ j C).card : ENNReal) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · rw [Nat.cast_one, mul_comm, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono (subset_univ C))
    · rw [not_lt, nonpos_iff_eq_zero] at hj
      rw [hj, mul_zero]
      exact zero_le
  exact_mod_cast h.trans_le h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Let `E` be a real inner product space of dimension `d ≥ 2`, let `n ≥ 2`, and let at least
`n (c - d) + d` nonzero finite measures be given that are absolutely continuous with respect to a
Haar measure (the difference `c - d` is replaced by zero if `c < d`). For every set `J` of at most
`d - 1` of the measures there is a convex `n`-fan such that all measures of `J` are positive on
every part, and on every part at least `c` of all measures are positive. This contains Theorem 1.3
of arXiv:1710.05118 and the remark after its proof, where all parts have positive measure for some
`d - 1` of the measures. -/
theorem exists_isConvexFan_forall_pos_and_card_le {ι : Type*} [Fintype ι] (ν : Measure E)
    [ν.IsAddHaarMeasure] (μ : ι → Measure E) [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ ν)
    (hpos : ∀ j, 0 < μ j univ) {n c : ℕ} (hE : 2 ≤ finrank ℝ E) (hn : 2 ≤ n)
    (hm : n * (c - finrank ℝ E) + finrank ℝ E ≤ Fintype.card ι)
    (J : Finset ι) (hJ : J.card < finrank ℝ E) :
    ∃ C : Fin n → Set E, IsConvexFan C ∧ (∀ i, ∀ j ∈ J, 0 < μ j (C i)) ∧
      ∀ i, c ≤ (Finset.univ.filter fun j => 0 < μ j (C i)).card := by
  classical
  set d := finrank ℝ E
  obtain ⟨F, hJF, -, hF⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ J)
    (show J.card ≤ d - 1 by lia) (show d - 1 ≤ (Finset.univ : Finset ι).card by
      rw [Finset.card_univ]; lia)
  have hN : n * (c - d) < Fᶜ.card := by
    rw [Finset.card_compl, hF]
    lia
  choose v hv using fun j => exists_forall_convex_measure_pos ν (hμ j)
    (Measure.measure_univ_ne_zero.mp (hpos j).ne')
  set τ : Measure E := ∑ j ∈ Fᶜ, (μ j univ)⁻¹ • μ j with hτ
  have hτ_apply : ∀ C, τ C = ∑ j ∈ Fᶜ, (μ j univ)⁻¹ * μ j C := fun C => by
    simp [hτ]
  have hτ_univ : τ univ = (Fᶜ.card : ENNReal) := by
    rw [hτ_apply, Finset.sum_congr rfl fun j _ =>
      ENNReal.inv_mul_cancel (hpos j).ne' (measure_ne_top _ _)]
    simp
  have : IsFiniteMeasure τ := ⟨by rw [hτ_univ]; exact ENNReal.natCast_lt_top _⟩
  have hτν : τ ≪ ν := by
    intro A hA
    rw [hτ_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [hμ j hA, mul_zero]
  obtain ⟨C, hC, hvC, hτC⟩ := exists_isConvexFan_of_card_lt ν hτν hn hE F v (by lia)
  have hFpos : ∀ i, ∀ j ∈ F, 0 < μ j (C i) := fun i j hj =>
    hv j (C i) (hC.isConvexPartition.convex i) (hC.isConvexPartition.interior_nonempty i)
      (subset_closure (hvC i j hj))
  refine ⟨C, hC, fun i j hj => hFpos i j (hJF hj), fun i => ?_⟩
  have h1 : ((c - d : ℕ) : ENNReal) < ∑ j ∈ Fᶜ, (μ j univ)⁻¹ * μ j (C i) := by
    rw [← hτ_apply, ← ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _) (measure_ne_top _ _),
      ENNReal.toReal_natCast]
    change _ < τ.real (C i)
    rw [hτC i, Measure.real, hτ_univ, ENNReal.toReal_natCast,
      lt_div_iff₀ (by exact_mod_cast (by lia : 0 < n)), mul_comm]
    exact_mod_cast hN
  have h2 := lt_card_of_lt_sum_measure Fᶜ μ (C i) h1
  have h3 : F ∪ Fᶜ.filter (fun j => 0 < μ j (C i)) ⊆ Finset.univ.filter fun j => 0 < μ j (C i) := by
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hFpos i j hj
    · exact (Finset.mem_filter.mp hj).2
  have h4 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint (disjoint_compl_right.mono_right (Finset.filter_subset _ _)),
    hF] at h4
  lia

/-- **Theorem 1.3 of arXiv:1710.05118.** Let `d ≥ 2`, `n ≥ 2`, `c ≥ d` and `m ≥ n (c - d) + d`. For
`m` finite absolutely continuous measures on `ℝ^d` with positive total mass there is a convex
`n`-fan, which is a convex partition of `ℝ^d`, such that every part has positive measure for at
least `c` of the measures. The assumption `c ≥ d` is not used and is omitted. -/
theorem exists_isConvexFan_le_card_measure_pos {d m n c : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hm : n * (c - d) + d ≤ m) (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (hpos : ∀ j, 0 < μ j univ) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexFan C ∧ IsConvexPartition C ∧
      ∀ i, c ≤ (Finset.univ.filter fun j => 0 < μ j (C i)).card := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨C, h1, -, h2⟩ := exists_isConvexFan_forall_pos_and_card_le (c := c) volume μ hμ
    hpos (by rwa [h]) hn (by rwa [h, Fintype.card_fin]) ∅
    (by rw [h, Finset.card_empty]; lia)
  exact ⟨C, h1, h1.isConvexPartition, h2⟩

/-- Companion of Theorem 1.3 of arXiv:1710.05118 (compare the remark after its proof): any `d - 1`
of the measures can be prescribed such that they are positive on every part of the convex fan. -/
theorem exists_isConvexFan_le_card_measure_pos_of_card_eq {d m n c : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hm : n * (c - d) + d ≤ m) (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) (hpos : ∀ j, 0 < μ j univ)
    (J : Finset (Fin m)) (hJ : J.card = d - 1) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexFan C ∧ IsConvexPartition C ∧
      (∀ i, ∀ j ∈ J, 0 < μ j (C i)) ∧
      ∀ i, c ≤ (Finset.univ.filter fun j => 0 < μ j (C i)).card := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨C, h1, h2, h3⟩ := exists_isConvexFan_forall_pos_and_card_le (c := c) volume μ hμ
    hpos (by rwa [h]) hn (by rwa [h, Fintype.card_fin]) J (by rw [h]; lia)
  exact ⟨C, h1, h1.isConvexPartition, h2, h3⟩

end TopComb.ManyMeasures
