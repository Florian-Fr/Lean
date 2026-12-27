module

public import TopComb.ConvexEquipartitions.PartitionTheorems
public import TopComb.ManyMeasures.ConvexPartition

/-!
# Common convex equipartitions of `d` measures on `ℝ^d`

Any `d` finite measures on `ℝ^d` with densities have a common equipartition into `n` convex parts,
for every `n ≥ 1` (P. Soberón, *Balanced convex partitions of measures in `ℝ^d`*, Mathematika 58
(2012), 71–76). This is the result on which most theorems of P. V. M. Blagojević, N. Palić,
P. Soberón, G. M. Ziegler, *Cutting a part from many measures*, arXiv:1710.05118, are based.

* `IsConvexPartition.sum_measure`: the measures of the parts of a convex partition add up to the
  measure of the space, for a measure with a density;
* `IsConvexPartition.prod`: the parts of a convex partition can be divided further;
* `exists_isConvexPartition_of_isPrimePow`: the case of a prime power `n`;
* `exists_isConvexPartition_forall_measure_eq`: **the theorem**, for a family of at most `d` finite
  measures and `d ≥ 1`. Measures that are zero are allowed.

For a prime power `n` the proof applies `ConvexEquipartitions.exists_partition_forall_eq` to the
partitions of `ℝ^d` into convex parts of equal measure for the sum of the measures. The measures of
the parts for one of the summands depend continuously on such a partition. The general case follows
by repeated partition: a partition into `a` parts for the given measures is followed by partitions
into `b` parts for the measures restricted to the parts.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace TopComb.ManyMeasures

variable {ι κ : Type*} {d n : ℕ}

/-! ### Convex partitions and measures with densities -/

/-- A convex set of positive measure has interior points, for a measure with a density. -/
theorem interior_nonempty_of_measure_ne_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ≪ volume) {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) (h : μ C ≠ 0) :
    (interior C).Nonempty := by
  by_contra h'
  rw [not_nonempty_iff_eq_empty] at h'
  refine h (measure_mono_null (t := frontier C) ?_ (hμ (hC.addHaar_frontier volume)))
  rw [frontier, h', sdiff_empty]
  exact subset_closure

/-- Different parts of a convex partition overlap in a null set, for a measure with a density. -/
theorem IsConvexPartition.measure_inter {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsConvexPartition C) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume) {i j : ι}
    (hij : i ≠ j) : μ (C i ∩ C j) = 0 := by
  by_contra h
  obtain ⟨y, hy⟩ := interior_nonempty_of_measure_ne_zero hμ ((hC.convex i).inter (hC.convex j)) h
  rw [interior_inter] at hy
  exact disjoint_left.1 (hC.disjoint_interior hij) hy.1 hy.2

/-- The measures of the parts of a convex partition add up to the measure of the space, for a
measure with a density. -/
theorem IsConvexPartition.sum_measure [Fintype ι] {C : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsConvexPartition C) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume) :
    ∑ i, μ (C i) = μ univ := by
  rw [← hC.iUnion_eq, measure_iUnion₀ (fun i j hij => hC.measure_inter hμ hij)
    fun i => (hC.isClosed i).measurableSet.nullMeasurableSet, tsum_fintype]

/-- If the parts of a convex partition into `n` parts have equal measure, then every part has the
measure `μ E / n`. -/
theorem IsConvexPartition.measure_eq_div {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsConvexPartition C) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume)
    (h : ∀ i i', μ (C i) = μ (C i')) (i : Fin n) : μ (C i) = μ univ / n := by
  rw [← hC.sum_measure hμ, Finset.sum_congr rfl fun i' _ => h i' i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right (by simpa using i.pos.ne') (ENNReal.natCast_ne_top n)]

/-- **Repeated partition**: the parts `C i` of a convex partition are divided further by convex
partitions `D i`, where all parts obtained have interior points. -/
theorem IsConvexPartition.prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ι → Set E} {D : ι → κ → Set E} (hC : IsConvexPartition C)
    (hD : ∀ i, IsConvexPartition (D i)) (h : ∀ i k, (interior (C i ∩ D i k)).Nonempty) :
    IsConvexPartition fun p : ι × κ => C p.1 ∩ D p.1 p.2 where
  isClosed p := (hC.isClosed _).inter ((hD _).isClosed _)
  convex p := (hC.convex _).inter ((hD _).convex _)
  interior_nonempty p := h _ _
  iUnion_eq := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hC.iUnion_eq.symm ▸ mem_univ y)
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((hD i).iUnion_eq.symm ▸ mem_univ y)
    exact mem_iUnion.2 ⟨(i, k), hi, hk⟩
  disjoint_interior := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hne
    rw [interior_inter, interior_inter]
    by_cases hij : i = j
    · subst hij
      exact ((hD i).disjoint_interior fun h => hne (Prod.ext rfl h)).mono inter_subset_right
        inter_subset_right
    · exact (hC.disjoint_interior hij).mono inter_subset_left inter_subset_left

/-! ### Prime powers -/

/-- If `ν ≤ μ`, then the `ν`-measure of a part is a continuous function on the space of the convex
partitions with parts of equal `μ`-measure. -/
theorem continuous_measureReal_cell [Fintype ι] {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ν ≤ μ) (i : ι) :
    Continuous fun P : EqualMeasurePartition μ ι => ν.real (P.cell i) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun P Q => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (P.isClosed_cell i).measurableSet.nullMeasurableSet
    (Q.isClosed_cell i).measurableSet.nullMeasurableSet).trans
    (le_trans ?_ (P.measureReal_symmDiff_le_dist Q i))
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h _)

/-- **Common convex equipartitions into `n` parts for a prime power `n`**, for `d ≥ 1` finite
measures on `ℝ^d` with densities that are not all zero. -/
theorem exists_isConvexPartition_of_isPrimePow (hd : 1 ≤ d) (hn : IsPrimePow n)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∃ j, μ j ≠ 0) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i j, μ j (C i) = μ j univ / n := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by lia⟩
  set ρ : Measure (EuclideanSpace ℝ (Fin (D + 1))) := ∑ j, μ j with hρdef
  have hle (j) : μ j ≤ ρ := Finset.single_le_sum (fun _ _ => Measure.zero_le _) (Finset.mem_univ j)
  have hρ : ρ ≪ volume := by
    intro s hs
    simp only [hρdef, sum_apply]
    exact Finset.sum_eq_zero fun j _ => hμ j hs
  have hρ₀ : ρ ≠ 0 := by
    obtain ⟨j, hj⟩ := h₀
    exact fun h => hj (le_antisymm (h ▸ hle j) (Measure.zero_le _))
  obtain ⟨P, hP⟩ : ∃ P : EqualMeasurePartition ρ (Fin n),
      ∀ (j : Fin D) i i', (μ j.castSucc).real (P.cell i) = (μ j.castSucc).real (P.cell i') := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact ⟨.ofSites hρ ⟨fun i => Infinite.natEmbedding _ i,
        (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩, fun j => j.elim0⟩
    · obtain ⟨P, -, hP⟩ := ConvexEquipartitions.exists_partition_forall_eq hn (by lia) hρ
        (F := fun (j : Fin D) P i => (μ j.castSucc).real (P.cell i))
        (fun j => continuous_pi fun i => continuous_measureReal_cell (hle _) i)
        fun _ _ _ => rfl
      exact ⟨P, hP⟩
  have hC := isConvexPartition_of_equalMeasurePartition hρ hρ₀ P
  refine ⟨P.cell, hC, fun i j => hC.measure_eq_div (hμ j) (fun i i' => ?_) i⟩
  rw [← measureReal_eq_measureReal_iff]
  induction j using Fin.lastCases with
  | cast j => exact hP j i i'
  | last =>
    have h : ρ.real (P.cell i) = ρ.real (P.cell i') := by
      rw [measureReal_def, measureReal_def, P.measure_cell, P.measure_cell]
    simp only [hρdef, measureReal_def, sum_apply] at h
    rw [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc] at h
    simp only [← measureReal_def] at h
    rw [Finset.sum_congr rfl fun j _ => hP j i i'] at h
    exact add_left_cancel h

/-! ### All numbers of parts -/

/-- Common convex equipartitions for `d ≥ 1` finite measures on `ℝ^d` with densities that are not
all zero, by induction over the factorization of `n`. -/
theorem exists_isConvexPartition_of_exists_ne_zero (hd : 1 ≤ d) (hn : 1 ≤ n)
    (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ j, μ j ≪ volume) (h₀ : ∃ j, μ j ≠ 0) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i j, μ j (C i) = μ j univ / n := by
  induction n using Nat.recOnMul generalizing μ with
  | zero => lia
  | one =>
    refine ⟨fun _ => univ, ⟨fun _ => isClosed_univ, fun _ => convex_univ, fun _ => by simp,
      iUnion_const _, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, fun i j => by simp⟩
  | prime p hp => exact exists_isConvexPartition_of_isPrimePow hd hp.isPrimePow μ hμ h₀
  | mul a b iha ihb =>
    have ha : 1 ≤ a := Nat.pos_of_mul_pos_right hn
    have hb : 1 ≤ b := Nat.pos_of_mul_pos_left hn
    obtain ⟨C, hC, hCμ⟩ := iha ha μ hμ h₀
    have hac (i j) : (μ j).restrict (C i) ≪ volume :=
      Measure.restrict_le_self.absolutelyContinuous.trans (hμ j)
    obtain ⟨j₀, hj₀⟩ := h₀
    have hD (i : Fin a) := ihb hb (fun j => (μ j).restrict (C i)) (hac i) ⟨j₀, fun h => by
      rw [Measure.restrict_eq_zero, hCμ, ENNReal.div_eq_zero_iff] at h
      exact h.elim (fun h => hj₀ (Measure.measure_univ_eq_zero.1 h)) (ENNReal.natCast_ne_top _)⟩
    choose D hD hDμ using hD
    have hm (i k j) : μ j (C i ∩ D i k) = μ j univ / (a * b : ℕ) := by
      have h := hDμ i k j
      rw [Measure.restrict_apply ((hD i).isClosed k).measurableSet, Measure.restrict_apply_univ,
        hCμ, inter_comm] at h
      rw [h, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
    have hP := hC.prod hD fun i k => interior_nonempty_of_measure_ne_zero (hμ j₀)
      ((hC.convex i).inter ((hD i).convex k)) (by
        rw [hm]
        exact ENNReal.div_ne_zero.2 ⟨by simpa using hj₀, ENNReal.natCast_ne_top _⟩)
    exact ⟨_, hP.comp_equiv finProdFinEquiv.symm, fun i j => hm _ _ j⟩

/-- **Common convex equipartitions** (P. Soberón, *Balanced convex partitions of measures in `ℝ^d`*,
Mathematika 58 (2012), 71–76; cited in arXiv:1710.05118). Let `d ≥ 1` and `n ≥ 1`, and let `μ j` be
at most `d` finite measures on `ℝ^d` with densities. Then there is a partition of `ℝ^d` into `n`
closed convex sets `C i` with interior points and disjoint interiors such that every part has
the fraction `1 / n` of every measure. -/
theorem exists_isConvexPartition_forall_measure_eq [Fintype ι] (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hι : Fintype.card ι ≤ d) (μ : ι → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j, μ j ≪ volume) :
    ∃ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), IsConvexPartition C ∧
      ∀ i j, μ j (C i) = μ j univ / n := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin d) (by simpa using hι)
  let ν₀ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball 0 1)
  have hν₀ : ν₀ ≠ 0 := Measure.restrict_eq_zero.not.2 (Metric.measure_ball_pos _ _ one_pos).ne'
  have : IsFiniteMeasure ν₀ := ⟨by simpa [ν₀] using measure_ball_lt_top⟩
  let ν (k : Fin d) : Measure (EuclideanSpace ℝ (Fin d)) :=
    if h : ∃ j, e j = k ∧ μ j ≠ 0 then μ h.choose else ν₀
  have hν (k) : IsFiniteMeasure (ν k) ∧ ν k ≪ volume ∧ ν k ≠ 0 := by
    by_cases h : ∃ j, e j = k ∧ μ j ≠ 0
    · simp only [ν, dite_eq_left h]
      exact ⟨inferInstance, hμ _, h.choose_spec.2⟩
    · simp only [ν, dite_eq_right h]
      exact ⟨inferInstance, Measure.restrict_le_self.absolutelyContinuous, hν₀⟩
  have hf (k : Fin d) : IsFiniteMeasure (ν k) := (hν k).1
  obtain ⟨C, hC, h⟩ := exists_isConvexPartition_of_exists_ne_zero hd hn ν (fun k => (hν k).2.1)
    ⟨⟨0, hd⟩, (hν _).2.2⟩
  refine ⟨C, hC, fun i j => ?_⟩
  by_cases hj : μ j = 0
  · simp [hj]
  · have h' : ∃ j', e j' = e j ∧ μ j' ≠ 0 := ⟨j, rfl, hj⟩
    have h₁ : ν (e j) = μ j := by
      simp only [ν, dite_eq_left h']
      rw [e.injective h'.choose_spec.1]
    rw [← h₁]
    exact h i _

end TopComb.ManyMeasures
