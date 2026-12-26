module

public import TopComb.LengthStructures.Basic
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The length of a curve and the intrinsic distance

The length of a curve `γ` on `[a, b]` is `eVariationOn γ (Icc a b)`, the supremum of the sums of
distances along finite monotone sequences in `[a, b]`. This file shows that it is the supremum over
the partitions `a = y 0 ≤ ⋯ ≤ y n = b` and, for a continuous curve, the limit of the sums as the
mesh of the partition tends to `0`.

The intrinsic distance `TauCeti.intrinsicEDist` of an extended metric space defines the same length
of curves as the given distance, and its own intrinsic distance is again the same.

## Main results

* `eVariationOn_Icc_eq_iSup_partition`: the length as a supremum over partitions.
* `exists_mesh_lt_sum`, `tendsto_sum_of_mesh_tendsto_zero`: the length as a limit.
* `eVariationOn_comp_of_edist_eq_intrinsicEDist`: the length for the intrinsic distance is the
  length.
* `intrinsicEDist_intrinsicEMetricSpace`: the intrinsic distance is its own intrinsic distance.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.3.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

/-! ### Partitions -/

section Partition

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- The sum of the distances along the partition `y 0 ≤ ⋯ ≤ y n`. -/
noncomputable def partitionSum (γ : ℝ → X) (n : ℕ) (y : ℕ → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, edist (γ (y i)) (γ (y (i + 1)))

/-- `y 0 ≤ ⋯ ≤ y n` is a **partition** of `[a, b]`: `y 0 = a` and `y n = b`. The values of `y`
after `n` have no meaning. -/
structure IsPartition (a b : ℝ) (n : ℕ) (y : ℕ → ℝ) : Prop where
  /-- The first point is `a`. -/
  zero : y 0 = a
  /-- The last point is `b`. -/
  last : y n = b
  /-- The points are in order. -/
  le_succ : ∀ i < n, y i ≤ y (i + 1)

theorem IsPartition.monotoneOn {n : ℕ} {y : ℕ → ℝ} (h : IsPartition a b n y) :
    MonotoneOn y (Iic n) := by
  intro i _ j hj hij
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have hj' : j < n := hj
    exact (ih (mem_Iic.2 hj'.le)).trans (h.le_succ j hj')

theorem IsPartition.mem_Icc {n : ℕ} {y : ℕ → ℝ} (h : IsPartition a b n y) {i : ℕ} (hi : i ≤ n) :
    y i ∈ Icc a b :=
  ⟨h.zero ▸ h.monotoneOn (mem_Iic.2 (Nat.zero_le n)) hi (Nat.zero_le i),
    h.last ▸ h.monotoneOn hi (mem_Iic.2 le_rfl) hi⟩

theorem partitionSum_le {n : ℕ} {y : ℕ → ℝ} (h : IsPartition a b n y) :
    partitionSum γ n y ≤ eVariationOn γ (Icc a b) := by
  have h1 := eVariationOn.sum_le_of_monotoneOn_Icc (f := γ) (s := Icc a b) (m := 0) (n := n)
    (u := y) (h.monotoneOn.mono Icc_subset_Iic_self) fun i hi => h.mem_Icc hi.2
  simp only [Finset.range_eq_Ico, partitionSum]
  simpa only [edist_comm] using h1

/-- The sums along partitions come close to the length. -/
theorem exists_partition_lt_sum {c : ℝ≥0∞} (hc : c < eVariationOn γ (Icc a b)) :
    ∃ n y, IsPartition a b n y ∧ c < partitionSum γ n y := by
  obtain ⟨⟨m, u, hu, hus⟩, hlt⟩ := lt_iSup_iff.1 hc
  -- Add the points `a` and `b` to the sequence.
  let y : ℕ → ℝ := fun i => if i = 0 then a else if i ≤ m + 1 then u (i - 1) else b
  have hy1 (i : ℕ) (hi : i ≤ m) : y (i + 1) = u i := by simp [y, hi]
  have hy0 : y 0 = a := by simp [y]
  have hyl : y (m + 2) = b := by simp [y]
  refine ⟨m + 2, y, ⟨hy0, hyl, fun i hi => ?_⟩, hlt.trans_le ?_⟩
  · rcases i with _ | i
    · rw [hy0, hy1 0 (Nat.zero_le _)]
      exact (hus 0).1
    · rcases (Nat.lt_succ_iff.1 (Nat.succ_lt_succ_iff.1 hi)).eq_or_lt with rfl | hi'
      · rw [hyl, hy1 _ le_rfl]
        exact (hus _).2
      · rw [hy1 i hi'.le, hy1 (i + 1) hi']
        exact hu i.le_succ
  · rw [partitionSum, Finset.sum_range_succ', Finset.sum_range_succ]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (le_self_add.trans le_self_add)
    rw [Finset.mem_range] at hi
    rw [hy1 i hi.le, hy1 (i + 1) hi, edist_comm]

/-- The length of a curve on `[a, b]` is the supremum of the sums along the partitions of `[a, b]`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 2.3.1). -/
theorem eVariationOn_Icc_eq_iSup_partition (γ : ℝ → X) (a b : ℝ) :
    eVariationOn γ (Icc a b) =
      ⨆ (n : ℕ) (y : ℕ → ℝ) (_ : IsPartition a b n y), partitionSum γ n y := by
  refine le_antisymm (le_of_forall_lt fun c hc => ?_)
    (iSup_le fun n => iSup₂_le fun y hy => partitionSum_le hy)
  obtain ⟨n, y, hy, hlt⟩ := exists_partition_lt_sum hc
  exact hlt.trans_le (le_iSup_of_le n (le_iSup₂_of_le y hy le_rfl))

/-- **The length as a limit.** Let `γ` be continuous on `[a, b]` and let `c` be smaller than its
length. Then the sum along a partition of `[a, b]` is larger than `c` if the mesh of the partition
is small enough. -/
theorem exists_mesh_lt_sum (hγ : ContinuousOn γ (Icc a b)) {c : ℝ≥0∞}
    (hc : c < eVariationOn γ (Icc a b)) :
    ∃ δ > 0, ∀ n y, IsPartition a b n y → (∀ i < n, y (i + 1) - y i < δ) →
      c < partitionSum γ n y := by
  classical
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge] at hc
    simp at hc
  obtain ⟨m, w, hw, hlt⟩ := exists_partition_lt_sum hc
  -- The sums change by at most `2 m η` if the points of `w` are moved by less than `δ`.
  obtain ⟨η, hη, hηc⟩ : ∃ η : ℝ≥0, 0 < η ∧ c + 2 * m * η < partitionSum γ m w := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hlt
    refine ⟨r / (2 * m + 1), by positivity, lt_of_le_of_lt (add_le_add le_rfl ?_) hr⟩
    have : 2 * (m : ℝ≥0) * (r / (2 * m + 1)) ≤ r := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      gcongr
      simp
    exact_mod_cast this
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  obtain ⟨δ, hδ, hδγ⟩ := EMetric.uniformContinuousOn_iff.1 huc η (ENNReal.coe_pos.2 hη)
  obtain ⟨δ', hδ', hδδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  refine ⟨δ', by exact_mod_cast hδ', fun n y hy hmesh => ?_⟩
  -- Move `w j` to the last point `y (k j)` of the partition that is at most `w j`.
  let k : ℕ → ℕ := fun j => Nat.findGreatest (fun i => y i ≤ w j) n
  have hkn (j : ℕ) : k j ≤ n := Nat.findGreatest_le n
  have hk1 (j : ℕ) (hj : j ≤ m) : y (k j) ≤ w j :=
    Nat.findGreatest_spec (P := fun i => y i ≤ w j) (Nat.zero_le n)
      (by rw [hy.zero]; exact (hw.mem_Icc hj).1)
  have hk2 (j : ℕ) (hj : j ≤ m) : w j - y (k j) < δ' := by
    rcases (hkn j).eq_or_lt with he | hlt
    · rw [he, hy.last]
      have : (0 : ℝ) < δ' := by exact_mod_cast hδ'
      linarith [(hw.mem_Icc hj).2]
    · have h1 : w j < y (k j + 1) :=
        not_le.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt)
      linarith [hmesh (k j) hlt]
  have hd (j : ℕ) (hj : j ≤ m) : edist (γ (w j)) (γ (y (k j))) < η := by
    refine hδγ (hw.mem_Icc hj) (hy.mem_Icc (hkn j)) (lt_trans ?_ hδδ)
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hk1 j hj)),
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hδ')).2 (hk2 j hj)
  have hkmono (j : ℕ) (hj : j < m) : k j ≤ k (j + 1) :=
    Nat.le_findGreatest (hkn j) ((hk1 j hj.le).trans (hw.le_succ j hj))
  have hkmono' (j : ℕ) (hj : j ≤ m) : k j ≤ k m := by
    induction hj using Nat.decreasingInduction with
    | of_succ i hi ihi => exact (hkmono i hi).trans ihi
    | self => rfl
  -- The sum along `w` is at most the sum along `y` and the error.
  have hsum : partitionSum γ m w ≤ partitionSum γ n y + 2 * m * η := by
    calc partitionSum γ m w
        ≤ ∑ j ∈ Finset.range m, (edist (γ (y (k j))) (γ (y (k (j + 1)))) + 2 * η) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          have h1 := edist_triangle4 (γ (w j)) (γ (y (k j))) (γ (y (k (j + 1)))) (γ (w (j + 1)))
          have h2 := hd (j + 1) hj'
          rw [edist_comm] at h2
          refine h1.trans ((add_le_add (add_le_add (hd j hj'.le).le le_rfl) h2.le).trans_eq ?_)
          ring
      _ = ∑ j ∈ Finset.range m, edist (γ (y (k j))) (γ (y (k (j + 1)))) + 2 * m * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ ∑ j ∈ Finset.range m, ∑ i ∈ Finset.Ico (k j) (k (j + 1)),
            edist (γ (y i)) (γ (y (i + 1))) + 2 * m * η := by
          refine add_le_add (Finset.sum_le_sum fun j hj => ?_) le_rfl
          exact edist_le_Ico_sum_edist (fun i => γ (y i)) (hkmono j (Finset.mem_range.1 hj))
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          have key (l : ℕ) (hl : l ≤ m) : ∑ j ∈ Finset.range l, ∑ i ∈ Finset.Ico (k j) (k (j + 1)),
              edist (γ (y i)) (γ (y (i + 1))) ≤
                ∑ i ∈ Finset.range (k l), edist (γ (y i)) (γ (y (i + 1))) := by
            induction l with
            | zero => simp
            | succ l ih =>
              rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (hkmono l hl)]
              exact add_le_add (ih (by omega)) le_rfl
          refine (key m le_rfl).trans ?_
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (hkn m))
  have hfin : (2 * m * η : ℝ≥0∞) ≠ ∞ := by finiteness
  exact (ENNReal.add_lt_add_iff_right hfin).1 (hηc.trans_le hsum)

/-- The sums along a sequence of partitions of `[a, b]` whose mesh tends to `0` converge to the
length of the continuous curve `γ` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 2.3.2). -/
theorem tendsto_sum_of_mesh_tendsto_zero (hγ : ContinuousOn γ (Icc a b)) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {y : ι → ℕ → ℝ} (hy : ∀ᶠ k in l, IsPartition a b (n k) (y k))
    (hmesh : ∀ δ > 0, ∀ᶠ k in l, ∀ i < n k, y k (i + 1) - y k i < δ) :
    Tendsto (fun k => partitionSum γ (n k) (y k)) l (𝓝 (eVariationOn γ (Icc a b))) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := exists_mesh_lt_sum hγ hc
    filter_upwards [hy, hmesh δ hδ] with k h1 h2 using h _ _ h1 h2
  · filter_upwards [hy] with k h1 using (partitionSum_le h1).trans_lt hc

end Partition

/-! ### The intrinsic distance -/

section Intrinsic

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {γ : ℝ → X} {a b : ℝ}

/-- **The length for the intrinsic distance.** Let `f : X → Y` be a map with
`edist (f x) (f y) = intrinsicEDist x y`, for instance the identity from `X` to `X` with the
intrinsic distance. A continuous curve `γ` in `X` has the same length as `f ∘ γ` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 2.3.12). -/
theorem eVariationOn_comp_of_edist_eq_intrinsicEDist {f : X → Y}
    (hf : ∀ x y, edist (f x) (f y) = intrinsicEDist x y) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) :
    eVariationOn (f ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) := by
  refine le_antisymm ?_ (iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_)
  · refine le_of_eq_of_le ?_
      (LengthStructure.eVariationOn_toSpace_le (L := ofMetric X) ⟨hab, hγ⟩)
    exact iSup_congr fun p => Finset.sum_congr rfl fun i _ =>
      (hf _ _).trans (pathEDist_ofMetric _ _).symm
  · exact (edist_le_intrinsicEDist _ _).trans_eq (hf _ _).symm

/-- A continuous curve of finite length in `X` is continuous for the intrinsic distance. -/
theorem continuousOn_comp_of_edist_eq_intrinsicEDist {f : X → Y}
    (hf : ∀ x y, edist (f x) (f y) = intrinsicEDist x y) (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hfin : BoundedVariationOn γ (Icc a b)) :
    ContinuousOn (f ∘ γ) (Icc a b) := by
  have h := LengthStructure.continuousOn_toSpace (L := ofMetric X) ⟨hab, hγ⟩ hfin
  refine fun t ht => EMetric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [EMetric.tendsto_nhds.1 (h t ht) ε hε] with s hs
  exact ((hf _ _).trans (pathEDist_ofMetric _ _).symm).trans_lt hs

/-- A space whose distance is an intrinsic distance is a length space. -/
theorem isLengthSpace_of_edist_eq_intrinsicEDist (e : X ≃ Y)
    (he : ∀ x y, edist (e x) (e y) = intrinsicEDist x y) : IsLengthSpace Y :=
  isLengthSpace_of_isometryEquiv (Y := (ofMetric X).Space) <|
    IsometryEquiv.mk (e.symm.trans (ofMetric X).toSpace) fun x y => by
      have h := he (e.symm x) (e.symm y)
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      exact (pathEDist_ofMetric _ _).trans h.symm

/-- The intrinsic distance defines a length space. -/
theorem isLengthSpace_intrinsicEMetricSpace (X : Type*) [EMetricSpace X] :
    @IsLengthSpace X intrinsicEMetricSpace.toPseudoEMetricSpace :=
  @isLengthSpace_of_edist_eq_intrinsicEDist X X _ intrinsicEMetricSpace.toPseudoEMetricSpace
    (Equiv.refl X) intrinsicEMetricSpace_edist

/-- **The intrinsic distance is its own intrinsic distance** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Proposition 2.3.12). -/
theorem intrinsicEDist_intrinsicEMetricSpace {X : Type*} [EMetricSpace X] (x y : X) :
    @intrinsicEDist X intrinsicEMetricSpace.toPseudoEMetricSpace x y = intrinsicEDist x y :=
  ((@isLengthSpace_iff_edist_eq_intrinsicEDist X
    intrinsicEMetricSpace.toPseudoEMetricSpace).1 (isLengthSpace_intrinsicEMetricSpace X) x y).symm
    |>.trans (intrinsicEMetricSpace_edist x y)

end Intrinsic

end TopComb.LengthStructures
