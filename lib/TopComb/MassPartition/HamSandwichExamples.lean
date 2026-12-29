module

public import TopComb.MassPartition.HamSandwichSupport
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Bisecting lines in the plane that touch or miss the sets

The examples of J. H. Elton and T. P. Hill, *Ham Sandwich with Mayo: A Stronger Conclusion to the
Classical Ham Sandwich Theorem*, arXiv:0901.2589, for the results of
`MassPartition/HamSandwichSupport.lean`.

* `bisects_iff_inner_eq_of_pointReflection`: the bisecting hyperplanes of a finite measure that is
  symmetric about a point `p` of its support are the hyperplanes through `p`.
* `bisecting_openDiscs_iff`: two pairs of open discs with exactly one common bisecting line. The
  line meets the closures of the two sets and does not meet the sets.
* `bisecting_closedDiscs`: closed sets with a common bisecting line that misses one of them.
* `rowAtoms_bisecting`: two atomic probability measures without compact support such that no common
  bisecting line meets the support of the second one.
-/

@[expose] public section

open Filter MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace

namespace TopComb.MassPartition

/-! ### Symmetric measures -/

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

private theorem not_bisects_of_inner_lt {μ : Measure E} [IsFiniteMeasure μ] {p : E}
    (hμ : MeasurePreserving (Equiv.pointReflection p) μ μ) (hp : p ∈ μ.support) {u : E} {c : ℝ}
    (hlt : ⟪u, p⟫_ℝ < c) : ¬ Bisects μ u c := by
  rintro ⟨-, h⟩
  have hR : MeasurableSet {x : E | c ≤ ⟪u, x⟫_ℝ} := measurableSet_le measurable_const (by fun_prop)
  have hL : MeasurableSet {x : E | ⟪u, x⟫_ℝ ≤ 2 * ⟪u, p⟫_ℝ - c} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 : μ {x | ⟪u, x⟫_ℝ ≤ 2 * ⟪u, p⟫_ℝ - c} = μ {x | c ≤ ⟪u, x⟫_ℝ} := by
    rw [← hμ.measure_preimage hR.nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
      inner_add_right, inner_sub_right]
    constructor <;> intro h <;> linarith
  have hV : IsOpen {x : E | 2 * ⟪u, p⟫_ℝ - c < ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ < c} :=
    have hc : Continuous fun x : E => ⟪u, x⟫_ℝ := by fun_prop
    (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hpos : 0 < μ {x : E | 2 * ⟪u, p⟫_ℝ - c < ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ < c} :=
    (Measure.mem_support_iff_forall p).1 hp _ (hV.mem_nhds ⟨by linarith, hlt⟩)
  have h2 : μ {x | ⟪u, x⟫_ℝ ≤ 2 * ⟪u, p⟫_ℝ - c} +
      μ {x : E | 2 * ⟪u, p⟫_ℝ - c < ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ < c} ≤ μ {x | ⟪u, x⟫_ℝ < c} := by
    have hd : Disjoint {x | ⟪u, x⟫_ℝ ≤ 2 * ⟪u, p⟫_ℝ - c}
        {x : E | 2 * ⟪u, p⟫_ℝ - c < ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ < c} := by
      refine disjoint_left.2 fun x hx hx' => ?_
      rw [mem_ofPred_eq] at hx hx'
      exact not_lt.2 hx hx'.1
    rw [← measure_union hd hV.measurableSet]
    refine measure_mono (union_subset (fun x hx => ?_) fun x hx => hx.2)
    simp only [mem_ofPred_eq] at hx ⊢
    linarith
  have h3 : μ univ ≤ μ {x | c ≤ ⟪u, x⟫_ℝ} + μ {x | ⟪u, x⟫_ℝ < c} := by
    refine (measure_mono fun x _ => ?_).trans (measure_union_le _ _)
    exact le_or_gt c ⟪u, x⟫_ℝ
  have h4 : μ univ / 2 ≤ μ {x | c ≤ ⟪u, x⟫_ℝ} := by
    refine (ENNReal.add_le_add_iff_right (a := μ univ / 2)
      (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero)).1 ?_
    rw [ENNReal.add_halves]
    exact h3.trans (by gcongr)
  rw [h1] at h2
  exact absurd ((ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne').trans_le
    (h2.trans (h.trans h4))) (lt_irrefl _)

/-- Every hyperplane through `p` bisects a measure that is symmetric about `p`. -/
theorem bisects_inner_of_pointReflection {μ : Measure E} {p : E}
    (hμ : MeasurePreserving (Equiv.pointReflection p) μ μ) (u : E) : Bisects μ u ⟪u, p⟫_ℝ := by
  have hP : MeasurableSet {x : E | ⟪u, p⟫_ℝ < ⟪u, x⟫_ℝ} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h1 : μ {x | ⟪u, x⟫_ℝ < ⟪u, p⟫_ℝ} = μ {x | ⟪u, p⟫_ℝ < ⟪u, x⟫_ℝ} := by
    rw [← hμ.measure_preimage hP.nullMeasurableSet]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Equiv.pointReflection_apply, vsub_eq_sub,
      vadd_eq_add, inner_add_right, inner_sub_right]
    constructor <;> intro h <;> linarith
  have hd : Disjoint {x | ⟪u, x⟫_ℝ < ⟪u, p⟫_ℝ} {x | ⟪u, p⟫_ℝ < ⟪u, x⟫_ℝ} := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [mem_ofPred_eq] at hx hx'
    exact lt_asymm hx hx'
  have h2 : μ {x | ⟪u, p⟫_ℝ < ⟪u, x⟫_ℝ} ≤ μ univ / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
    nth_rw 1 [← h1]
    rw [← measure_union hd hP]
    exact measure_mono (subset_univ _)
  exact ⟨h2, h1.trans_le h2⟩

/-- The bisecting hyperplanes of a finite measure that is symmetric about a point `p` of its support
are the hyperplanes through `p`. -/
theorem bisects_iff_inner_eq_of_pointReflection {μ : Measure E} [IsFiniteMeasure μ] {p : E}
    (hμ : MeasurePreserving (Equiv.pointReflection p) μ μ) (hp : p ∈ μ.support) {u : E} {c : ℝ} :
    Bisects μ u c ↔ ⟪u, p⟫_ℝ = c := by
  constructor
  · intro h
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact not_bisects_of_inner_lt hμ hp (by simpa [inner_neg_left] using hlt) h.neg
    · exact not_bisects_of_inner_lt hμ hp hlt h
  · rintro rfl
    exact bisects_inner_of_pointReflection hμ u

end Symmetric

/-! ### Discs in the plane -/

private theorem inner_two (u x : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, x⟫_ℝ = u 0 * x 0 + u 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem ne_zero_or {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (h0 : u 0 = 0) :
    u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])

private theorem measurePreserving_restrict {A : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hA : MeasurableSet A)
    (hs : Equiv.pointReflection p ⁻¹' A = A) :
    MeasurePreserving (Equiv.pointReflection p) (volume.restrict A) (volume.restrict A) := by
  have h1 : MeasurePreserving (Equiv.pointReflection p) (volume : Measure _) volume := by
    have h2 := Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (p + p)
    have h3 : (Equiv.pointReflection p : _ → _) = fun x => p + p - x := by
      funext x
      simp only [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      abel
    rwa [h3]
  simpa only [hs] using h1.restrict_preimage hA

/-- The lines that bisect a bounded measurable plane set which is symmetric about a point `p`. -/
private theorem bisecting_iff_of_symmetric {A : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (hs : Equiv.pointReflection p ⁻¹' A = A) (hp : p ∈ closure (interior A))
    (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    (volume (A ∩ {x | c < ⟪u, x⟫_ℝ}) ≤ volume A / 2 ∧
      volume (A ∩ {x | ⟪u, x⟫_ℝ < c}) ≤ volume A / 2) ↔ ⟪u, p⟫_ℝ = c := by
  rw [← bisects_restrict_iff]
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hb.measure_lt_top⟩
  refine bisects_iff_inner_eq_of_pointReflection (measurePreserving_restrict hA hs) ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.1 hp V hV hpV
  have h1 : 0 < volume (V ∩ interior A) :=
    (hV.inter isOpen_interior).measure_pos volume ⟨z, hzV, hzA⟩
  refine h1.trans_le (le_trans ?_ (measure_mono hVU))
  rw [Measure.restrict_apply hV.measurableSet]
  exact measure_mono (inter_subset_inter_right _ interior_subset)

private theorem pointReflection_preimage_ball (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Equiv.pointReflection p ⁻¹' Metric.ball q r = Metric.ball (Equiv.pointReflection p q) r := by
  ext x
  rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, ← norm_neg]
  simp only [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
  congr! 2
  abel

private theorem pointReflection_preimage_closedBall (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Equiv.pointReflection p ⁻¹' Metric.closedBall q r =
      Metric.closedBall (Equiv.pointReflection p q) r := by
  ext x
  rw [mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm,
    ← norm_neg]
  simp only [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
  congr! 2
  abel

/-- The union of the open discs of radius one with centers `(s, 1)` and `(s, -1)`. -/
noncomputable def openDiscPair (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball !₂[s, 1] 1 ∪ Metric.ball !₂[s, -1] 1

/-- The point where the closures of the two discs touch. -/
private theorem mem_closure_openDiscPair (s : ℝ) : !₂[s, 0] ∈ closure (openDiscPair s) := by
  refine closure_mono subset_union_left ?_
  rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, EuclideanSpace.dist_eq]
  simp

private theorem bisecting_openDiscPair_iff (s : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    (volume (openDiscPair s ∩ {x | c < ⟪u, x⟫_ℝ}) ≤ volume (openDiscPair s) / 2 ∧
      volume (openDiscPair s ∩ {x | ⟪u, x⟫_ℝ < c}) ≤ volume (openDiscPair s) / 2) ↔
      u 0 * s = c := by
  have ho : IsOpen (openDiscPair s) := Metric.isOpen_ball.union Metric.isOpen_ball
  rw [bisecting_iff_of_symmetric (p := !₂[s, 0]) ho.measurableSet
    (Metric.isBounded_ball.union Metric.isBounded_ball) ?_ ?_, inner_two]
  · simp
  · have h1 : Equiv.pointReflection !₂[s, 0] !₂[s, (1 : ℝ)] = !₂[s, -1] := by
      ext i; fin_cases i <;> simp [Equiv.pointReflection_apply]
    have h2 : Equiv.pointReflection !₂[s, 0] !₂[s, (-1 : ℝ)] = !₂[s, 1] := by
      ext i; fin_cases i <;> simp [Equiv.pointReflection_apply]
    rw [openDiscPair, preimage_union, pointReflection_preimage_ball,
      pointReflection_preimage_ball, h1, h2, union_comm]
  · rw [ho.interior_eq]
    exact mem_closure_openDiscPair s

/-- Example 8 of arXiv:0901.2589: let `A` be the union of the open unit discs with centers `(-1, 1)`
and `(-1, -1)`, and `B` the union of the open unit discs with centers `(1, 1)` and `(1, -1)`. The
line `y = 0` is the only line that bisects both sets. It meets the closures of `A` and `B` and does
not meet `A` or `B`. -/
theorem bisecting_openDiscs_iff :
    (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ∀ c : ℝ,
      (∀ s ∈ ({-1, 1} : Set ℝ),
        volume (openDiscPair s ∩ {x | c < ⟪u, x⟫_ℝ}) ≤ volume (openDiscPair s) / 2 ∧
        volume (openDiscPair s ∩ {x | ⟪u, x⟫_ℝ < c}) ≤ volume (openDiscPair s) / 2) ↔
      {x | ⟪u, x⟫_ℝ = c} = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}) ∧
    ∀ s : ℝ, {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∩ openDiscPair s = ∅ ∧
      ({x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∩ closure (openDiscPair s)).Nonempty := by
  refine ⟨fun u hu c => ?_, fun s => ⟨?_, !₂[s, 0], by simp, mem_closure_openDiscPair s⟩⟩
  · simp only [bisecting_openDiscPair_iff, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : u 0 = 0 := by linarith
      have hc : c = 0 := by linarith
      ext x
      simp [inner_two, h0, hc, ne_zero_or hu h0]
    · intro h
      have key : ∀ t : ℝ, u 0 * t = c := fun t => by
        have : !₂[t, 0] ∈ {x | ⟪u, x⟫_ℝ = c} := by rw [h]; simp
        simpa [inner_two] using this
      exact ⟨key _, key _⟩
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hx, hx' | hx'⟩ <;>
    · rw [mem_ofPred_eq] at hx
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos] at hx'
      simp [Real.dist_eq, hx] at hx'
      nlinarith [sq_nonneg (x 0 - s)]

/-- Example 9 of arXiv:0901.2589: let `A` be the closed unit disc with center `(0, 0)`, and `B` the
union of the closed unit discs with centers `(-3, 0)` and `(3, 0)`. The lines `x = 0` and `y = 0`
bisect both sets. The line `x = 0` does not meet `B`, and the line `y = 0` meets both sets. -/
theorem bisecting_closedDiscs :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall !₂[-3, 0] 1 ∪ Metric.closedBall !₂[3, 0] 1
    (∀ S ∈ ({A, B} : Set (Set (EuclideanSpace ℝ (Fin 2)))), ∀ j : Fin 2,
      volume (S ∩ {x | 0 < x j}) ≤ volume S / 2 ∧ volume (S ∩ {x | x j < 0}) ≤ volume S / 2) ∧
    {x | x 0 = 0} ∩ B = ∅ ∧ ({x | x 1 = 0} ∩ A).Nonempty ∧ ({x | x 1 = 0} ∩ B).Nonempty := by
  intro A B
  have key : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet S →
      Equiv.pointReflection 0 ⁻¹' S = S → ∀ j : Fin 2,
      volume (S ∩ {x | 0 < x j}) ≤ volume S / 2 ∧ volume (S ∩ {x | x j < 0}) ≤ volume S / 2 := by
    intro S h1 h2 j
    have h3 := bisects_restrict_iff.1 (bisects_inner_of_pointReflection
      (measurePreserving_restrict h1 h2) (EuclideanSpace.single j (1 : ℝ)))
    simpa [EuclideanSpace.inner_single_left] using h3
  refine ⟨?_, ?_, ⟨0, by simp [A]⟩, ⟨!₂[3, 0], by simp [B]⟩⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨key A Metric.isClosed_closedBall.measurableSet ?_,
      key B (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).measurableSet ?_⟩
    · rw [pointReflection_preimage_closedBall, Equiv.pointReflection_self]
    · have h1 : Equiv.pointReflection 0 !₂[(-3 : ℝ), 0] = !₂[3, 0] := by
        ext i; fin_cases i <;> simp [Equiv.pointReflection_apply]
      have h2 : Equiv.pointReflection 0 !₂[(3 : ℝ), 0] = !₂[-3, 0] := by
        ext i; fin_cases i <;> simp [Equiv.pointReflection_apply]
      rw [preimage_union, pointReflection_preimage_closedBall,
        pointReflection_preimage_closedBall, h1, h2, union_comm]
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hx, hx' | hx'⟩ <;>
    · rw [mem_ofPred_eq] at hx
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_one] at hx'
      simp [Real.dist_eq, hx] at hx'
      nlinarith [sq_nonneg (x 1)]

/-! ### Measures without compact support -/

/-- The measure with the atoms `(s(k+1), h)` and `(s(k+1), -h)`, `k = 0, 1, 2, …`, both of mass
`2^{-(k+2)}`. -/
noncomputable def rowAtoms (s h : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + 2) •
    (Measure.dirac !₂[s * (k + 1), h] + Measure.dirac !₂[s * (k + 1), -h])

private theorem tsum_weights : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) = 1 / 2 := by
  have : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) = 2⁻¹ ^ (k + 1) * 2⁻¹ := fun k => pow_succ _ _
  simp_rw [this]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_div]

private theorem rowAtoms_neg (s h : ℝ) : rowAtoms s (-h) = rowAtoms s h := by
  simp only [rowAtoms, neg_neg]
  congr! 3
  exact add_comm _ _

private theorem rowAtoms_apply (s h : ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    rowAtoms s h S = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) * S.indicator 1 !₂[s * (k + 1), h] +
      ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) * S.indicator 1 !₂[s * (k + 1), -h] := by
  rw [rowAtoms, Measure.sum_apply _ hS, ← tsum_add]
  refine tsum_congr fun k => ?_
  simp [Measure.dirac_apply' _ hS, mul_add]

/-- The measures `rowAtoms s h` are probability measures. -/
instance (s h : ℝ) : IsProbabilityMeasure (rowAtoms s h) := by
  refine ⟨?_⟩
  rw [rowAtoms_apply s h MeasurableSet.univ]
  simp [tsum_weights, ENNReal.inv_two_add_inv_two]

/-- A set with all atoms of one row and an atom of the other row has more than half of the mass. -/
private theorem half_lt_rowAtoms {s h : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (h1 : ∀ k : ℕ, !₂[s * (k + 1), h] ∈ S) {m : ℕ}
    (h2 : !₂[s * (m + 1), -h] ∈ S) : 1 / 2 < rowAtoms s h S := by
  have h3 : (2⁻¹ : ℝ≥0∞) ^ (m + 2) ≤
      ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) * S.indicator 1 !₂[s * (k + 1), -h] := by
    refine le_trans ?_ (le_tsum _ m)
    simp [h2]
  rw [rowAtoms_apply s h hS]
  simp only [h1, indicator_of_mem, Pi.one_apply, mul_one, tsum_weights]
  exact ENNReal.lt_add_right (by simp) ((ENNReal.pow_pos (by simp) _).trans_le h3).ne'

/-- If `⟪u, x⟫` tends to `∞` along the two rows of `rowAtoms s h` and `{x | ⟪u, x⟫ = c}` bisects the
measure, then the first atom of a row is not in the half-space `{x | c < ⟪u, x⟫}`. Otherwise the
half-space contains this row and an atom of the other row. -/
private theorem inner_le_of_bisects {s h : ℝ} {u : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hb : Bisects (rowAtoms s h) u c) (hu : 0 < u 0 * s) : u 0 * s + u 1 * h ≤ c := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := exists_nat_gt ((c + u 1 * h) / (u 0 * s))
  rw [div_lt_iff₀ hu] at hm
  refine absurd (half_lt_rowAtoms (s := s) (h := h) (S := {x | c < ⟪u, x⟫_ℝ}) (m := m)
    (measurableSet_lt measurable_const (by fun_prop)) (fun k => ?_) ?_) (not_lt.2 ?_)
  · have : 0 ≤ (k : ℝ) * (u 0 * s) := by positivity
    simp only [mem_ofPred_eq, inner_two]
    simp
    linarith
  · simp only [mem_ofPred_eq, inner_two]
    simp
    linarith
  · simpa using hb.1

/-- If a horizontal line bisects `rowAtoms s h`, then the two rows are not both in the half-space
`{x | c < ⟪u, x⟫}`. -/
private theorem le_of_bisects_of_eq_zero {s h : ℝ} {u : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hb : Bisects (rowAtoms s h) u c) (h0 : u 0 = 0) : -|u 1 * h| ≤ c := by
  by_contra! hlt
  have h1 := (abs_lt.1 (lt_neg_of_lt_neg hlt))
  refine absurd (half_lt_rowAtoms (s := s) (h := h) (S := {x | c < ⟪u, x⟫_ℝ}) (m := 0)
    (measurableSet_lt measurable_const (by fun_prop)) (fun k => ?_) ?_) (not_lt.2 ?_)
  · simp only [mem_ofPred_eq, inner_two]
    simp [h0]
    linarith
  · simp only [mem_ofPred_eq, inner_two]
    simp [h0]
    linarith
  · simpa using hb.1

/-- Example 10 of arXiv:0901.2589: let `μ₁` have the atoms `(k, 1)` and `(k, -1)` and `μ₂` the atoms
`(-k, 2)` and `(-k, -2)`, `k = 1, 2, …`, all of mass `2^{-(k+1)}`. These are probability measures on
the plane. A line that bisects both is horizontal with height in `[-1, 1]`, and it does not meet the
support of `μ₂`. Hence compact support is needed in
`exists_hyperplane_bisects_inter_support`. -/
theorem rowAtoms_bisecting {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) {c : ℝ}
    (h1 : Bisects (rowAtoms 1 1) u c) (h2 : Bisects (rowAtoms (-1) 2) u c) :
    (∃ t ∈ Icc (-1 : ℝ) 1, {x | ⟪u, x⟫_ℝ = c} = {x | x 1 = t}) ∧
      {x | ⟪u, x⟫_ℝ = c} ∩ (rowAtoms (-1) 2).support = ∅ := by
  have key : ∀ {v : EuclideanSpace ℝ (Fin 2)} {a : ℝ}, Bisects (rowAtoms 1 1) v a →
      Bisects (rowAtoms (-1) 2) v a → v 0 ≤ 0 := by
    intro v a hv1 hv2
    by_contra! hpos
    have e1 := inner_le_of_bisects hv1 (by linarith)
    have e2 := inner_le_of_bisects ((rowAtoms_neg 1 1).symm ▸ hv1) (by linarith)
    have e3 := inner_le_of_bisects hv2.neg (by simpa using hpos)
    have e4 := inner_le_of_bisects ((rowAtoms_neg (-1) 2).symm ▸ hv2.neg) (by simpa using hpos)
    simp only [PiLp.neg_apply] at e3 e4
    linarith
  have h0 : u 0 = 0 := le_antisymm (key h1 h2) (by simpa using key h1.neg h2.neg)
  have hu1 : u 1 ≠ 0 := ne_zero_or hu h0
  have hc : |c / u 1| ≤ 1 := by
    have e1 := le_of_bisects_of_eq_zero h1 h0
    have e2 := le_of_bisects_of_eq_zero h1.neg (by simpa using h0)
    simp only [PiLp.neg_apply, mul_one, abs_neg] at e1 e2
    rw [abs_div, div_le_one (abs_pos.2 hu1)]
    exact abs_le.2 ⟨e1, by linarith⟩
  have hline : {x | ⟪u, x⟫_ℝ = c} = {x | x 1 = c / u 1} := by
    ext x
    simp [inner_two, h0, eq_div_iff hu1, mul_comm]
  refine ⟨⟨c / u 1, abs_le.1 hc, hline⟩, ?_⟩
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 1 = 2 ∨ x 1 = -2} :=
    (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const)
  have hsupp : (rowAtoms (-1) 2).support ⊆ {x | x 1 = 2 ∨ x 1 = -2} := by
    refine Measure.support_subset_of_isClosed hcl ?_
    rw [mem_ae_iff, rowAtoms_apply _ _ hcl.measurableSet.compl]
    simp
  rw [hline]
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have h3 : x 1 = c / u 1 := hx.1
  have h4 := abs_le.1 hc
  rcases hsupp hx.2 with h | h <;> linarith

end TopComb.MassPartition
