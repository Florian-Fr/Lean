module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TopComb.MeasureConcentration.Basic

/-!
# Measures of closed neighbourhoods

Tools for isoperimetric inequalities of the form `P A_t ≥ β`, where `A_t` is the closed
`t`-neighbourhood `Metric.cthickening t A`.

* `TopComb.le_measureReal_cthickening_of_forall_lt`: it suffices to consider radii larger than `t`.
* `TopComb.le_measureReal_cthickening_of_isClosed`: it suffices to consider closed sets.
* `TopComb.hasConcentration_of_cthickening`: bounds for the complements of the neighbourhoods of the
  sets of measure at least `1 / 2` give concentration in the sense of `TopComb.HasConcentration`.
* `TopComb.cthickening_setOf_inner_le`: the closed neighbourhoods of a half-space.
-/

@[expose] public section

open Filter MeasureTheory Metric

open scoped RealInnerProductSpace Topology

namespace TopComb

section Metric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {P : Measure X}
  [IsFiniteMeasure P] {A : Set X}

/-- **Closed sets suffice.** If `P K ≥ α` implies `P K_t ≥ β` for all closed sets `K`, then the same
holds for all sets, also for those that are not measurable. -/
theorem le_measureReal_cthickening_of_isClosed {t α β : ℝ}
    (h : ∀ K : Set X, IsClosed K → α ≤ P.real K → β ≤ P.real (cthickening t K))
    (hA : α ≤ P.real A) : β ≤ P.real (cthickening t A) := by
  rw [← cthickening_closure]
  exact h _ isClosed_closure (hA.trans (measureReal_mono subset_closure))

variable [OpensMeasurableSpace X]

/-- **Larger radii suffice.** If all closed neighbourhoods of `A` with a radius larger than `t` have
measure at least `β`, then so has the closed `t`-neighbourhood. -/
theorem le_measureReal_cthickening_of_forall_lt {t β : ℝ}
    (h : ∀ r > t, β ≤ P.real (cthickening r A)) : β ≤ P.real (cthickening t A) := by
  have h1 := tendsto_measure_biInter_gt (μ := P) (s := fun r => cthickening r A) (a := t)
    (fun r _ => isClosed_cthickening.measurableSet.nullMeasurableSet)
    (fun i j _ hij => cthickening_mono hij A) ⟨t + 1, by linarith, measure_ne_top _ _⟩
  rw [← cthickening_eq_iInter_cthickening] at h1
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h r hr

/-- **Concentration from neighbourhoods.** Let `α` be continuous with `α 0 ≥ 1`. If
`P A ≥ 1 / 2` implies `1 - P A_t ≤ α t` for all measurable sets `A` and all `t ≥ 0`, then `P` has
concentration with the bound `α`. -/
theorem hasConcentration_of_cthickening [IsProbabilityMeasure P] {α : ℝ → ℝ} (hα : Continuous α)
    (h0 : 1 ≤ α 0) (h : ∀ A : Set X, MeasurableSet A → 1 / 2 ≤ P.real A → ∀ t : ℝ, 0 ≤ t →
      1 - P.real (cthickening t A) ≤ α t) : HasConcentration P α := by
  intro A B hA hB hA2 t ht hd
  rcases ht.eq_or_lt with rfl | ht
  · exact measureReal_le_one.trans h0
  refine ge_of_tendsto (hα.continuousWithinAt (s := Set.Iio t) (x := t)) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  refine le_trans ?_ (h A hA hA2 r hr.1.le)
  rw [← probReal_compl_eq_one_sub isClosed_cthickening.measurableSet]
  refine measureReal_mono fun b hb hbA => ?_
  obtain ⟨a, ha, hab⟩ := mem_thickening_iff.1
    (cthickening_subset_thickening' ht hr.2 A hbA)
  exact absurd (hd a ha b hb) (by rw [dist_comm]; exact not_le.2 hab)

end Metric

/-- The closed `t`-neighbourhood of the half-space `⟪v, x⟫ ≤ c`, where `v` is a unit vector, is the
half-space `⟪v, x⟫ ≤ c + t`. -/
theorem cthickening_setOf_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cthickening t {x : E | ⟪v, x⟫ ≤ c} = {x : E | ⟪v, x⟫ ≤ c + t} := by
  ext x
  constructor
  · intro hx
    change ⟪v, x⟫ ≤ c + t
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1
      (cthickening_subset_thickening' (add_pos_of_nonneg_of_pos ht hε)
        (lt_add_of_pos_right t hε) _ hx)
    have h1 := real_inner_le_norm v (x - y)
    rw [hv, one_mul, ← dist_eq_norm, inner_sub_right] at h1
    have h2 : ⟪v, y⟫ ≤ c := hy
    linarith
  · intro hx
    refine mem_cthickening_of_dist_le x (x - t • v) t _ ?_ ?_
    · have h1 : ⟪v, x⟫ ≤ c + t := hx
      simp only [Set.mem_ofPred_eq, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv]
      linarith
    · rw [dist_eq_norm, sub_sub_cancel, norm_smul, hv, mul_one, Real.norm_of_nonneg ht]

end TopComb
