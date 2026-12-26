module

public import TopComb.ClosedCovers.ChainContraction
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Lattice

/-!
# Weights on the level sets of a function on a finite set

For a function `q ≥ 0` on a finite set, not identically `0`, the sets `{i | q i ≥ r}` with `r > 0`
form a chain of nonempty sets. `TopComb.ClosedCovers.exists_levelWeights` gives weights `a q J` for
the sets `J` of this chain that depend continuously on `q`: up to a common factor, the weight of `J`
is the difference between the smallest value of `q` on `J` and the largest value outside `J`, and
the largest weight is `1`. These are the coordinates of the point `q` of a simplex with respect to
the barycentric subdivision, scaled by the largest one.
-/

public section

open Set Topology unitInterval
open scoped NNReal

namespace TopComb.ClosedCovers

variable {ι : Type*}

/-- **Weights on level sets.** There are weights `a q J ∈ [0, 1]`, continuous in `q ≠ 0`, such that
the sets `J` with `a q J ≠ 0` form a chain of nonempty subsets of the support of `q`, one weight is
`1`, and every place where `q` is maximal lies in all these sets. -/
theorem exists_levelWeights [Finite ι] : ∃ a : (ι → ℝ≥0) → Finset ι → I,
    ContinuousOn a {q | q ≠ 0} ∧ ∀ q, q ≠ 0 →
      (∀ J, a q J ≠ 0 → J.Nonempty) ∧ (∀ J J', a q J ≠ 0 → a q J' ≠ 0 → J ⊆ J' ∨ J' ⊆ J) ∧
      (∀ J, a q J ≠ 0 → ∀ i ∈ J, q i ≠ 0) ∧ (∃ J, a q J = 1) ∧
      ∀ i, (∀ k, q k ≤ q i) → ∀ J, a q J ≠ 0 → i ∈ J := by
  classical
  have := Fintype.ofFinite ι
  let gap : (ι → ℝ≥0) → Finset ι → ℝ≥0 := fun q J =>
    if hJ : J.Nonempty then J.inf' hJ q - Jᶜ.sup q else 0
  have hgapc : ∀ J, Continuous fun q => gap q J := fun J => by
    by_cases hJ : J.Nonempty
    · simp only [gap, hJ, dite_true]
      exact (Continuous.finset_inf'_apply hJ fun i _ => continuous_apply i).sub
        (Continuous.finset_sup_apply fun i _ => continuous_apply i)
    · simp only [gap, hJ, dite_false]
      exact continuous_const
  have hgap : ∀ q J, gap q J ≠ 0 → J.Nonempty ∧ ∀ i ∈ J, 0 < q i ∧ ∀ k ∉ J, q k < q i := by
    intro q J h
    have hJ : J.Nonempty := by
      by_contra hJ
      exact h (by simp only [gap, hJ, dite_false])
    simp only [gap, hJ, dite_true, ne_eq, tsub_eq_zero_iff_le, not_le] at h
    refine ⟨hJ, fun i hi => ?_⟩
    have hi' := h.trans_le (Finset.inf'_le q hi)
    exact ⟨pos_of_gt hi', fun k hk =>
      (Finset.le_sup (f := q) (Finset.mem_compl.2 hk)).trans_lt hi'⟩
  let m : (ι → ℝ≥0) → ℝ≥0 := fun q => Finset.univ.sup (gap q)
  have hmc : Continuous m := Continuous.finset_sup_apply fun J _ => hgapc J
  have hle : ∀ q J, gap q J ≤ m q := fun q J => Finset.le_sup (Finset.mem_univ J)
  have hm : ∀ q, q ≠ 0 → m q ≠ 0 := by
    intro q hq
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ q ⟨j, Finset.mem_univ j⟩
    replace hi : ∀ k, q k ≤ q i := fun k => hi k (Finset.mem_univ k)
    let J : Finset ι := Finset.univ.filter fun k => q k = q i
    have hJ : J.Nonempty := ⟨i, by simp [J]⟩
    have hpos : 0 < gap q J := by
      simp only [gap, hJ, dite_true, tsub_pos_iff_lt]
      have h1 : J.inf' hJ q = q i := le_antisymm (Finset.inf'_le q (by simp [J]))
        (Finset.le_inf' _ _ fun k hk => (Finset.mem_filter.1 hk).2.ge)
      rw [h1, Finset.sup_lt_iff (lt_of_lt_of_le (pos_iff_ne_zero.2 hj) (hi j))]
      exact fun k hk => (hi k).lt_of_ne fun h => Finset.mem_compl.1 hk (by simp [J, h])
    exact (hpos.trans_le (hle q J)).ne'
  let a : (ι → ℝ≥0) → Finset ι → I := fun q J =>
    ⟨(gap q J / m q : ℝ≥0), NNReal.coe_nonneg _, by
      exact_mod_cast div_le_one_of_le₀ (hle q J) zero_le⟩
  have ha0 : ∀ q J, a q J ≠ 0 → gap q J ≠ 0 := fun q J h h0 => h (Subtype.ext (by simp [a, h0]))
  refine ⟨a, ?_, fun q hq => ⟨fun J hJ => (hgap q J (ha0 q J hJ)).1, fun J J' hJ hJ' => ?_,
    fun J hJ i hi => ((hgap q J (ha0 q J hJ)).2 i hi).1.ne', ?_, fun i hi J hJ => ?_⟩⟩
  · refine continuousOn_pi.2 fun J => IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact NNReal.continuous_coe.comp_continuousOn
      ((hgapc J).continuousOn.div₀ hmc.continuousOn fun q hq => hm q hq)
  · by_contra! h
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 h.1
    obtain ⟨k, hk, hk'⟩ := Finset.not_subset.1 h.2
    exact lt_asymm (((hgap q J (ha0 q J hJ)).2 i hi).2 k hk')
      (((hgap q J' (ha0 q J' hJ')).2 k hk).2 i hi')
  · obtain ⟨J, -, hJ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (gap q)
    refine ⟨J, Subtype.ext ?_⟩
    have : gap q J = m q := hJ.symm
    simp [a, this, hm q hq]
  · obtain ⟨⟨k, hk⟩, h⟩ := hgap q J (ha0 q J hJ)
    by_contra hiJ
    exact (hi k).not_gt ((h k hk).2 i hiJ)

end TopComb.ClosedCovers
