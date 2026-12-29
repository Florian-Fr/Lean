module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.UnitInterval
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Uncountable intersections of sections that are monotone in a sequence of natural numbers

Let `W` be a subset of `(ℕ → ℕ) × E`, and let the section `{x | (t, x) ∈ W}` decrease as the
sequence `t` increases in the coordinatewise order.

* `ae_forall_mem_of_analyticSet_compl` (M. Goldstern): if `W` is coanalytic, `E` is a Polish space
  with a finite Borel measure and every section has full measure, then the intersection of all
  sections has full measure.
* `exists_isOpen_countable_iInter_sections`: the corresponding statement for the Baire category does
  not hold. There is an open set `W` in `(ℕ → ℕ) × [0, 1]` with decreasing comeagre sections whose
  intersection is countable.

## References

* M. Balcerzak, A. Kharazishvili, *On uncountable unions and intersections of measurable sets*,
  Georgian Math. J. 6 (1999), 201–212.
* M. Goldstern, *An application of Shoenfield's absoluteness theorem to the theory of uniform
  distribution*, Monatsh. Math. 116 (1993), 237–243.
-/

@[expose] public section

open Set Topology MeasureTheory Filter
open scoped ENNReal unitInterval

namespace TopComb.UncountableUnions

/-- **Goldstern's theorem** (M. Goldstern, *An application of Shoenfield's absoluteness theorem to
the theory of uniform distribution*, Lemma 6; quoted as Theorem 3.1 by M. Balcerzak and
A. Kharazishvili, *On uncountable unions and intersections of measurable sets*). Let `W` be a
coanalytic subset of `(ℕ → ℕ) × E`, where `E` is a Polish space with a finite Borel measure, such
that every section `{x | (t, x) ∈ W}` has full measure and the sections decrease in `t`. Then almost
every `x` lies in all sections. The proof uses a measurable uniformization. -/
theorem ae_forall_mem_of_analyticSet_compl {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {W : Set ((ℕ → ℕ) × E)} (hW : AnalyticSet Wᶜ) (hfull : ∀ t, ∀ᵐ x ∂μ, (t, x) ∈ W)
    (hmono : ∀ t t' x, t ≤ t' → (t', x) ∈ W → (t, x) ∈ W) :
    ∀ᵐ x ∂μ, ∀ t, (t, x) ∈ W := by
  -- The set `N` of points outside some section, and a measurable choice of the section.
  set N : Set E := {x | ∀ t, (t, x) ∈ W}ᶜ with hN
  obtain ⟨g, hg, hgN⟩ := (hW.image_of_continuous (f := Prod.swap)
    continuous_swap).exists_measurable_ae_uniformization μ
  have hgN' : ∀ᵐ x ∂μ, x ∈ N → (g x, x) ∉ W := by
    filter_upwards [hgN] with x hx hxN
    simp only [hN, mem_compl_iff, mem_ofPred_eq, not_forall] at hxN
    obtain ⟨t, ht⟩ := hxN
    simpa using hx ⟨(x, t), ⟨(t, x), ht, rfl⟩, rfl⟩
  change μ N = 0
  by_contra hne
  -- Bound the coordinates of the choice outside a set of small measure.
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hne ℕ
  have hbound : ∀ n, ∃ k : ℕ, μ {x | k < g x n} < δ n := by
    intro n
    have hlim : Tendsto (fun k : ℕ ↦ μ {x | k < g x n}) atTop
        (𝓝 (μ (⋂ k : ℕ, {x | k < g x n}))) := by
      refine tendsto_measure_iInter_atTop (fun k ↦ ?_) (fun a b hab x hx ↦ lt_of_le_of_lt hab hx)
        ⟨0, measure_ne_top _ _⟩
      exact (measurableSet_lt measurable_const
        ((measurable_pi_apply n).comp hg)).nullMeasurableSet
    have hempty : (⋂ k : ℕ, {x | k < g x n}) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl (g x n) (mem_iInter.1 hx (g x n))
    rw [hempty, measure_empty] at hlim
    exact (hlim.eventually (gt_mem_nhds (hδ n))).exists
  choose t ht using hbound
  have hsub : N ⊆ (N ∩ {x | g x ≤ t}) ∪ ⋃ n, {x | t n < g x n} := by
    intro x hx
    by_cases h : g x ≤ t
    · exact .inl ⟨hx, h⟩
    · obtain ⟨n, hn⟩ := not_forall.1 h
      exact .inr (mem_iUnion.2 ⟨n, not_le.1 hn⟩)
  have hnull : μ (N ∩ {x | g x ≤ t}) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (hfull t) hgN')
    rintro x ⟨hxN, hxt⟩
    by_cases h : (t, x) ∈ W
    · exact .inr fun h' ↦ h' hxN (hmono _ _ x hxt h)
    · exact .inl h
  refine lt_irrefl (μ N) (calc
    μ N ≤ μ (N ∩ {x | g x ≤ t}) + μ (⋃ n, {x | t n < g x n}) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑' n, μ {x | t n < g x n} := by rw [hnull, zero_add]; exact measure_iUnion_le _
    _ ≤ ∑' n, δ n := tsum_le_tsum fun n ↦ (ht n).le
    _ < μ N := hsum)

/-- **The category analogue does not hold** (M. Balcerzak, A. Kharazishvili, *On uncountable unions
and intersections of measurable sets*, Theorem 3.2): there is an open set `W` in
`(ℕ → ℕ) × [0, 1]` such that every section `{x | (t, x) ∈ W}` is comeagre, the sections decrease as
`t` increases, and the intersection of all sections is countable. The section over `t` is the union
of the open balls with radius `1 / (t j + 1)` about the `j`-th point of a dense sequence. -/
theorem exists_isOpen_countable_iInter_sections :
    ∃ W : Set ((ℕ → ℕ) × I), IsOpen W ∧ (∀ t, {x | (t, x) ∈ W} ∈ residual I) ∧
      (∀ t t', t ≤ t' → {x | (t', x) ∈ W} ⊆ {x | (t, x) ∈ W}) ∧
      (⋂ t, {x | (t, x) ∈ W}).Countable := by
  set p := TopologicalSpace.denseSeq I with hp
  set W : Set ((ℕ → ℕ) × I) := ⋃ j, {q | dist q.2 (p j) < 1 / ((q.1 j : ℝ) + 1)} with hWdef
  have hmem : ∀ t x, (t, x) ∈ W ↔ ∃ j, dist x (p j) < 1 / ((t j : ℝ) + 1) := fun t x ↦ by
    simp [hWdef]
  have hopen : IsOpen W := by
    refine isOpen_iUnion fun j ↦ isOpen_lt (by fun_prop) ?_
    exact (continuous_of_discreteTopology (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))).comp
      ((continuous_apply j).comp continuous_fst)
  refine ⟨W, hopen, fun t ↦ ?_, fun t t' h x hx ↦ ?_, ?_⟩
  · refine residual_of_dense_open (hopen.preimage (by fun_prop)) ?_
    refine (TopologicalSpace.denseRange_denseSeq I).mono ?_
    rintro _ ⟨j, rfl⟩
    exact (hmem t _).2 ⟨j, by simp only [hp, dist_self]; positivity⟩
  · obtain ⟨j, hj⟩ := (hmem t' x).1 hx
    refine (hmem t x).2 ⟨j, hj.trans_le ?_⟩
    have : (t j : ℝ) ≤ t' j := by exact_mod_cast h j
    gcongr
  · refine (countable_range p).mono fun x hx ↦ ?_
    by_contra hxp
    have hj : ∀ j, ∃ n : ℕ, 1 / ((n : ℝ) + 1) < dist x (p j) := fun j ↦
      exists_nat_one_div_lt (dist_pos.2 fun h ↦ hxp ⟨j, h.symm⟩)
    choose t ht using hj
    obtain ⟨j, hj⟩ := (hmem t x).1 (mem_iInter.1 hx t)
    exact lt_asymm hj (ht j)

end TopComb.UncountableUnions
