module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Limits of closed sets in the Hausdorff distance

The closed subsets of a metric space `X` form the space `TopologicalSpace.Closeds X` with the
Hausdorff distance. This file describes the limits of sequences of closed sets.

## Main results

* `mem_iff_exists_tendsto_of_tendsto`: the limit of `A n` is the set of limits of the sequences
  `a n ∈ A n`.
* `coe_eq_iInter_closure_of_tendsto`: the limit is `⋂ n, closure (⋃ m ≥ n, A m)`.
* `tendsto_closeds_of_antitone`, `tendsto_closeds_of_monotone`: in a compact space decreasing
  sequences converge to the intersection and increasing sequences to the closure of the union.
* `isClosed_setOf_convex`: limits of closed convex sets in a normed space are convex.
* `isCompact_setOf_convex_subset`: **Blaschke's selection theorem**, the closed convex subsets of a
  compact set form a compact space; `isCompact_setOf_convex_subset_nonemptyCompacts` for nonempty
  compact convex sets.
-/

@[expose] public section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal

namespace TopComb.MetricConvergence

section EMetric

variable {X : Type*} [EMetricSpace X] {A : ℕ → Closeds X} {Z : Closeds X}

theorem tendsto_infEDist_of_tendsto (h : Tendsto A atTop (𝓝 Z)) (x : X) :
    Tendsto (fun n ↦ infEDist x (A n)) atTop (𝓝 (infEDist x Z)) :=
  ((Closeds.continuous_infEDist (α := X)).comp
    (Continuous.prodMk_right x)).continuousAt.tendsto.comp h

/-- The Hausdorff limit of closed sets `A n` is the set of the limits of the sequences `a` with
`a n ∈ A n` for all large `n` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001), Exercise 7.3.4 (1)). -/
theorem mem_iff_exists_tendsto_of_tendsto (h : Tendsto A atTop (𝓝 Z)) {x : X} :
    x ∈ Z ↔ ∃ a : ℕ → X, (∀ᶠ n in atTop, a n ∈ A n) ∧ Tendsto a atTop (𝓝 x) := by
  have h1 := tendsto_infEDist_of_tendsto h x
  have h0 : x ∈ Z ↔ infEDist x Z = 0 := mem_iff_infEDist_zero_of_closed Z.isClosed
  constructor
  · intro hx
    rw [h0.1 hx] at h1
    have key (n : ℕ) : ∃ y, infEDist x (A n) ≠ ⊤ →
        y ∈ A n ∧ edist y x ≤ infEDist x (A n) + (n : ℝ≥0∞)⁻¹ := by
      by_cases hn : infEDist x (A n) = ⊤
      · exact ⟨x, fun h ↦ absurd hn h⟩
      · obtain ⟨y, hy, hd⟩ := infEDist_lt_iff.1
          (ENNReal.lt_add_right hn (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
        exact ⟨y, fun _ ↦ ⟨hy, by rw [edist_comm]; exact hd.le⟩⟩
    choose a ha using key
    have h2 : ∀ᶠ n in atTop, infEDist x (A n) ≠ ⊤ :=
      (h1.eventually_lt_const ENNReal.zero_lt_top).mono fun _ hn ↦ hn.ne
    refine ⟨a, h2.mono fun n hn ↦ (ha n hn).1, tendsto_iff_edist_tendsto_0.2 ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n ↦ infEDist x (A n) + (n : ℝ≥0∞)⁻¹) ?_ (.of_forall fun _ ↦ zero_le)
      (h2.mono fun n hn ↦ (ha n hn).2)
    simpa using h1.add ENNReal.tendsto_inv_nat_nhds_zero
  · rintro ⟨a, ha, hax⟩
    refine h0.2 (tendsto_nhds_unique h1 ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hax) (.of_forall fun _ ↦ zero_le) (ha.mono fun n hn ↦ ?_)
    rw [edist_comm]
    exact infEDist_le_edist_of_mem hn

/-- If the sets `A n` are nonempty, the sequences in `mem_iff_exists_tendsto_of_tendsto` can be
chosen with `a n ∈ A n` for all `n`. -/
theorem mem_iff_exists_tendsto_of_tendsto_of_nonempty (h : Tendsto A atTop (𝓝 Z))
    (hA : ∀ n, (A n : Set X).Nonempty) {x : X} :
    x ∈ Z ↔ ∃ a : ℕ → X, (∀ n, a n ∈ A n) ∧ Tendsto a atTop (𝓝 x) := by
  classical
  rw [mem_iff_exists_tendsto_of_tendsto h]
  refine ⟨fun ⟨a, ha, hx⟩ ↦ ⟨fun n ↦ if a n ∈ A n then a n else (hA n).some, fun n ↦ ?_,
    hx.congr' ?_⟩, fun ⟨a, ha, hx⟩ ↦ ⟨a, .of_forall ha, hx⟩⟩
  · dsimp only
    split_ifs with hn
    · exact hn
    · exact (hA n).some_mem
  · filter_upwards [ha] with n hn using (ite_eq_left hn).symm

/-- The Hausdorff limit of closed sets `A n` is the intersection over `n` of the closures of
`⋃ m ≥ n, A m` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 7.3.4 (2)). -/
theorem coe_eq_iInter_closure_of_tendsto (h : Tendsto A atTop (𝓝 Z)) :
    (Z : Set X) = ⋂ n, closure (⋃ m ≥ n, (A m : Set X)) := by
  refine subset_antisymm (fun x hx ↦ mem_iInter.2 fun n ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨a, ha, hax⟩ := (mem_iff_exists_tendsto_of_tendsto h).1 hx
    exact mem_closure_of_tendsto hax (by
      filter_upwards [ha, eventually_ge_atTop n] with m hm hnm using mem_iUnion₂.2 ⟨m, hnm, hm⟩)
  · refine (mem_iff_infEDist_zero_of_closed Z.isClosed).2 (nonpos_iff_eq_zero.1 ?_)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := by simpa using hε.ne'
    obtain ⟨n, hn⟩ := eventually_atTop.1 (EMetric.tendsto_nhds.1 h (ε / 2) hε2)
    have h1 := (mem_closure_iff_infEDist_zero.1 (mem_iInter.1 hx n)).trans_lt hε2
    obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.1 h1
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
    calc infEDist x Z ≤ infEDist x (A m) + hausdorffEDist (A m : Set X) Z :=
          infEDist_le_infEDist_add_hausdorffEDist
      _ ≤ ε / 2 + ε / 2 := add_le_add ((infEDist_le_edist_of_mem hym).trans hxy.le) (hn m hm).le
      _ ≤ 0 + ε := by rw [ENNReal.add_halves, zero_add]

/-- In a compact space, a decreasing sequence of closed sets converges to its intersection. -/
theorem tendsto_closeds_of_antitone [CompactSpace X] (hA : Antitone A) :
    Tendsto A atTop (𝓝 (⨅ n, A n)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨W, -, φ, hφ, hW⟩ := isCompact_univ.tendsto_subseq (x := fun n ↦ A (ns n))
    fun _ ↦ mem_univ _
  refine ⟨φ, ?_⟩
  have hlim := hns.comp hφ.tendsto_atTop
  suffices ⨅ n, A n = W from this ▸ hW
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_iff_exists_tendsto_of_tendsto hW, ← SetLike.mem_coe,
    Closeds.coe_iInf, mem_iInter]
  refine ⟨fun h ↦ ⟨fun _ ↦ x, .of_forall fun n ↦ h _, tendsto_const_nhds⟩,
    fun ⟨a, ha, hax⟩ i ↦ (A i).isClosed.mem_of_tendsto hax ?_⟩
  filter_upwards [ha, hlim.eventually_ge_atTop i] with n hn hi using hA hi hn

/-- In a compact space, an increasing sequence of closed sets converges to the closure of its
union. -/
theorem tendsto_closeds_of_monotone [CompactSpace X] (hA : Monotone A) :
    Tendsto A atTop (𝓝 (Closeds.closure (⋃ n, (A n : Set X)))) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨W, -, φ, hφ, hW⟩ := isCompact_univ.tendsto_subseq (x := fun n ↦ A (ns n))
    fun _ ↦ mem_univ _
  refine ⟨φ, ?_⟩
  have hlim := hns.comp hφ.tendsto_atTop
  suffices Closeds.closure (⋃ n, (A n : Set X)) = W from this ▸ hW
  refine Closeds.ext (subset_antisymm (closure_minimal (iUnion_subset fun i x hx ↦ ?_)
    W.isClosed) fun x hx ↦ ?_)
  · refine (mem_iff_exists_tendsto_of_tendsto hW).2 ⟨fun _ ↦ x, ?_, tendsto_const_nhds⟩
    filter_upwards [hlim.eventually_ge_atTop i] with n hn using hA hn hx
  · obtain ⟨a, ha, hax⟩ := (mem_iff_exists_tendsto_of_tendsto hW).1 hx
    exact mem_closure_of_tendsto hax (ha.mono fun n hn ↦ mem_iUnion.2 ⟨_, hn⟩)

end EMetric

/-! ### Convex sets -/

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed convex sets of a normed space form a closed set for the Hausdorff distance
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 7.3.6). -/
theorem isClosed_setOf_convex : IsClosed {A : Closeds E | Convex ℝ (A : Set E)} := by
  refine IsSeqClosed.isClosed fun A Z hA hZ x hx y hy s t hs ht hst ↦ ?_
  obtain ⟨a, ha, hax⟩ := (mem_iff_exists_tendsto_of_tendsto hZ).1 hx
  obtain ⟨b, hb, hby⟩ := (mem_iff_exists_tendsto_of_tendsto hZ).1 hy
  refine (mem_iff_exists_tendsto_of_tendsto hZ).2
    ⟨fun n ↦ s • a n + t • b n, ?_, (hax.const_smul s).add (hby.const_smul t)⟩
  filter_upwards [ha, hb] with n h1 h2 using hA n h1 h2 hs ht hst

/-- **Blaschke's selection theorem** for closed sets: the closed convex subsets of a compact set `C`
in a Banach space form a compact set for the Hausdorff distance (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry* (2001), Remark 7.3.9). -/
theorem isCompact_setOf_convex_subset [CompleteSpace E] {C : Set E} (hC : IsCompact C) :
    IsCompact {A : Closeds E | Convex ℝ (A : Set E) ∧ (A : Set E) ⊆ C} := by
  refine isCompact_iff_totallyBounded_isComplete.2
    ⟨(Closeds.totallyBounded_subsets_of_totallyBounded hC.totallyBounded).subset fun _ h ↦ h.2, ?_⟩
  exact (isClosed_setOf_convex.inter
    (Closeds.isClosed_subsets_of_isClosed hC.isClosed)).isComplete

/-- **Blaschke's selection theorem**: the nonempty compact convex subsets of a compact set `C` in a
Banach space form a compact set for the Hausdorff distance (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry* (2001), Remark 7.3.9). -/
theorem isCompact_setOf_convex_subset_nonemptyCompacts [CompleteSpace E] {C : Set E}
    (hC : IsCompact C) :
    IsCompact {A : NonemptyCompacts E | Convex ℝ (A : Set E) ∧ (A : Set E) ⊆ C} :=
  NonemptyCompacts.isClosedEmbedding_toCloseds.isCompact_preimage (isCompact_setOf_convex_subset hC)

end Convex

end TopComb.MetricConvergence
