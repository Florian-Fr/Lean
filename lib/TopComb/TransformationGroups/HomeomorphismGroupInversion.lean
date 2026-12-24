module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TopComb.TransformationGroups.HomeomorphismGroup

/-!
# A locally compact space for which inversion of homeomorphisms is not continuous

For a locally compact Hausdorff space `X` the composition of the group `Homeo(X)` with the
compact-open topology is continuous, but in general the inversion `f ↦ f⁻¹` is not; for locally
connected `X` it is (`TopComb.CompactOpenHomeo.continuous_inv_of_locallyConnected`).

The example is the disjoint union `X` of a convergent sequence `0, 1, 2, … → ∞` and an infinite
discrete space with the points `0', 1', 2', …`. The homeomorphism `TopComb.sequenceShift n` maps

* the points `m` of the sequence with `n ≤ m` to `m + 1`, and `n'` to `n`,
* the discrete points `m'` with `n < m` to `(m - 1)'`,

and leaves the other points fixed. For `n → ∞` these homeomorphisms converge to the identity in the
compact-open topology, since a compact subset of `X` contains only finitely many of the points `m'`.
But the inverse of `sequenceShift n` maps the point `n` of the convergent sequence to `n'`. So the
inverses do not converge to the identity (`TopComb.not_continuous_inv_compactOpenHomeo`).

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 8, the remark before (1.24).
-/

@[expose] public section

open Set Filter Topology

namespace TopComb

/-- The disjoint union of a convergent sequence and an infinite discrete space. -/
abbrev SequenceSum : Type := OnePoint ℕ ⊕ ℕ

/-- A map on `SequenceSum` is continuous if it is continuous along the convergent sequence. -/
theorem SequenceSum.continuous_of_tendsto {Y : Type*} [TopologicalSpace Y] {h : SequenceSum → Y}
    (hh : Tendsto (fun m : ℕ ↦ h (.inl m)) atTop (𝓝 (h (.inl OnePoint.infty)))) : Continuous h :=
  continuous_sum_dom.2 ⟨(OnePoint.continuous_iff_from_nat _).2 hh, continuous_of_discreteTopology⟩

/-- The neighbourhoods of the limit point `∞` are the sets which contain `∞` and almost all points
of the sequence. -/
theorem SequenceSum.eventually_nhds_infty {P : SequenceSum → Prop} :
    (∀ᶠ x in 𝓝 (.inl OnePoint.infty), P x) ↔
      P (.inl OnePoint.infty) ∧ ∀ᶠ m : ℕ in atTop, P (.inl (m : OnePoint ℕ)) := by
  rw [nhds_inl, eventually_map, OnePoint.nhds_infty_eq, eventually_sup, eventually_map,
    coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop, eventually_pure,
    and_comm]

/-- The points of the sequence are isolated points. -/
theorem SequenceSum.nhds_inl_coe (m : ℕ) :
    𝓝 (.inl (m : OnePoint ℕ) : SequenceSum) = pure (.inl (m : OnePoint ℕ)) := by
  rw [nhds_inl, OnePoint.nhds_coe_eq, nhds_discrete, map_pure, map_pure]

/-- The points of the discrete space are isolated points. -/
theorem SequenceSum.nhds_inr_coe (m : ℕ) : 𝓝 (.inr m : SequenceSum) = pure (.inr m) := by
  rw [nhds_inr, nhds_discrete, map_pure]

/-- The disjoint union of a convergent sequence and an infinite discrete space is locally
compact. -/
instance : LocallyCompactSpace SequenceSum :=
  have : WeaklyLocallyCompactSpace SequenceSum := ⟨fun x ↦ by
    rcases x with x | m
    · exact ⟨_, isCompact_range continuous_inl, isOpen_range_inl.mem_nhds ⟨x, rfl⟩⟩
    · refine ⟨{.inr m}, isCompact_singleton, ?_⟩
      rw [SequenceSum.nhds_inr_coe]
      exact mem_pure.2 rfl⟩
  inferInstance

/-- The bijection underlying `TopComb.sequenceShift`. -/
def sequenceShiftEquiv (n : ℕ) : SequenceSum ≃ SequenceSum where
  toFun
    | .inl none => .inl none
    | .inl (some m) => if m < n then .inl (m : OnePoint ℕ) else .inl ((m + 1 : ℕ) : OnePoint ℕ)
    | .inr m => if m < n then .inr m else if m = n then .inl (n : OnePoint ℕ) else .inr (m - 1)
  invFun
    | .inl none => .inl none
    | .inl (some m) =>
      if m < n then .inl (m : OnePoint ℕ) else if m = n then .inr n else
        .inl ((m - 1 : ℕ) : OnePoint ℕ)
    | .inr m => if m < n then .inr m else .inr (m + 1)
  left_inv x := by
    rcases x with (_ | m) | m
    · rfl
    · refine Eq.trans ?_ (rfl : (.inl (m : OnePoint ℕ) : SequenceSum) = _)
      by_cases h : m < n
      · simp [h]
      · simp [h, show ¬ m + 1 < n by omega, show m + 1 ≠ n by omega]
    · rcases lt_trichotomy m n with h | rfl | h
      · simp [h]
      · simp
      · simp [show ¬ m < n by omega, h.ne', show ¬ m - 1 < n by omega,
          show m - 1 + 1 = m by omega]
  right_inv x := by
    rcases x with (_ | m) | m
    · rfl
    · refine Eq.trans ?_ (rfl : (.inl (m : OnePoint ℕ) : SequenceSum) = _)
      rcases lt_trichotomy m n with h | rfl | h
      · simp [h]
      · simp
      · simp [show ¬ m < n by omega, h.ne', show ¬ m - 1 < n by omega,
          show m - 1 + 1 = m by omega]
    · by_cases h : m < n
      · simp [h]
      · simp [h, show ¬ m + 1 < n by omega, show m + 1 ≠ n by omega]

/-- On the points of the sequence the shift is `m ↦ m` for `m < n` and `m ↦ m + 1` for `n ≤ m`. -/
theorem sequenceShiftEquiv_inl (n m : ℕ) : sequenceShiftEquiv n (.inl (m : OnePoint ℕ)) =
    if m < n then .inl (m : OnePoint ℕ) else .inl ((m + 1 : ℕ) : OnePoint ℕ) := rfl

/-- The shift fixes the limit point. -/
theorem sequenceShiftEquiv_infty (n : ℕ) :
    sequenceShiftEquiv n (.inl OnePoint.infty) = .inl OnePoint.infty := rfl

/-- The shift fixes the discrete points `m'` with `m < n`. -/
theorem sequenceShiftEquiv_inr {n m : ℕ} (h : m < n) : sequenceShiftEquiv n (.inr m) = .inr m :=
  ite_eq_left h

/-- The inverse of the shift maps the point `n` of the sequence to the discrete point `n'`. -/
theorem sequenceShiftEquiv_symm_self (n : ℕ) :
    (sequenceShiftEquiv n).symm (.inl (n : OnePoint ℕ)) = .inr n :=
  (Equiv.symm_apply_eq _).2 (by simp [sequenceShiftEquiv])

/-- **The homeomorphism** of the disjoint union of a convergent sequence and an infinite discrete
space which maps the points `m` of the sequence with `n ≤ m` to `m + 1`, the discrete point `n'` to
the point `n` of the sequence, and the discrete points `m'` with `n < m` to `(m - 1)'`. -/
def sequenceShift (n : ℕ) : CompactOpenHomeo SequenceSum :=
  .ofHomeomorph
    { sequenceShiftEquiv n with
      continuous_toFun := by
        refine SequenceSum.continuous_of_tendsto ?_
        have h : Tendsto (fun m : ℕ ↦ (.inl ((m + 1 : ℕ) : OnePoint ℕ) : SequenceSum)) atTop
            (𝓝 (.inl OnePoint.infty)) :=
          ((OnePoint.continuous_iff_from_nat _).1 continuous_inl).comp (tendsto_add_atTop_nat 1)
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop n] with m hm
        exact (ite_eq_right (not_lt.2 hm)).symm
      continuous_invFun := by
        refine SequenceSum.continuous_of_tendsto ?_
        have h : Tendsto (fun m : ℕ ↦ (.inl ((m - 1 : ℕ) : OnePoint ℕ) : SequenceSum)) atTop
            (𝓝 (.inl OnePoint.infty)) :=
          ((OnePoint.continuous_iff_from_nat _).1 continuous_inl).comp (tendsto_sub_atTop_nat 1)
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop n] with m hm
        exact ((ite_eq_right (not_lt.2 hm.le)).trans (ite_eq_right hm.ne')).symm }

/-- The homeomorphisms `sequenceShift n` converge to the identity in the compact-open topology. -/
theorem tendsto_sequenceShift : Tendsto sequenceShift atTop (𝓝 1) := by
  rw [CompactOpenHomeo.isInducing_toContinuousMap.tendsto_nhds_iff,
    ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  refine hK.induction_on (p := fun S ↦ ∀ᶠ n in atTop, MapsTo (sequenceShiftEquiv n) S U)
    (Eventually.of_forall fun _ ↦ mapsTo_empty _ _)
    (fun _ _ hst ht ↦ ht.mono fun _ hf ↦ hf.mono_left hst)
    (fun _ _ hs ht ↦ by filter_upwards [hs, ht] with f h h' using h.union h') fun x hx ↦ ?_
  have hxU : x ∈ U := hKU hx
  rcases x with x | m
  on_goal 1 => induction x using OnePoint.rec with | infty => ?_ | coe m => ?_
  · refine ⟨{x | ∀ n, sequenceShiftEquiv n x ∈ U}, mem_nhdsWithin_of_mem_nhds ?_,
      Eventually.of_forall fun n x hx ↦ hx n⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (SequenceSum.eventually_nhds_infty.1 (hU.mem_nhds hxU)).2
    refine SequenceSum.eventually_nhds_infty.2 ⟨fun _ ↦ hxU, ?_⟩
    filter_upwards [eventually_ge_atTop M] with m hm n
    rw [sequenceShiftEquiv_inl]
    split_ifs
    exacts [hM m hm, hM (m + 1) (by omega)]
  · refine ⟨{.inl (m : OnePoint ℕ)}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · rw [SequenceSum.nhds_inl_coe]
      exact mem_pure.2 rfl
    · filter_upwards [eventually_gt_atTop m] with n hn
      rw [mapsTo_singleton, sequenceShiftEquiv_inl, ite_eq_left hn]
      exact hxU
  · refine ⟨{.inr m}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
    · rw [SequenceSum.nhds_inr_coe]
      exact mem_pure.2 rfl
    · filter_upwards [eventually_gt_atTop m] with n hn
      rw [mapsTo_singleton, sequenceShiftEquiv_inr hn]
      exact hxU

/-- **Inversion of homeomorphisms is in general not continuous** in the compact-open topology for a
locally compact Hausdorff space: it is not continuous for the disjoint union of a convergent
sequence and an infinite discrete space. -/
theorem not_continuous_inv_compactOpenHomeo :
    ¬ Continuous fun f : CompactOpenHomeo SequenceSum ↦ f⁻¹ := by
  intro h
  have h1 := (h.tendsto 1).comp tendsto_sequenceShift
  rw [inv_one] at h1
  have h2 := h1.eventually_mem ((CompactOpenHomeo.isOpen_setOfPred_mapsTo
    (isCompact_range (continuous_inl (X := OnePoint ℕ) (Y := ℕ)))
    (isOpen_range_inl (X := OnePoint ℕ) (Y := ℕ))).mem_nhds fun x hx ↦ hx)
  obtain ⟨n, hn⟩ := h2.exists
  obtain ⟨y, hy⟩ := hn ⟨(n : OnePoint ℕ), rfl⟩
  exact Sum.inl_ne_inr (hy.trans (sequenceShiftEquiv_symm_self n))

/-- There is a locally compact Hausdorff space `X` for which `Homeo(X)` with the compact-open
topology is not a topological group. -/
theorem not_isTopologicalGroup_compactOpenHomeo :
    LocallyCompactSpace SequenceSum ∧ T2Space SequenceSum ∧
      ¬ IsTopologicalGroup (CompactOpenHomeo SequenceSum) :=
  ⟨inferInstance, inferInstance, fun h ↦ not_continuous_inv_compactOpenHomeo h.continuous_inv⟩

end TopComb
