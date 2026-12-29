module

public import TopComb.WheelPartitions.NormalsPair

/-!
# Bisecting lines for an absolutely continuous planar probability

The offsets at a given direction can form a nontrivial interval. A single
compact ball carrying more than half the mass bounds all these intervals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace Topology

namespace TopComb.WheelPartitions.Cobweb

/-- Oriented line with a unit normal and signed offset. -/
abbrev Cut := Normal × ℝ

/-- The positive closed half-plane. -/
def above (l : Cut) := {p : Plane | l.2 ≤ ⟪l.1.val,p⟫}

/-- Reverse orientation. -/
def revCut (l : Cut) : Cut := (⟨-l.1.val, by simp⟩,-l.2)

theorem mem_revCut (l : Cut) (p : Plane) : p ∈ above (revCut l) ↔ ⟪l.1.val,p⟫ ≤ l.2 := by
  simp [above, revCut]

theorem measurable_above (l : Cut) : MeasurableSet (above l) :=
  (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet

/-- Mass of the intersection of the two positive half-planes. -/
def joint (μ : Measure Plane) (l m : Cut) := μ.real (above l ∩ above m)

/-- Closed family of oriented bisecting lines. -/
def bis (μ : Measure Plane) := {l : Cut | μ.real (above l) = 1/2}

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem split_mass (hμ : μ ≪ volume) {S : Set Plane} (hs : MeasurableSet S) (m : Cut) :
    μ.real (S ∩ above m) + μ.real (S ∩ above (revCut m)) = μ.real S := by
  have h : AEDisjoint μ (S ∩ above m) (S ∩ above (revCut m)) := by
    refine measure_mono_null ?_ (PowerDiagrams.measure_setOf_inner_eq hμ (unit_ne m.1) m.2)
    exact fun p hp => le_antisymm ((mem_revCut m p).mp hp.2.2) hp.1.2
  rw [← measureReal_union₀ (hs.inter (measurable_above _)).nullMeasurableSet h,
      ← inter_union_distrib_left,
    show above m ∪ above (revCut m) = univ from eq_univ_of_forall fun p =>
      (le_total m.2 ⟪m.1.val,p⟫).imp id (mem_revCut m p).mpr, inter_univ]

theorem mass_rev (hμ : μ ≪ volume) (l : Cut) :
    μ.real (above l) + μ.real (above (revCut l)) = 1 := by
  simpa using split_mass hμ MeasurableSet.univ l

theorem rev_bis (hμ : μ ≪ volume) {l : Cut} (hl : l ∈ bis μ) : revCut l ∈ bis μ := by
  change μ.real (above l) = 1/2 at hl
  change μ.real (above (revCut l)) = 1/2
  linarith [mass_rev hμ l]

theorem joint_swap (μ : Measure Plane) (l m : Cut) : joint μ l m = joint μ m l := by
  rw [joint, inter_comm, joint]

theorem joint_sum (hμ : μ ≪ volume) {m : Cut} (hm : m ∈ bis μ) (l : Cut) :
    joint μ l m + joint μ (revCut l) m = 1/2 := by
  rw [joint_swap μ l, joint_swap μ (revCut l)]
  exact (split_mass hμ (measurable_above m) l).trans hm

theorem continuous_joint (hμ : μ ≪ volume) :
    Continuous (fun z : Cut × Cut => joint μ z.1 z.2) := by
  let F := fun (l : Cut) (p : Plane) => ⟪l.1.val,p⟫ - l.2
  have hf : ∀ l, μ {p | F l p = 0} = 0 := fun l => by
    simpa [F, sub_eq_zero] using PowerDiagrams.measure_setOf_inner_eq hμ (unit_ne l.1) l.2
  have h := MassPartition.continuous_measureReal_setOf_forall_nonneg μ
    ![fun z : Cut × Cut => F z.1, fun z => F z.2]
    (by intro i; fin_cases i <;> simp [F] <;> fun_prop)
    (by intro z i; fin_cases i; exact hf _; exact hf _)
  simpa [Fin.forall_fin_succ, F, sub_nonneg, joint, above, Set.ofPred_and] using h

theorem continuous_above (hμ : μ ≪ volume) : Continuous fun l => μ.real (above l) := by
  simpa [joint, Function.comp_def] using (continuous_joint hμ).comp
    (show Continuous (fun l : Cut => (l,l)) by fun_prop)


theorem antitone_above (n : Normal) : Antitone (fun b => μ.real (above (n,b))) :=
  fun _ _ h => measureReal_mono (fun _ hp => le_trans h hp)

theorem bounds (hμ : μ ≪ volume) :
    ∃ B : ℝ, ∀ n : Normal, μ.real (above (n,B)) < 1/2 ∧ 1/2 < μ.real (above (n,-B)) := by
  let S := fun k : ℕ => {p : Plane | ‖p‖ ≤ k}
  have hm : Monotone S := fun _ _ h _ hp => le_trans hp (Nat.cast_le (α := ℝ) |>.mpr h)
  have hu : ⋃ k, S k = univ := eq_univ_of_forall fun p => mem_iUnion.mpr (exists_nat_ge ‖p‖)
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hm)
  rw [hu, measure_univ, ENNReal.toReal_one] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).exists
  have hb (n : Normal) : 1/2 < μ.real (above (n,-(k:ℝ))) := by
    refine lt_of_lt_of_le (show 1/2 < μ.real (S k) from hk) (measureReal_mono ?_)
    intro p hp
    have h := abs_real_inner_le_norm n.val p
    rw [unit, one_mul] at h
    exact (abs_le.mp (h.trans hp)).1
  refine ⟨k, fun n => ⟨?_, hb n⟩⟩
  have h : 1/2 < μ.real (above (revCut (n,k))) := hb _
  linarith [mass_rev hμ (n,k)]

theorem offset_connected (hμ : μ ≪ volume) (n : Normal) :
    IsConnected {b : ℝ | (n,b) ∈ bis μ} := by
  obtain ⟨B,hB⟩ := bounds hμ
  have h : Continuous (fun b => μ.real (above (n,b))) :=
    (continuous_above hμ).comp (Continuous.prodMk_right n)
  refine ⟨intermediate_value_univ B (-B) h ⟨(hB n).1.le,(hB n).2.le⟩,
    isPreconnected_iff_ordConnected.mpr ⟨?_⟩⟩
  exact fun {_} hu {_} hv _ h => le_antisymm
    ((antitone_above n h.1).trans_eq hu) (hv.symm.trans_le (antitone_above n h.2))

theorem bounded_bis (hμ : μ ≪ volume) :
    ∃ B : ℝ, ∀ l ∈ bis μ, l.2 ∈ Icc (-B) B := by
  obtain ⟨B,hB⟩ := bounds hμ
  refine ⟨B, fun ⟨n,b⟩ hb => ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩⟩
  · exact (hB n).2.not_ge ((antitone_above n h.le).trans_eq hb)
  · exact (hB n).1.not_ge (Eq.trans_le (Eq.symm hb) (antitone_above n h.le))

theorem compact_bis (hμ : μ ≪ volume) : IsCompact (bis μ) := by
  obtain ⟨B,hB⟩ := bounded_bis hμ
  have : CompactSpace Normal := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset
    (isClosed_eq (continuous_above hμ) continuous_const) fun l hl => ⟨mem_univ _,hB l hl⟩

theorem connected_bis (hμ : μ ≪ volume) : IsConnected (bis μ) := by
  have := normal_connected
  exact connected_graph (compact_bis hμ) (offset_connected hμ)

end TopComb.WheelPartitions.Cobweb
