module

public import MetricReconstruction.PersistenceDecoratedBarcode
public import MetricReconstruction.PersistenceTameFiniteDiagram
public import MetricReconstruction.PersistenceTameDecoratedFiniteDiagram

import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

/-!
# Recovering endpoint multiplicities of interval sums

On a separated rectangle the alternating rank count is the number of labels
born between its birth cuts and dying between its death cuts. Near an interior
point the labels at any other endpoint pair can be excluded by shrinking.
-/

noncomputable section

open CategoryTheory Filter Set
open scoped NNReal ENNReal Topology Classical BigOperators

namespace MetricReconstruction

variable (k : Type*) [Field k] {ι : Type*} (bars : ι → DecoratedPersistenceBar)

namespace PersistenceDiagramRectangle

/-- Selection by the birth and death cuts, with boundary assignment determined by
whether the interval includes its endpoints. -/
def Selects (R : PersistenceDiagramRectangle) (bar : DecoratedPersistenceBar) : Prop :=
  (¬ bar.BornBy R.left ∧ bar.BornBy R.right) ∧ (bar.DiesAfter R.bottom ∧ ¬ bar.DiesAfter R.top)

theorem Selects.mono {R S : PersistenceDiagramRectangle} {bar : DecoratedPersistenceBar}
    (h : R.Selects bar) (ha : S.left ≤ R.left) (hb : R.right ≤ S.right)
    (hc : S.bottom ≤ R.bottom) (hd : R.top ≤ S.top) : S.Selects bar :=
  ⟨⟨fun h' => h.1.1 (h'.mono ha), h.1.2.mono hb⟩, h.2.1.anti hc, fun h' => h.2.2 (h'.anti hd)⟩

theorem Selects.birth_ge {R : PersistenceDiagramRectangle} {bar : DecoratedPersistenceBar}
    (h : R.Selects bar) : R.left ≤ bar.birth :=
  le_of_not_gt fun hl => h.1.1 (Or.inl hl)

theorem Selects.death_le {R : PersistenceDiagramRectangle} {bar : DecoratedPersistenceBar}
    (h : R.Selects bar) : bar.death ≤ (R.top : ℝ≥0∞) :=
  le_of_not_gt fun hr => h.2.2 (Or.inl hr)

theorem Selects.death_ne_top {R : PersistenceDiagramRectangle} {bar : DecoratedPersistenceBar}
    (h : R.Selects bar) : bar.death ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h.death_le

theorem Selects.mem_closedRectangle {R : PersistenceDiagramRectangle} {bar : DecoratedPersistenceBar}
    (h : R.Selects bar) : (bar.birth, bar.death.toNNReal) ∈ R.closedRectangle := by
  have hcoe := ENNReal.coe_toNNReal h.death_ne_top
  exact ⟨⟨h.birth_ge, h.1.2.birth_le⟩,
    ENNReal.coe_le_coe.mp (hcoe ▸ h.2.1.le_death), ENNReal.coe_le_coe.mp (hcoe ▸ h.death_le)⟩

theorem selects_of_contains {R : PersistenceDiagramRectangle} {bar : DecoratedPersistenceBar}
    {p : ℝ≥0 × ℝ≥0} (h : R.Contains p) (hb : bar.birth = p.1) (hd : bar.death = (p.2 : ℝ≥0∞)) :
    R.Selects bar := by
  refine ⟨⟨fun hn => h.1.not_ge (hb ▸ hn.birth_le), Or.inl (hb ▸ h.2.1)⟩, ?_⟩
  refine ⟨Or.inl ?_, fun hn => (ENNReal.coe_lt_coe.mpr h.2.2.2).not_ge (hd ▸ hn.le_death)⟩
  rw [hd]
  exact ENNReal.coe_lt_coe.mpr h.2.2.1

private theorem finite_crosses (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    (R : PersistenceDiagramRectangle) :
    Finite {i : ι // (bars i).BornBy R.right ∧ (bars i).DiesAfter R.bottom} :=
  (isQTame_decoratedBarModule_iff k bars).mp hV _ _ R.right_lt_bottom

theorem finite_selected (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    (R : PersistenceDiagramRectangle) : {i | R.Selects (bars i)}.Finite := by
  let _ := R.finite_crosses k bars hV
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun i : {i // R.Selects (bars i)} => ⟨i.val, i.property.1.2, i.property.2.1⟩ :
      {i // R.Selects (bars i)} → {i // (bars i).BornBy R.right ∧ (bars i).DiesAfter R.bottom})
    fun _ _ he => Subtype.ext (congrArg (fun i : {i // (bars i).BornBy R.right ∧
      (bars i).DiesAfter R.bottom} => i.val) he))

private theorem natCard_subtype_indicator {J : Type*} [Fintype J] (p : J → Prop) :
    (Nat.card {j // p j} : ℤ) = ∑ j, if p j then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]

/-- A separated rectangle counts the labels it selects in a q-tame interval sum. -/
theorem count_decoratedBarModule (hV : IsQTamePersistenceModule (decoratedBarModule k bars))
    (R : PersistenceDiagramRectangle) : R.count (decoratedBarModule k bars) =
      Nat.card {i // R.Selects (bars i)} := by
  let J := {i : ι // (bars i).BornBy R.right ∧ (bars i).DiesAfter R.bottom}
  let _ : Finite J := R.finite_crosses k bars hV
  let _ := Fintype.ofFinite J
  have hr {s t : ℝ≥0} (hst : s ≤ t) (hs : s ≤ R.right) (ht : R.bottom ≤ t) :
      persistenceRank (decoratedBarModule k bars) hst =
        Nat.card {i : J // (bars i.val).BornBy s ∧ (bars i.val).DiesAfter t} := by
    rw [persistenceRank_decoratedBarModule]
    exact Nat.card_congr {
      toFun i := ⟨⟨i.val, i.property.1.mono hs, i.property.2.anti ht⟩, i.property⟩
      invFun i := ⟨i.val.val, i.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hsel : Nat.card {i // R.Selects (bars i)} = Nat.card {i : J // R.Selects (bars i.val)} :=
    Nat.card_congr {
      toFun i := ⟨⟨i.val, i.property.1.2, i.property.2.1⟩, i.property⟩
      invFun i := ⟨i.val.val, i.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  apply Int.ofNat_inj.mp
  rw [count, persistenceRectangleCount_cast hV, hsel, hr _ le_rfl le_rfl,
    hr _ R.left_le_right R.bottom_le_top, hr _ R.left_le_right le_rfl, hr _ le_rfl R.bottom_le_top]
  simp only [natCard_subtype_indicator, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Selects, i.property.1, i.property.2, true_and, and_true, ite_true]
  by_cases hl : (bars i.val).BornBy R.left <;> by_cases ht : (bars i.val).DiesAfter R.top <;> simp [hl, ht]

end PersistenceDiagramRectangle

private theorem exists_rectangle_contains {p : ℝ≥0 × ℝ≥0}
    (hpos : 0 < p.1) (hbd : p.1 < p.2) : ∃ R : PersistenceDiagramRectangle, R.Contains p := by
  obtain ⟨b, hb, hb'⟩ := exists_between hbd
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  have hd := lt_add_of_pos_right p.2 (zero_lt_one : (0 : ℝ≥0) < 1)
  exact ⟨⟨0, b, c, p.2 + 1, zero_le, hc, hc'.le.trans hd.le⟩, hpos, hb, hc', hd⟩

private theorem exists_nested_rectangle_avoiding_finite {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p) {F : Set (ℝ≥0 × ℝ≥0)} (hF : F.Finite) (hpF : p ∉ F) :
    ∃ S : PersistenceDiagramRectangle, S.Contains p ∧ S.closedRectangle ⊆ Fᶜ ∧
      R.left ≤ S.left ∧ S.right ≤ R.right ∧ R.bottom ≤ S.bottom ∧ S.top ≤ R.top := by
  obtain ⟨U, hU, U', hU', hrect⟩ := mem_nhds_prod_iff.mp (hF.isClosed.isOpen_compl.mem_nhds hpF)
  obtain ⟨l, r, hl, hUU⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨R.left, hp.1⟩
    ⟨R.right, hp.2.1⟩).mp (inter_mem hU (Ioo_mem_nhds hp.1 hp.2.1))
  obtain ⟨b, t, hb, hUU'⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨R.bottom, hp.2.2.1⟩
    ⟨R.top, hp.2.2.2⟩).mp (inter_mem hU' (Ioo_mem_nhds hp.2.2.1 hp.2.2.2))
  obtain ⟨l', hl₁, hl₂⟩ := exists_between hl.1
  obtain ⟨r', hr₁, hr₂⟩ := exists_between hl.2
  obtain ⟨b', hb₁, hb₂⟩ := exists_between hb.1
  obtain ⟨t', ht₁, ht₂⟩ := exists_between hb.2
  have hl' := (hUU ⟨hl₁, hl₂.trans hl.2⟩).2.1.le
  have hr' := (hUU ⟨hl.1.trans hr₁, hr₂⟩).2.2.le
  have hb' := (hUU' ⟨hb₁, hb₂.trans hb.2⟩).2.1.le
  have ht' := (hUU' ⟨hb.1.trans ht₁, ht₂⟩).2.2.le
  refine ⟨⟨l', r', b', t', hl₂.le.trans hr₁.le, hr'.trans_lt (R.right_lt_bottom.trans_le hb'),
    hb₂.le.trans ht₁.le⟩, ⟨hl₂, hr₁, hb₂, ht₁⟩, ?_, hl', hr', hb', ht'⟩
  intro q hq
  exact hrect ⟨(hUU ⟨hl₁.trans_le hq.1.1, hq.1.2.trans_lt hr₂⟩).1,
    (hUU' ⟨hb₁.trans_le hq.2.1, hq.2.2.trans_lt ht₂⟩).1⟩

private theorem exists_rectangle_selects_iff_endpoints
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hR : R.Contains p) :
    ∃ S : PersistenceDiagramRectangle, S.Contains p ∧
      ∀ i, S.Selects (bars i) ↔ (bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞) := by
  let F := (fun i => ((bars i).birth, (bars i).death.toNNReal)) '' {i | R.Selects (bars i)} \ {p}
  have hF : F.Finite := ((R.finite_selected k bars hV).image _).sdiff
  obtain ⟨S, hS, hav, ha, hb, hc, hd⟩ := exists_nested_rectangle_avoiding_finite hR hF
    (fun h => h.2 (Set.mem_singleton _))
  refine ⟨S, hS, fun i => ⟨?_, fun hi => PersistenceDiagramRectangle.selects_of_contains hS hi.1 hi.2⟩⟩
  intro hi
  have hs : ((bars i).birth, (bars i).death.toNNReal) = p := by
    by_contra hn
    exact (hav hi.mem_closedRectangle) ⟨⟨i, hi.mono ha hb hc hd, rfl⟩, hn⟩
  have hcoe := ENNReal.coe_toNNReal hi.death_ne_top
  exact ⟨congrArg Prod.fst hs, hcoe.symm.trans (congrArg (fun q : ℝ≥0 × ℝ≥0 => (q.2 : ℝ≥0∞)) hs)⟩

/-- Every separated interior endpoint pair of a q-tame decorated interval sum
has the multiplicity of its interval labels. -/
theorem persistencePointMultiplicity_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) {p : ℝ≥0 × ℝ≥0}
    (hpos : 0 < p.1) (hbd : p.1 < p.2) :
    persistencePointMultiplicity (decoratedBarModule k bars) p =
      Nat.card {i // (bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)} := by
  let V := decoratedBarModule k bars
  let E := {i : ι | (bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)}
  obtain ⟨R, hR⟩ := exists_rectangle_contains hpos hbd
  have hE (S : PersistenceDiagramRectangle) (hS : S.Contains p) : E ⊆ {i | S.Selects (bars i)} :=
    fun i hi => PersistenceDiagramRectangle.selects_of_contains hS hi.1 hi.2
  apply le_antisymm
  · obtain ⟨S, hS, he⟩ := exists_rectangle_selects_iff_endpoints k bars hV hR
    have hm := persistencePointMultiplicity_le_count V hS
    rw [S.count_decoratedBarModule k bars hV] at hm
    exact hm.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight he))
  · obtain ⟨S, hS, he⟩ := exists_count_eq_persistencePointMultiplicity V ⟨R, hR⟩
    rw [← he, S.count_decoratedBarModule k bars hV]
    let _ : Finite {i // S.Selects (bars i)} := (S.finite_selected k bars hV).to_subtype
    exact Nat.card_le_card_of_injective (Set.inclusion (hE S hS)) (Set.inclusion_injective _)

private theorem delayedCrossing_iff {s t : ℝ≥0} (h : s ≤ t) (hs : 1 ≤ s)
    (b : DecoratedPersistenceBar) :
    (b.delay 1).BornBy s ∧ (b.delay 1).DiesAfter t ↔ b.BornBy (s - 1) ∧ b.DiesAfter (t - 1) := by
  have hb := b.bornBy_delay_add_iff (s - 1) 1
  have hd := b.diesAfter_delay_add_iff (t - 1) 1
  rw [tsub_add_cancel_of_le hs] at hb
  rw [tsub_add_cancel_of_le (hs.trans h)] at hd
  exact and_congr hb hd

/-- Padding an interval sum at zero translates its rank invariant by the
same amount as translating every decorated endpoint. -/
theorem persistenceRank_padAtZero_decoratedBarModule {s t : ℝ≥0} (h : s ≤ t) :
    persistenceRank (persistencePadAtZero (decoratedBarModule k bars)) h =
      persistenceRank (decoratedBarModule k (fun i => (bars i).delay 1)) h := by
  by_cases hs : 1 ≤ s
  · rw [persistenceRank_padAtZero_of_le _ h hs, persistenceRank_decoratedBarModule,
      persistenceRank_decoratedBarModule]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => (delayedCrossing_iff h hs (bars i)).symm))
  · rw [persistenceRank_padAtZero_of_lt _ h (lt_of_not_ge hs), persistenceRank_decoratedBarModule]
    have : IsEmpty {i : ι // ((bars i).delay 1).BornBy s ∧ ((bars i).delay 1).DiesAfter t} :=
      ⟨fun i => DecoratedPersistenceBar.not_bornBy_delay_of_lt (bars i.val) (lt_of_not_ge hs) i.property.1⟩
    exact Nat.card_of_isEmpty.symm

private theorem isQTame_decoratedBarModule_delay_one
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    IsQTamePersistenceModule (decoratedBarModule k (fun i => (bars i).delay 1)) := by
  apply (isQTame_decoratedBarModule_iff _ _).mpr
  intro s t hst
  by_cases hs : 1 ≤ s
  · let _ := (isQTame_decoratedBarModule_iff k bars).mp hV _ _ (tsub_lt_tsub_right_of_le hs hst)
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight (fun i => (delayedCrossing_iff hst.le hs (bars i)).symm))
  · have : IsEmpty {i : ι // ((bars i).delay 1).BornBy s ∧ ((bars i).delay 1).DiesAfter t} :=
      ⟨fun i => DecoratedPersistenceBar.not_bornBy_delay_of_lt (bars i.val) (lt_of_not_ge hs) i.property.1⟩
    infer_instance

private theorem rectangleCount_padAtZero_decoratedBarModule (R : PersistenceDiagramRectangle) :
    R.count (persistencePadAtZero (decoratedBarModule k bars)) =
      R.count (decoratedBarModule k (fun i => (bars i).delay 1)) := by
  simp only [PersistenceDiagramRectangle.count, persistenceRectangleCount,
    persistenceRank_padAtZero_decoratedBarModule]

/-- The full finite-death diagram of a q-tame interval sum recovers its
endpoint multiplicities, including birth zero, for any endpoint decorations. -/
theorem persistenceFinitePointMultiplicity_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) {p : ℝ≥0 × ℝ≥0} (hbd : p.1 < p.2) :
    persistenceFinitePointMultiplicity (decoratedBarModule k bars) p =
      Nat.card {i // (bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)} := by
  let q : ℝ≥0 × ℝ≥0 := (p.1 + 1, p.2 + 1)
  have hq₁ : 0 < q.1 := zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)
  have hq₂ : q.1 < q.2 := add_lt_add_left hbd 1
  change persistencePointMultiplicity (persistencePadAtZero (decoratedBarModule k bars)) q = _
  rw [show persistencePointMultiplicity (persistencePadAtZero (decoratedBarModule k bars)) q =
      persistencePointMultiplicity (decoratedBarModule k (fun i => (bars i).delay 1)) q from by
        simp only [persistencePointMultiplicity, rectangleCount_padAtZero_decoratedBarModule]]
  rw [persistencePointMultiplicity_decoratedBarModule k _ (isQTame_decoratedBarModule_delay_one k bars hV)
    hq₁ hq₂]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => by
    simp only [q, DecoratedPersistenceBar.delay, PersistenceBar.delay, add_left_inj, ENNReal.coe_add,
      ENNReal.add_left_inj ENNReal.coe_ne_top]))

namespace PersistenceDiagramRectangle

private theorem corner_isSubrectangle {R : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0}
    (hp : R.Contains p) (b d : PersistenceEndpointSide) : (R.corner hp b d).IsSubrectangle R := by
  cases b <;> cases d
  · exact ⟨le_rfl, hp.2.1.le, le_rfl, hp.2.2.2.le⟩
  · exact ⟨le_rfl, hp.2.1.le, hp.2.2.1.le, le_rfl⟩
  · exact ⟨hp.1.le, le_rfl, le_rfl, hp.2.2.2.le⟩
  · exact ⟨hp.1.le, le_rfl, hp.2.2.1.le, le_rfl⟩

/-- A label with endpoints at the cuts belongs to precisely its decorated corner. -/
theorem selects_corner_iff_of_endpoints {R : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0}
    (hp : R.Contains p) (b d : PersistenceEndpointSide) {bar : DecoratedPersistenceBar}
    (hb : bar.birth = p.1) (hd : bar.death = (p.2 : ℝ≥0∞)) :
    (R.corner hp b d).Selects bar ↔ bar.birthSide = b ∧ bar.deathSide = d := by
  have hl : ¬ bar.BornBy R.left := fun h => hp.1.not_ge (hb ▸ h.birth_le)
  have hr : bar.BornBy R.right := Or.inl (hb ▸ hp.2.1)
  have hB : bar.BornBy p.1 ↔ bar.birthClosed = true := by simp [DecoratedPersistenceBar.BornBy, hb]
  have hD : bar.DiesAfter p.2 ↔ bar.deathClosed = true := by simp [DecoratedPersistenceBar.DiesAfter, hd]
  have hbottom : bar.DiesAfter R.bottom := Or.inl (hd ▸ ENNReal.coe_lt_coe.mpr hp.2.2.1)
  have htop : ¬ bar.DiesAfter R.top := fun h =>
    (ENNReal.coe_lt_coe.mpr hp.2.2.2).not_ge (hd ▸ h.le_death)
  cases b <;> cases d <;> simp [corner, cornerClosed, birthPart, splitBirthLower, splitBirthUpper,
    splitDeathLower, splitDeathUpper, Selects, hl, hr, hB, hD, hbottom, htop]

end PersistenceDiagramRectangle

/-- At an interior point, the multiplicity of each decorated corner equals
the number of interval labels with those endpoints and decorations. -/
theorem persistenceDecoratedPointMultiplicity_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) {p : ℝ≥0 × ℝ≥0}
    (hpos : 0 < p.1) (hbd : p.1 < p.2) (b d : PersistenceEndpointSide) :
    persistenceDecoratedPointMultiplicity (decoratedBarModule k bars) p b d =
      Nat.card {i // ((bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)) ∧
        (bars i).birthSide = b ∧ (bars i).deathSide = d} := by
  let V := decoratedBarModule k bars
  let E := {i | ((bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)) ∧
    (bars i).birthSide = b ∧ (bars i).deathSide = d}
  obtain ⟨R, hR⟩ := exists_rectangle_contains hpos hbd
  have hE (S : PersistenceDiagramRectangle) (hS : S.Contains p) :
      E ⊆ {i | (S.corner hS b d).Selects (bars i)} :=
    fun i hi => (PersistenceDiagramRectangle.selects_corner_iff_of_endpoints hS b d hi.1.1 hi.1.2).mpr hi.2
  apply le_antisymm
  · obtain ⟨S, hS, he⟩ := exists_rectangle_selects_iff_endpoints k bars hV hR
    have hsub := PersistenceDiagramRectangle.corner_isSubrectangle hS b d
    have hsel (i : ι) : (S.corner hS b d).Selects (bars i) ↔ i ∈ E := by
      refine ⟨fun hi => ?_, fun hi => hE S hS hi⟩
      have hend := (he i).mp (hi.mono hsub.left_le hsub.right_le hsub.bottom_le hsub.top_le)
      exact ⟨hend, (PersistenceDiagramRectangle.selects_corner_iff_of_endpoints hS b d hend.1 hend.2).mp hi⟩
    have hm := persistenceDecoratedPointMultiplicity_le_corner_count V hS b d
    rw [(S.corner hS b d).count_decoratedBarModule k bars hV] at hm
    exact hm.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight hsel))
  · obtain ⟨S, hS, he⟩ := exists_corner_count_eq_persistenceDecoratedPointMultiplicity V ⟨R, hR⟩ b d
    rw [← he, (S.corner hS b d).count_decoratedBarModule k bars hV]
    let _ : Finite {i // (S.corner hS b d).Selects (bars i)} := ((S.corner hS b d).finite_selected k bars hV).to_subtype
    exact Nat.card_le_card_of_injective (Set.inclusion (hE S hS)) (Set.inclusion_injective _)

/-- Padding recovers the decorated endpoint multiplicities of an interval sum
also at birth zero. -/
theorem persistenceDecoratedPointMultiplicity_padAtZero_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) {p : ℝ≥0 × ℝ≥0} (hbd : p.1 < p.2)
    (b d : PersistenceEndpointSide) :
    persistenceDecoratedPointMultiplicity (persistencePadAtZero (decoratedBarModule k bars))
        (p.1 + 1, p.2 + 1) b d =
      Nat.card {i // ((bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)) ∧
        (bars i).birthSide = b ∧ (bars i).deathSide = d} := by
  let q : ℝ≥0 × ℝ≥0 := (p.1 + 1, p.2 + 1)
  have hq₁ : 0 < q.1 := zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)
  have hq₂ : q.1 < q.2 := add_lt_add_left hbd 1
  change persistenceDecoratedPointMultiplicity (persistencePadAtZero (decoratedBarModule k bars)) q b d = _
  rw [show persistenceDecoratedPointMultiplicity (persistencePadAtZero (decoratedBarModule k bars)) q b d =
      persistenceDecoratedPointMultiplicity (decoratedBarModule k (fun i => (bars i).delay 1)) q b d from by
        simp only [persistenceDecoratedPointMultiplicity, rectangleCount_padAtZero_decoratedBarModule]]
  rw [persistenceDecoratedPointMultiplicity_decoratedBarModule k _ (isQTame_decoratedBarModule_delay_one k bars hV)
    hq₁ hq₂ b d]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => by
    simp only [q, DecoratedPersistenceBar.delay, PersistenceBar.delay, add_left_inj, ENNReal.coe_add,
      ENNReal.add_left_inj ENNReal.coe_ne_top, DecoratedPersistenceBar.birthSide,
      DecoratedPersistenceBar.deathSide]
    rfl))

/-- The finite decorated diagram recovers each endpoint-and-decoration fiber of
a q-tame interval sum, including the fibers with birth zero. -/
theorem persistenceFiniteDecoratedPointMultiplicity_decoratedBarModule
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) {p : ℝ≥0 × ℝ≥0} (hbd : p.1 < p.2)
    (b d : PersistenceEndpointSide) :
    persistenceFiniteDecoratedPointMultiplicity (decoratedBarModule k bars) p b d =
      Nat.card {i // ((bars i).birth = p.1 ∧ (bars i).death = (p.2 : ℝ≥0∞)) ∧
        (bars i).birthSide = b ∧ (bars i).deathSide = d} :=
  persistenceDecoratedPointMultiplicity_padAtZero_decoratedBarModule k bars hV hbd b d

end MetricReconstruction
