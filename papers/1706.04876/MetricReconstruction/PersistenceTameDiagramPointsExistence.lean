module

public import MetricReconstruction.PersistenceTameDiagramPoints

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Detecting finite diagram points by rectangle counts

Repeated bisection gives a decreasing sequence of positive-count rectangles.
A point in their closed intersection has positive multiplicity.
-/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace MetricReconstruction
namespace PersistenceDiagramRectangle

/-- The closed rectangle with the same endpoints. -/
def closedRectangle (R : PersistenceDiagramRectangle) : Set (ℝ≥0 × ℝ≥0) :=
  Set.Icc R.left R.right ×ˢ Set.Icc R.bottom R.top

private def NestedIn (S R : PersistenceDiagramRectangle) : Prop :=
  R.left ≤ S.left ∧ S.right ≤ R.right ∧ R.bottom ≤ S.bottom ∧ S.top ≤ R.top

private theorem NestedIn.trans {R S T : PersistenceDiagramRectangle}
    (h₁ : R.NestedIn S) (h₂ : S.NestedIn T) : R.NestedIn T :=
  ⟨h₂.1.trans h₁.1, h₁.2.1.trans h₂.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₁.2.2.2.trans h₂.2.2.2⟩

private theorem NestedIn.closedRectangle_subset {R S : PersistenceDiagramRectangle}
    (h : R.NestedIn S) : R.closedRectangle ⊆ S.closedRectangle :=
  fun _ ⟨⟨hal, har⟩, hbl, hbr⟩ =>
    ⟨⟨h.1.trans hal, har.trans h.2.1⟩, h.2.2.1.trans hbl, hbr.trans h.2.2.2⟩

private def width (R : PersistenceDiagramRectangle) : ℝ := (R.right : ℝ) - R.left

private def height (R : PersistenceDiagramRectangle) : ℝ := (R.top : ℝ) - R.bottom

private def size (R : PersistenceDiagramRectangle) : ℝ := R.width + R.height

private theorem width_nonneg (R : PersistenceDiagramRectangle) : 0 ≤ R.width :=
  sub_nonneg.mpr (NNReal.coe_le_coe.mpr R.left_le_right)

private theorem height_nonneg (R : PersistenceDiagramRectangle) : 0 ≤ R.height :=
  sub_nonneg.mpr (NNReal.coe_le_coe.mpr R.bottom_le_top)

variable {k : Type*} [Field k] {V : ℝ≥0 ⥤ ModuleCat k}

private theorem exists_bisectBirth (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hR : 0 < R.count V) :
    ∃ S : PersistenceDiagramRectangle,
      S.NestedIn R ∧ 0 < S.count V ∧ S.width = R.width / 2 ∧ S.height = R.height := by
  let t : ℝ≥0 := (R.left + R.right) / 2
  have h₁ : R.left ≤ t := by
    exact (le_div_iff₀ (by norm_num)).mpr (by
      rw [mul_two]
      exact add_le_add le_rfl R.left_le_right)
  have h₂ : t ≤ R.right := by
    exact (div_le_iff₀ (by norm_num)).mpr (by
      rw [mul_two]
      exact add_le_add R.left_le_right le_rfl)
  have hcount := R.count_splitBirth hV h₁ h₂
  by_cases hl : 0 < (R.splitBirthLower t h₁ h₂).count V
  · refine ⟨R.splitBirthLower t h₁ h₂, ⟨le_rfl, h₂, le_rfl, le_rfl⟩, hl, ?_, rfl⟩
    simp [width, splitBirthLower, t]
    ring
  · refine ⟨R.splitBirthUpper t h₂, ⟨h₁, le_rfl, le_rfl, le_rfl⟩, by omega, ?_, rfl⟩
    simp [width, splitBirthUpper, t]
    ring

private theorem exists_bisectDeath (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hR : 0 < R.count V) :
    ∃ S : PersistenceDiagramRectangle,
      S.NestedIn R ∧ 0 < S.count V ∧ S.width = R.width ∧ S.height = R.height / 2 := by
  let t : ℝ≥0 := (R.bottom + R.top) / 2
  have h₁ : R.bottom ≤ t := by
    exact (le_div_iff₀ (by norm_num)).mpr (by
      rw [mul_two]
      exact add_le_add le_rfl R.bottom_le_top)
  have h₂ : t ≤ R.top := by
    exact (div_le_iff₀ (by norm_num)).mpr (by
      rw [mul_two]
      exact add_le_add R.bottom_le_top le_rfl)
  have hcount := R.count_splitDeath hV h₁ h₂
  by_cases hl : 0 < (R.splitDeathLower t h₁).count V
  · refine ⟨R.splitDeathLower t h₁, ⟨le_rfl, le_rfl, le_rfl, h₂⟩, hl, rfl, ?_⟩
    simp [height, splitDeathLower, t]
    ring
  · refine ⟨R.splitDeathUpper t h₁ h₂, ⟨le_rfl, le_rfl, h₁, le_rfl⟩, by omega, rfl, ?_⟩
    simp [height, splitDeathUpper, t]
    ring

private theorem exists_bisect (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hR : 0 < R.count V) :
    ∃ S : PersistenceDiagramRectangle, S.NestedIn R ∧ 0 < S.count V ∧ S.size = R.size / 2 := by
  obtain ⟨T, hT₁, hT₂, hTw, hTh⟩ := exists_bisectBirth hV R hR
  obtain ⟨S, hS₁, hS₂, hSw, hSh⟩ := exists_bisectDeath hV T hT₂
  refine ⟨S, hS₁.trans hT₁, hS₂, ?_⟩
  rw [size, size, hSw, hSh, hTw, hTh]
  ring

private theorem exists_contains_of_pos_lt {p : ℝ≥0 × ℝ≥0} (h₁ : 0 < p.1) (h₂ : p.1 < p.2) :
    ∃ R : PersistenceDiagramRectangle, R.Contains p := by
  obtain ⟨b, hb, hb'⟩ := exists_between h₂
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  have ht : p.2 < p.2 + 1 := lt_add_of_pos_right _ (by norm_num)
  exact ⟨⟨0, b, c, p.2 + 1, zero_le, hc, hc'.le.trans ht.le⟩, h₁, hb, hc', ht⟩

private theorem exists_size_lt_nestedIn_of_contains {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : PersistenceDiagramRectangle,
      p ∈ S.closedRectangle → S.size < ε → S.NestedIn R := by
  let ε := min (min ((p.1 : ℝ) - R.left) ((R.right : ℝ) - p.1))
    (min ((p.2 : ℝ) - R.bottom) ((R.top : ℝ) - p.2))
  refine ⟨ε, lt_min (lt_min ?_ ?_) (lt_min ?_ ?_), ?_⟩
  · exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hp.1)
  · exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hp.2.1)
  · exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hp.2.2.1)
  · exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hp.2.2.2)
  intro S hS hε
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hS
  have hw := S.width_nonneg
  have hh := S.height_nonneg
  unfold size width height at hε
  refine ⟨NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_,
    NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_⟩
  · have he : ε ≤ (p.1 : ℝ) - R.left := (min_le_left _ _).trans (min_le_left _ _)
    linarith [NNReal.coe_le_coe.mpr h₂, show 0 ≤ (S.top : ℝ) - S.bottom from hh]
  · have he : ε ≤ (R.right : ℝ) - p.1 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [NNReal.coe_le_coe.mpr h₁, show 0 ≤ (S.top : ℝ) - S.bottom from hh]
  · have he : ε ≤ (p.2 : ℝ) - R.bottom := (min_le_right _ _).trans (min_le_left _ _)
    linarith [NNReal.coe_le_coe.mpr h₄, show 0 ≤ (S.right : ℝ) - S.left from hw]
  · have he : ε ≤ (R.top : ℝ) - p.2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [NNReal.coe_le_coe.mpr h₃, show 0 ≤ (S.right : ℝ) - S.left from hw]

/-- A positive-count rectangle with positive left edge contains a positive-multiplicity
point in its closure. -/
theorem exists_pos_persistencePointMultiplicity_of_count_pos
    (hV : IsQTamePersistenceModule V) (R : PersistenceDiagramRectangle)
    (hleft : 0 < R.left) (hR : 0 < R.count V) :
    ∃ p ∈ R.closedRectangle, 0 < persistencePointMultiplicity V p := by
  classical
  choose next hnest hcount hsize using
    fun S : {S : PersistenceDiagramRectangle // 0 < S.count V} => exists_bisect hV S.1 S.2
  let seq : ℕ → {S : PersistenceDiagramRectangle // 0 < S.count V} :=
    Nat.rec ⟨R, hR⟩ (fun _ S => ⟨next S, hcount S⟩)
  have hseqSize (n : ℕ) : (seq n).1.size = R.size * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change (next (seq n)).size = _
      rw [hsize, ih, pow_succ]
      ring
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (seq n).1.closedRectangle)
    (fun n => (hnest (seq n)).closedRectangle_subset)
    (fun n => ⟨((seq n).1.left, (seq n).1.bottom),
      ⟨⟨le_rfl, (seq n).1.left_le_right⟩, le_rfl, (seq n).1.bottom_le_top⟩⟩)
    (isCompact_Icc.prod isCompact_Icc)
    (fun _ => isClosed_Icc.prod isClosed_Icc)
  have hp₀ : p ∈ R.closedRectangle := Set.mem_iInter.mp hp 0
  refine ⟨p, hp₀, ?_⟩
  obtain ⟨S, hS, hcountS⟩ := exists_count_eq_persistencePointMultiplicity V
    (exists_contains_of_pos_lt (hleft.trans_le hp₀.1.1)
      (hp₀.1.2.trans_lt (R.right_lt_bottom.trans_le hp₀.2.1)))
  obtain ⟨ε, hε, hnear⟩ := exists_size_lt_nestedIn_of_contains hS
  have hs₀ : 0 ≤ R.size := add_nonneg R.width_nonneg R.height_nonneg
  have hs₁ : 0 < R.size + 1 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hs₁) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmall : (seq n).1.size < ε := by
    rw [hseqSize, mul_comm]
    have h := (lt_div_iff₀ hs₁).mp hn
    rw [mul_add, mul_one] at h
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
  obtain ⟨ha, hb, hc, hd⟩ := hnear (seq n).1 (Set.mem_iInter.mp hp n) hsmall
  rw [← hcountS]
  exact (seq n).2.trans_le (count_mono hV ha hb hc hd)

end PersistenceDiagramRectangle
end MetricReconstruction
