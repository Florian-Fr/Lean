module

public import MetricReconstruction.PersistenceEndpointSide
public import MetricReconstruction.PersistenceTameDiagramPointsRecovery

@[expose] public section

/-!
# Decorated endpoint multiplicities of a q-tame persistence module

A cut through a point divides a containing rectangle into four corners.
The least attainable corner counts give the four decorated multiplicities.
-/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace MetricReconstruction

namespace PersistenceDiagramRectangle

variable {k : Type*} [Field k]

/-- Containment of the four sides of one rectangle within another. -/
structure IsSubrectangle (S R : PersistenceDiagramRectangle) : Prop where
  left_le : R.left ≤ S.left
  right_le : S.right ≤ R.right
  bottom_le : R.bottom ≤ S.bottom
  top_le : S.top ≤ R.top

theorem IsSubrectangle.trans {R S T : PersistenceDiagramRectangle}
    (hs : R.IsSubrectangle S) (ht : S.IsSubrectangle T) : R.IsSubrectangle T :=
  ⟨ht.left_le.trans hs.left_le, hs.right_le.trans ht.right_le,
    ht.bottom_le.trans hs.bottom_le, hs.top_le.trans ht.top_le⟩

theorem IsSubrectangle.count_le {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    {R S : PersistenceDiagramRectangle} (h : R.IsSubrectangle S) : R.count V ≤ S.count V :=
  count_mono hV h.left_le h.right_le h.bottom_le h.top_le

theorem IsSubrectangle.closedRectangle_subset {R S : PersistenceDiagramRectangle}
    (h : R.IsSubrectangle S) : R.closedRectangle ⊆ S.closedRectangle :=
  fun _ ⟨⟨h₁, h₂⟩, h₃, h₄⟩ =>
    ⟨⟨h.left_le.trans h₁, h₂.trans h.right_le⟩, h.bottom_le.trans h₃, h₄.trans h.top_le⟩

theorem Contains.mem_closedRectangle {R : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0}
    (hp : R.Contains p) : p ∈ R.closedRectangle :=
  ⟨⟨hp.1.le, hp.2.1.le⟩, hp.2.2.1.le, hp.2.2.2.le⟩

/-- The rectangle on a specified side of a cut through the birth coordinate. -/
def birthPart (R : PersistenceDiagramRectangle) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ R.closedRectangle) (birth : PersistenceEndpointSide) : PersistenceDiagramRectangle :=
  match birth with
  | .before => R.splitBirthLower p.1 hp.1.1 hp.1.2
  | .after => R.splitBirthUpper p.1 hp.1.2

/-- The corner on the requested sides of the cuts through a point in the closed rectangle. -/
def cornerClosed (R : PersistenceDiagramRectangle) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ R.closedRectangle) (birth death : PersistenceEndpointSide) :
    PersistenceDiagramRectangle :=
  match death with
  | .before => (R.birthPart hp birth).splitDeathLower p.2 (by cases birth <;> exact hp.2.1)
  | .after => (R.birthPart hp birth).splitDeathUpper p.2
      (by cases birth <;> exact hp.2.1) (by cases birth <;> exact hp.2.2)

/-- The corner of a neighborhood on the requested sides of the cuts through its interior point. -/
def corner (R : PersistenceDiagramRectangle) {p : ℝ≥0 × ℝ≥0}
    (hp : R.Contains p) (birth death : PersistenceEndpointSide) : PersistenceDiagramRectangle :=
  R.cornerClosed hp.mem_closedRectangle birth death

theorem IsSubrectangle.cornerClosed {R S : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0}
    (h : R.IsSubrectangle S) (hR : p ∈ R.closedRectangle) (hS : p ∈ S.closedRectangle)
    (b d : PersistenceEndpointSide) :
    (R.cornerClosed hR b d).IsSubrectangle (S.cornerClosed hS b d) := by
  cases b <;> cases d
  · exact ⟨h.left_le, le_rfl, h.bottom_le, le_rfl⟩
  · exact ⟨h.left_le, le_rfl, le_rfl, h.top_le⟩
  · exact ⟨le_rfl, h.right_le, h.bottom_le, le_rfl⟩
  · exact ⟨le_rfl, h.right_le, le_rfl, h.top_le⟩

/-- The four corners partition the count, even when a cut is a boundary edge. -/
theorem count_eq_cornerClosed_add {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) {p : ℝ≥0 × ℝ≥0} (hp : p ∈ R.closedRectangle) :
    R.count V =
      ((R.cornerClosed hp .before .before).count V + (R.cornerClosed hp .before .after).count V) +
      ((R.cornerClosed hp .after .before).count V + (R.cornerClosed hp .after .after).count V) := by
  have hb := R.count_splitBirth hV hp.1.1 hp.1.2
  have hl := (R.splitBirthLower p.1 hp.1.1 hp.1.2).count_splitDeath hV hp.2.1 hp.2.2
  have hr := (R.splitBirthUpper p.1 hp.1.2).count_splitDeath hV hp.2.1 hp.2.2
  exact (hb.trans (congrArg₂ (· + ·) hl hr))

end PersistenceDiagramRectangle

open PersistenceDiagramRectangle

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- A decorated point has the least count of its corner over all separated
rectangles containing the point. -/
def persistenceDecoratedPointMultiplicity (p : ℝ≥0 × ℝ≥0)
    (birth death : PersistenceEndpointSide) : ℕ :=
  sInf {n | ∃ (R : PersistenceDiagramRectangle) (hp : R.Contains p),
    (R.corner hp birth death).count V = n}

theorem persistenceDecoratedPointMultiplicity_le_corner_count
    {R : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p)
    (birth death : PersistenceEndpointSide) :
    persistenceDecoratedPointMultiplicity V p birth death ≤ (R.corner hp birth death).count V :=
  Nat.sInf_le ⟨R, hp, rfl⟩

/-- The infimum defining a decorated multiplicity is attained. -/
theorem exists_corner_count_eq_persistenceDecoratedPointMultiplicity {p : ℝ≥0 × ℝ≥0}
    (hp : ∃ R : PersistenceDiagramRectangle, R.Contains p) (birth death : PersistenceEndpointSide) :
    ∃ (R : PersistenceDiagramRectangle) (hR : R.Contains p),
      (R.corner hR birth death).count V = persistenceDecoratedPointMultiplicity V p birth death :=
  Nat.sInf_mem (by
    obtain ⟨R, hR⟩ := hp
    exact ⟨(R.corner hR birth death).count V, R, hR, rfl⟩ :
    {n | ∃ (R : PersistenceDiagramRectangle) (hp : R.Contains p),
      (R.corner hp birth death).count V = n}.Nonempty)

/-- The least corner count can be attained inside any specified neighborhood. -/
theorem exists_nested_corner_count_eq_persistenceDecoratedPointMultiplicity
    (hV : IsQTamePersistenceModule V) {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p) (birth death : PersistenceEndpointSide) :
    ∃ (S : PersistenceDiagramRectangle) (hS : S.Contains p),
      (S.corner hS birth death).count V = persistenceDecoratedPointMultiplicity V p birth death ∧
        S.IsSubrectangle R := by
  obtain ⟨T, hT, hTm⟩ := exists_corner_count_eq_persistenceDecoratedPointMultiplicity V ⟨R, hp⟩ birth death
  obtain ⟨S, hS, ha, hb, hc, hd, ha', hb', hc', hd'⟩ := exists_nested_of_contains hp hT
  have hST : S.IsSubrectangle T := ⟨ha', hb', hc', hd'⟩
  have hle := (hST.cornerClosed hS.mem_closedRectangle hT.mem_closedRectangle birth death).count_le hV
  change (S.corner hS birth death).count V ≤ (T.corner hT birth death).count V at hle
  exact ⟨S, hS, (hle.trans_eq hTm).antisymm
    (persistenceDecoratedPointMultiplicity_le_corner_count V hS birth death), ⟨ha, hb, hc, hd⟩⟩

private theorem corner_count_eq_of_nested (hV : IsQTamePersistenceModule V)
    {R S : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0} {hR : R.Contains p}
    (hS : S.Contains p) (h : S.IsSubrectangle R) (birth death : PersistenceEndpointSide)
    (he : (R.corner hR birth death).count V = persistenceDecoratedPointMultiplicity V p birth death) :
    (S.corner hS birth death).count V = persistenceDecoratedPointMultiplicity V p birth death := by
  have hle := (h.cornerClosed hS.mem_closedRectangle hR.mem_closedRectangle birth death).count_le hV
  change (S.corner hS birth death).count V ≤ (R.corner hR birth death).count V at hle
  exact (hle.trans_eq he).antisymm (persistenceDecoratedPointMultiplicity_le_corner_count V hS birth death)

/-- All four minima can be attained in the same neighborhood inside any given neighborhood. -/
theorem exists_nested_all_corner_counts_eq_persistenceDecoratedPointMultiplicity
    (hV : IsQTamePersistenceModule V) {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p) :
    ∃ (S : PersistenceDiagramRectangle) (hS : S.Contains p), S.IsSubrectangle R ∧
      ∀ birth death : PersistenceEndpointSide,
        (S.corner hS birth death).count V = persistenceDecoratedPointMultiplicity V p birth death := by
  obtain ⟨R₁, h₁, e₁, r₁⟩ :=
    exists_nested_corner_count_eq_persistenceDecoratedPointMultiplicity V hV hp .before .before
  obtain ⟨R₂, h₂, e₂, r₂⟩ :=
    exists_nested_corner_count_eq_persistenceDecoratedPointMultiplicity V hV h₁ .before .after
  obtain ⟨R₃, h₃, e₃, r₃⟩ :=
    exists_nested_corner_count_eq_persistenceDecoratedPointMultiplicity V hV h₂ .after .before
  obtain ⟨R₄, h₄, e₄, r₄⟩ :=
    exists_nested_corner_count_eq_persistenceDecoratedPointMultiplicity V hV h₃ .after .after
  refine ⟨R₄, h₄, r₄.trans (r₃.trans (r₂.trans r₁)), ?_⟩
  intro birth death
  cases birth <;> cases death
  · exact corner_count_eq_of_nested V hV h₄ (r₄.trans (r₃.trans r₂)) .before .before e₁
  · exact corner_count_eq_of_nested V hV h₄ (r₄.trans r₃) .before .after e₂
  · exact corner_count_eq_of_nested V hV h₄ r₄ .after .before e₃
  · exact e₄

/-- The total of the four decorated multiplicities is the undecorated multiplicity. -/
theorem persistencePointMultiplicity_eq_add_decorations (hV : IsQTamePersistenceModule V)
    (p : ℝ≥0 × ℝ≥0) :
    persistencePointMultiplicity V p =
      (persistenceDecoratedPointMultiplicity V p .before .before +
        persistenceDecoratedPointMultiplicity V p .before .after) +
      (persistenceDecoratedPointMultiplicity V p .after .before +
        persistenceDecoratedPointMultiplicity V p .after .after) := by
  by_cases hp : ∃ R : PersistenceDiagramRectangle, R.Contains p
  · obtain ⟨R, hR, hRm⟩ := exists_count_eq_persistencePointMultiplicity V hp
    obtain ⟨S, hS, hnest, hm⟩ :=
      exists_nested_all_corner_counts_eq_persistenceDecoratedPointMultiplicity V hV hR
    have he : S.count V = persistencePointMultiplicity V p :=
      ((hnest.count_le hV).trans_eq hRm).antisymm (persistencePointMultiplicity_le_count V hS)
    rw [← he, S.count_eq_cornerClosed_add hV hS.mem_closedRectangle]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hm .before .before) (hm .before .after))
      (congrArg₂ (· + ·) (hm .after .before) (hm .after .after))
  · have he : {n | ∃ R : PersistenceDiagramRectangle, R.Contains p ∧ R.count V = n} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun n ⟨R, hR, _⟩ => hp ⟨R, hR⟩
    have hd (b d : PersistenceEndpointSide) :
        {n | ∃ (R : PersistenceDiagramRectangle) (hR : R.Contains p),
          (R.corner hR b d).count V = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n ⟨R, hR, _⟩ => hp ⟨R, hR⟩
    simp [persistencePointMultiplicity, he, persistenceDecoratedPointMultiplicity, hd]

end MetricReconstruction
