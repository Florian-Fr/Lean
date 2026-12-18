module

public import MetricReconstruction.PersistenceTameFiniteDiagram
public import MetricReconstruction.PersistenceTameEssentialMatching
public import MetricReconstruction.PersistenceTameMatchingLimit

import Mathlib.Basic.ENNReal.Operations

@[expose] public section

/-!
# Finite and essential parts of the undecorated diagram

A q-tame diagram has finite-death points, including those born at zero, and
essential points. At any finite cost bound these two parts match independently.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k]

/-- The undecorated diagram labels of a q-tame module. -/
abbrev PersistenceDiagramLabel (V : ℝ≥0 ⥤ ModuleCat k) :=
  PersistenceFiniteDiagramLabel V ⊕ PersistenceEssentialLabel V

/-- Finite and essential bars of a q-tame persistence module on the nonnegative line. -/
def persistenceDiagramBar (V : ℝ≥0 ⥤ ModuleCat k) : PersistenceDiagramLabel V → PersistenceBar :=
  Sum.elim (persistenceFiniteDiagramBar V) (persistenceEssentialBar V)

private theorem persistenceFiniteDiagramBar_death_ne_top {V : ℝ≥0 ⥤ ModuleCat k}
    (a : PersistenceFiniteDiagramLabel V) : (persistenceFiniteDiagramBar V a).death ≠ ⊤ := by
  simp

/-- The full undecorated diagram is locally finite in bounded windows away from the
diagonal and below every bounded birth cutoff on the essential line. -/
theorem persistenceDiagramBar_locallyFinite {V : ℝ≥0 ⥤ ModuleCat k}
    (hV : IsQTamePersistenceModule V) : PersistenceFamilyLocallyFinite (persistenceDiagramBar V) := by
  constructor
  · intro b d η hη
    apply ((persistenceFiniteDiagramBar_locallyFinite V hV).finiteWindow b d η hη).image
      (Sum.inl : PersistenceFiniteDiagramLabel V → PersistenceDiagramLabel V) |>.subset
    rintro (a | a) ha
    · exact ⟨a, ha, rfl⟩
    · exact False.elim (by simpa [persistenceDiagramBar, persistenceEssentialBar] using ha.2.1)
  · intro b
    apply ((persistenceFamilyLocallyFinite_essential hV).finiteEssential b).image
      (Sum.inr : PersistenceEssentialLabel V → PersistenceDiagramLabel V) |>.subset
    rintro (a | a) ha
    · exact (persistenceFiniteDiagramBar_death_ne_top a ha.2).elim
    · exact ⟨a, ha, rfl⟩

private def matchingSumRelation {A B C D : Type*} (r : A → C → Prop) (s : B → D → Prop) :
    A ⊕ B → C ⊕ D → Prop
  | .inl a, .inl c => r a c
  | .inr b, .inr d => s b d
  | _, _ => False

/-- Two partial matchings at the same cost give a partial matching of the two unions
of indexed bar families. -/
@[no_expose] def PersistencePartialMatching.sumElim {A B C D : Type*}
    {a : A → PersistenceBar} {b : B → PersistenceBar}
    {c : C → PersistenceBar} {d : D → PersistenceBar} {δ : ℝ≥0}
    (ma : PersistencePartialMatching a c δ) (mb : PersistencePartialMatching b d δ) :
    PersistencePartialMatching (Sum.elim a b) (Sum.elim c d) δ where
  pairs := matchingSumRelation ma.pairs mb.pairs
  leftUnique := by
    rintro (a | b) (a' | b') (c | d) h h'
    all_goals first | exact (False.elim h) | exact (False.elim h') |
      exact congrArg Sum.inl (ma.leftUnique h h') | exact congrArg Sum.inr (mb.leftUnique h h')
  rightUnique := by
    rintro (a | b) (c | d) (c' | d') h h'
    all_goals first | exact (False.elim h) | exact (False.elim h') |
      exact congrArg Sum.inl (ma.rightUnique h h') | exact congrArg Sum.inr (mb.rightUnique h h')
  birthBounds := by
    rintro (a | b) (c | d) h
    all_goals first | exact (False.elim h) | exact ma.birthBounds h | exact mb.birthBounds h
  deathBounds := by
    rintro (a | b) (c | d) h
    all_goals first | exact (False.elim h) | exact ma.deathBounds h | exact mb.deathBounds h
  leftDiagonal := by
    rintro (a | b) h
    · exact ma.leftDiagonal a fun ⟨c, hc⟩ => h ⟨Sum.inl c, hc⟩
    · exact mb.leftDiagonal b fun ⟨d, hd⟩ => h ⟨Sum.inr d, hd⟩
  rightDiagonal := by
    rintro (c | d) h
    · exact ma.rightDiagonal c fun ⟨a, ha⟩ => h ⟨Sum.inl a, ha⟩
    · exact mb.rightDiagonal d fun ⟨b, hb⟩ => h ⟨Sum.inr b, hb⟩

variable {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}

private theorem no_finite_essential_pair
    (m : PersistencePartialMatching (persistenceDiagramBar V) (persistenceDiagramBar W) δ)
    (a : PersistenceFiniteDiagramLabel V) (b : PersistenceEssentialLabel W) :
    ¬m.pairs (Sum.inl a) (Sum.inr b) := by
  intro h
  have hn := (m.deathBounds h).2
  change ⊤ ≤ (persistenceFiniteDiagramBar V a).death + (δ : ℝ≥0∞) at hn
  exact (ENNReal.add_eq_top.mp (top_le_iff.mp hn)).elim
    (persistenceFiniteDiagramBar_death_ne_top a) ENNReal.coe_ne_top

private theorem no_essential_finite_pair
    (m : PersistencePartialMatching (persistenceDiagramBar V) (persistenceDiagramBar W) δ)
    (a : PersistenceEssentialLabel V) (b : PersistenceFiniteDiagramLabel W) :
    ¬m.pairs (Sum.inr a) (Sum.inl b) :=
  no_finite_essential_pair m.symm b a

/-- A finite-cost matching of full diagrams restricts to the finite-death parts. -/
@[no_expose] def PersistencePartialMatching.finitePart
    (m : PersistencePartialMatching (persistenceDiagramBar V) (persistenceDiagramBar W) δ) :
    PersistencePartialMatching (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W) δ where
  pairs := fun a b => m.pairs (Sum.inl a) (Sum.inl b)
  leftUnique := fun h h' => Sum.inl.inj (m.leftUnique h h')
  rightUnique := fun h h' => Sum.inl.inj (m.rightUnique h h')
  birthBounds := m.birthBounds
  deathBounds := m.deathBounds
  leftDiagonal := fun a ha => m.leftDiagonal (Sum.inl a) fun ⟨b, hb⟩ =>
    match b with
    | .inl b => ha ⟨b, hb⟩
    | .inr b => no_finite_essential_pair m a b hb
  rightDiagonal := fun b hb => m.rightDiagonal (Sum.inl b) fun ⟨a, ha⟩ =>
    match a with
    | .inl a => hb ⟨a, ha⟩
    | .inr a => no_essential_finite_pair m a b ha

/-- A finite-cost matching of full diagrams restricts to the essential parts. -/
@[no_expose] def PersistencePartialMatching.essentialPart
    (m : PersistencePartialMatching (persistenceDiagramBar V) (persistenceDiagramBar W) δ) :
    PersistencePartialMatching (persistenceEssentialBar V) (persistenceEssentialBar W) δ where
  pairs := fun a b => m.pairs (Sum.inr a) (Sum.inr b)
  leftUnique := fun h h' => Sum.inr.inj (m.leftUnique h h')
  rightUnique := fun h h' => Sum.inr.inj (m.rightUnique h h')
  birthBounds := m.birthBounds
  deathBounds := m.deathBounds
  leftDiagonal := fun a ha => m.leftDiagonal (Sum.inr a) fun ⟨b, hb⟩ =>
    match b with
    | .inl b => no_essential_finite_pair m a b hb
    | .inr b => ha ⟨b, hb⟩
  rightDiagonal := fun b hb => m.rightDiagonal (Sum.inr b) fun ⟨a, ha⟩ =>
    match a with
    | .inl a => no_finite_essential_pair m a b ha
    | .inr a => hb ⟨a, ha⟩

/-- The full diagram bottleneck distance is the maximum of the finite and essential
bottleneck distances. -/
theorem persistenceDiagramBottleneckDistance_eq_max
    (hV : IsQTamePersistenceModule V) (hW : IsQTamePersistenceModule W) :
    persistenceBottleneckDistance (persistenceDiagramBar V) (persistenceDiagramBar W) =
      max (persistenceBottleneckDistance (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W))
        (persistenceBottleneckDistance (persistenceEssentialBar V) (persistenceEssentialBar W)) := by
  apply le_antisymm
  · let d := max (persistenceBottleneckDistance (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W))
        (persistenceBottleneckDistance (persistenceEssentialBar V) (persistenceEssentialBar W))
    change _ ≤ d
    by_cases hd : d = ⊤
    · exact hd ▸ le_top
    · have hdf : persistenceBottleneckDistance (persistenceFiniteDiagramBar V) (persistenceFiniteDiagramBar W) ≤
          (d.toNNReal : ℝ≥0∞) := (le_max_left _ _).trans (ENNReal.coe_toNNReal hd).symm.le
      have hde : persistenceBottleneckDistance (persistenceEssentialBar V) (persistenceEssentialBar W) ≤
          (d.toNNReal : ℝ≥0∞) := (le_max_right _ _).trans (ENNReal.coe_toNNReal hd).symm.le
      obtain ⟨mf⟩ := (nonempty_persistencePartialMatching_iff_bottleneckDistance_le
        (persistenceFiniteDiagramBar_locallyFinite V hV) (persistenceFiniteDiagramBar_locallyFinite W hW)).2 hdf
      obtain ⟨me⟩ := (nonempty_persistencePartialMatching_iff_bottleneckDistance_le
        (persistenceFamilyLocallyFinite_essential hV) (persistenceFamilyLocallyFinite_essential hW)).2 hde
      exact (persistenceBottleneckDistance_le_of_matching (mf.sumElim me)).trans
        (ENNReal.coe_toNNReal hd).le
  · apply le_iInf
    intro δ'
    apply le_iInf
    rintro ⟨m⟩
    exact max_le (persistenceBottleneckDistance_le_of_matching m.finitePart)
      (persistenceBottleneckDistance_le_of_matching m.essentialPart)

end MetricReconstruction
