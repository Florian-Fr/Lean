module

public import MetricReconstruction.PersistenceDecoratedBarcodeMatching

import MetricReconstruction.PersistenceTameGridCount

@[expose] public section

/-!
# Invariance of decorated finite-death diagrams under isomorphism

Transporting a persistence module by a natural isomorphism preserves the
rectangle counts of its padded module and hence the canonical finite labels.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

variable {k : Type*} [Field k] {V W : ℝ≥0 ⥤ ModuleCat k}

/-- The interval represented by a canonical finite decorated label. -/
def persistenceFiniteDecoratedBar (V : ℝ≥0 ⥤ ModuleCat k)
    (a : PersistenceFiniteDecoratedLabel V) : DecoratedPersistenceBar where
  toPersistenceBar := ⟨a.1.point.1, a.1.point.2, ENNReal.coe_lt_coe.mpr a.1.birth_lt_death⟩
  birthClosed := decide (a.1.birthSide = .before)
  deathClosed := decide (a.1.deathSide = .after)

@[simp] theorem persistenceFiniteDecoratedBar_birthSide
    (V : ℝ≥0 ⥤ ModuleCat k) (a : PersistenceFiniteDecoratedLabel V) :
    (persistenceFiniteDecoratedBar V a).birthSide = a.1.birthSide := by
  cases h : a.1.birthSide <;> simp [persistenceFiniteDecoratedBar, DecoratedPersistenceBar.birthSide, h]

@[simp] theorem persistenceFiniteDecoratedBar_deathSide
    (V : ℝ≥0 ⥤ ModuleCat k) (a : PersistenceFiniteDecoratedLabel V) :
    (persistenceFiniteDecoratedBar V a).deathSide = a.1.deathSide := by
  cases h : a.1.deathSide <;> simp [persistenceFiniteDecoratedBar, DecoratedPersistenceBar.deathSide, h]

theorem persistenceFiniteDecoratedBar_bornBy_iff
    (V : ℝ≥0 ⥤ ModuleCat k) (a : PersistenceFiniteDecoratedLabel V) (s : ℝ≥0) :
    (persistenceFiniteDecoratedBar V a).BornBy s ↔
      PersistenceDiagramRectangle.firstBirthCell s a.1.birthSide a.1.point.1 := by
  cases h : a.1.birthSide <;> simp [persistenceFiniteDecoratedBar, DecoratedPersistenceBar.BornBy,
    PersistenceDiagramRectangle.firstBirthCell, h, le_iff_lt_or_eq]

theorem persistenceFiniteDecoratedBar_diesAfter_iff
    (V : ℝ≥0 ⥤ ModuleCat k) (a : PersistenceFiniteDecoratedLabel V) (t : ℝ≥0) :
    (persistenceFiniteDecoratedBar V a).DiesAfter t ↔
      (if a.1.deathSide = .before then t < a.1.point.2 else t ≤ a.1.point.2) := by
  cases h : a.1.deathSide <;> simp [persistenceFiniteDecoratedBar, DecoratedPersistenceBar.DiesAfter,
    h, le_iff_lt_or_eq]

private theorem padded_count_eq_of_iso (e : V ≅ W) (R : PersistenceDiagramRectangle) :
    R.count (persistencePadAtZero V) = R.count (persistencePadAtZero W) := by
  have hr {s t : ℝ≥0} (h : s ≤ t) :
      persistenceRank (persistencePadAtZero V) h = persistenceRank (persistencePadAtZero W) h := by
    by_cases hs : 1 ≤ s
    · simp only [persistenceRank_padAtZero_of_le _ h hs, persistenceRank_eq_of_iso e]
    · simp only [persistenceRank_padAtZero_of_lt _ h (lt_of_not_ge hs)]
  simp only [PersistenceDiagramRectangle.count, persistenceRectangleCount, hr]

private theorem padded_multiplicity_eq_of_iso (e : V ≅ W) :
    persistencePointMultiplicity (persistencePadAtZero V) =
      persistencePointMultiplicity (persistencePadAtZero W) :=
  funext fun _ => by simp only [persistencePointMultiplicity, padded_count_eq_of_iso e]

/-- Naturally isomorphic modules have the same finite endpoint multiplicities. -/
theorem persistenceFinitePointMultiplicity_eq_of_iso (e : V ≅ W) (p : ℝ≥0 × ℝ≥0) :
    persistenceFinitePointMultiplicity V p = persistenceFinitePointMultiplicity W p :=
  congrFun (padded_multiplicity_eq_of_iso e) (p.1 + 1, p.2 + 1)

/-- Naturally isomorphic modules have the same multiplicity for every finite
endpoint pair and decoration. -/
theorem persistenceFiniteDecoratedPointMultiplicity_eq_of_iso (e : V ≅ W)
    (p : ℝ≥0 × ℝ≥0) (b d : PersistenceEndpointSide) :
    persistenceFiniteDecoratedPointMultiplicity V p b d = persistenceFiniteDecoratedPointMultiplicity W p b d := by
  simp only [persistenceFiniteDecoratedPointMultiplicity, persistenceDecoratedPointMultiplicity,
    padded_count_eq_of_iso e]

/-- An isomorphism induces a point-preserving equivalence of the finite-death diagrams. -/
theorem exists_persistenceFiniteDiagramLabel_equiv_of_iso (e : V ≅ W) :
    ∃ f : PersistenceFiniteDiagramLabel V ≃ PersistenceFiniteDiagramLabel W,
      ∀ a, persistenceFiniteDiagramPoint W (f a) = persistenceFiniteDiagramPoint V a := by
  let ep : {p | 0 < persistencePointMultiplicity (persistencePadAtZero V) p} ≃
      {p | 0 < persistencePointMultiplicity (persistencePadAtZero W) p} :=
    Equiv.subtypeEquivRight fun p => by rw [padded_multiplicity_eq_of_iso e]
  let f : PersistenceFiniteDiagramLabel V ≃ PersistenceFiniteDiagramLabel W :=
    Equiv.sigmaCongr ep fun p => finCongr (congrFun (padded_multiplicity_eq_of_iso e) p.val)
  exact ⟨f, fun _ => rfl⟩

/-- An isomorphism induces an equivalence of finite decorated labels preserving
the endpoint pair and its two decorations. -/
theorem exists_persistenceFiniteDecoratedLabel_equiv_of_iso (e : V ≅ W) :
    ∃ f : PersistenceFiniteDecoratedLabel V ≃ PersistenceFiniteDecoratedLabel W,
      ∀ a, (f a).1 = a.1 := by
  let f : PersistenceFiniteDecoratedLabel V ≃ PersistenceFiniteDecoratedLabel W :=
    Equiv.sigmaCongrRight fun p =>
      finCongr (persistenceFiniteDecoratedPointMultiplicity_eq_of_iso e p.point p.birthSide p.deathSide)
  exact ⟨f, fun _ => rfl⟩

variable (k) {ι : Type*} (bars : ι → DecoratedPersistenceBar)

/-- Every decorated interval-sum representation of a module recovers the
module's canonical finite decorated labels, including those born at zero. -/
theorem exists_persistenceFiniteDecoratedLabel_equiv_of_iso_decoratedBarModule
    {U : ℝ≥0 ⥤ ModuleCat k} (e : U ≅ decoratedBarModule k bars)
    (hV : IsQTamePersistenceModule (decoratedBarModule k bars)) :
    ∃ f : PersistenceFiniteDecoratedLabel U ≃ {i : ι // (bars i).death ≠ ⊤},
      ∀ a, ((bars (f a).val).birth = a.1.point.1 ∧ (bars (f a).val).death = (a.1.point.2 : ℝ≥0∞)) ∧
        (bars (f a).val).birthSide = a.1.birthSide ∧ (bars (f a).val).deathSide = a.1.deathSide := by
  obtain ⟨f, hf⟩ := exists_persistenceFiniteDecoratedLabel_equiv_of_iso e
  obtain ⟨g, hg⟩ := exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule k bars hV
  exact ⟨f.trans g, fun a => hf a ▸ hg (f a)⟩

end MetricReconstruction
