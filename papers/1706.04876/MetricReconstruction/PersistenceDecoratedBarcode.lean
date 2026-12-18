module

public import MetricReconstruction.RipsOpenBottleneckInterval
public import MetricReconstruction.PersistenceTameDiagram
public import MetricReconstruction.PersistenceEndpointSide

import Mathlib.Basic.ENNReal.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# Interval sums with decorated endpoints

Each interval label carries its own birth and death conventions. The rank
between two scales counts the intervals containing both scales.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

/-- A positive-length interval with independently open or closed endpoints. At an
infinite death the closure flag has no effect on which scales belong to the interval. -/
structure DecoratedPersistenceBar extends PersistenceBar where
  birthClosed : Bool
  deathClosed : Bool

namespace DecoratedPersistenceBar

/-- A closed birth is assigned to the cell before its birth cut. -/
def birthSide (b : DecoratedPersistenceBar) : PersistenceEndpointSide :=
  if b.birthClosed then .before else .after

/-- An open death is assigned to the cell before its death cut. -/
def deathSide (b : DecoratedPersistenceBar) : PersistenceEndpointSide :=
  if b.deathClosed then .after else .before

@[simp] theorem birthSide_eq_before (b : DecoratedPersistenceBar) :
    b.birthSide = .before ↔ b.birthClosed = true := by cases h : b.birthClosed <;> simp [birthSide, h]

@[simp] theorem birthSide_eq_after (b : DecoratedPersistenceBar) :
    b.birthSide = .after ↔ b.birthClosed = false := by cases h : b.birthClosed <;> simp [birthSide, h]

@[simp] theorem deathSide_eq_before (b : DecoratedPersistenceBar) :
    b.deathSide = .before ↔ b.deathClosed = false := by cases h : b.deathClosed <;> simp [deathSide, h]

@[simp] theorem deathSide_eq_after (b : DecoratedPersistenceBar) :
    b.deathSide = .after ↔ b.deathClosed = true := by cases h : b.deathClosed <;> simp [deathSide, h]

/-- Translation preserves the two endpoint decorations. -/
def delay (b : DecoratedPersistenceBar) (δ : ℝ≥0) : DecoratedPersistenceBar :=
  ⟨b.toPersistenceBar.delay δ, b.birthClosed, b.deathClosed⟩

/-- The interval has been born at the specified scale. -/
def BornBy (b : DecoratedPersistenceBar) (s : ℝ≥0) : Prop :=
  b.birth < s ∨ (b.birth = s ∧ b.birthClosed = true)

/-- The interval contains the specified scale at its death end. -/
def DiesAfter (b : DecoratedPersistenceBar) (t : ℝ≥0) : Prop :=
  (t : ℝ≥0∞) < b.death ∨ ((t : ℝ≥0∞) = b.death ∧ b.deathClosed = true)

/-- The interval contains the specified scale. -/
def Alive (b : DecoratedPersistenceBar) (t : ℝ≥0) : Prop := b.BornBy t ∧ b.DiesAfter t

theorem BornBy.birth_le {b : DecoratedPersistenceBar} {s : ℝ≥0} (h : b.BornBy s) : b.birth ≤ s :=
  h.elim LT.lt.le (fun he => he.1.le)

theorem DiesAfter.le_death {b : DecoratedPersistenceBar} {t : ℝ≥0} (h : b.DiesAfter t) :
    (t : ℝ≥0∞) ≤ b.death := h.elim LT.lt.le (fun he => he.1.le)

theorem BornBy.mono {b : DecoratedPersistenceBar} {s t : ℝ≥0} (h : b.BornBy s) (hst : s ≤ t) :
    b.BornBy t := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact h
  · exact Or.inl (h.birth_le.trans_lt hlt)

theorem DiesAfter.anti {b : DecoratedPersistenceBar} {s t : ℝ≥0} (h : b.DiesAfter t) (hst : s ≤ t) :
    b.DiesAfter s := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact h
  · exact Or.inl ((ENNReal.coe_lt_coe.mpr hlt).trans_le h.le_death)

theorem alive_of_between {b : DecoratedPersistenceBar} {s t u : ℝ≥0}
    (hst : s ≤ t) (htu : t ≤ u) (hs : b.Alive s) (hu : b.Alive u) : b.Alive t :=
  ⟨hs.1.mono hst, hu.2.anti htu⟩

theorem bornBy_delay_add_iff (b : DecoratedPersistenceBar) (s δ : ℝ≥0) :
    (b.delay δ).BornBy (s + δ) ↔ b.BornBy s := by
  simp only [BornBy, delay, PersistenceBar.delay, add_lt_add_iff_right, add_left_inj]

theorem diesAfter_delay_add_iff (b : DecoratedPersistenceBar) (t δ : ℝ≥0) :
    (b.delay δ).DiesAfter (t + δ) ↔ b.DiesAfter t := by
  simp only [DiesAfter, delay, PersistenceBar.delay, ENNReal.coe_add,
    ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top, ENNReal.add_left_inj ENNReal.coe_ne_top]

theorem not_bornBy_delay_of_lt (b : DecoratedPersistenceBar) {s δ : ℝ≥0} (h : s < δ) :
    ¬ (b.delay δ).BornBy s :=
  fun hb => h.not_ge ((le_add_of_nonneg_left zero_le).trans hb.birth_le)

end DecoratedPersistenceBar

section IntervalSum

variable (k : Type*) [Field k] {ι : Type*} (bars : ι → DecoratedPersistenceBar)

/-- The labels whose decorated intervals are alive at a scale. -/
abbrev DecoratedBarAliveIndex (t : ℝ≥0) := {i : ι // (bars i).Alive t}

/-- The direct sum of a family of decorated intervals. -/
def decoratedBarModule : ℝ≥0 ⥤ ModuleCat k where
  obj t := ModuleCat.of k (DecoratedBarAliveIndex bars t →₀ k)
  map {s t} _ := ModuleCat.ofHom (barcodeLabelMap k (fun i => (bars i).Alive s) (fun i => (bars i).Alive t))
  map_id t := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i x
    simp [barcodeLabelMap_single, i.property]
  map_comp {s t u} f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i x
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply, barcodeLabelMap_single]
    by_cases hu : (bars i.val).Alive u
    · have ht := DecoratedPersistenceBar.alive_of_between (leOfHom f) (leOfHom g) i.property hu
      simp [hu, ht, barcodeLabelMap_single]
    · by_cases ht : (bars i.val).Alive t <;> simp [hu, ht, barcodeLabelMap_single]

private theorem range_barcodeLabelMap {A B : ι → Prop} :
    (barcodeLabelMap k A B).range = Finsupp.supported k k {i : {j // B j} | A i.val} := by
  apply le_antisymm
  · rw [barcodeLabelMap, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    by_cases h : B i.val
    · rw [dite_eq_left h]
      exact Finsupp.single_mem_supported _ _ i.property
    · rw [dite_eq_right h]
      exact Submodule.zero_mem _
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Finsupp.single ⟨i.val, hi⟩ 1, ?_⟩
    rw [barcodeLabelMap_single, dite_eq_left i.property]

/-- The structure map's range has a basis indexed by intervals crossing both scales. -/
@[no_expose] def decoratedBarModuleRangeEquiv {s t : ℝ≥0} (h : s ≤ t) :
    ((decoratedBarModule k bars).map (homOfLE h)).hom.range ≃ₗ[k]
      ({i : ι // (bars i).BornBy s ∧ (bars i).DiesAfter t} →₀ k) := by
  let A := {i : DecoratedBarAliveIndex bars t // (bars i.val).Alive s}
  let B := {i : ι // (bars i).BornBy s ∧ (bars i).DiesAfter t}
  let e : A ≃ B :=
    { toFun := fun i => ⟨i.val.val, i.property.1, i.val.property.2⟩
      invFun := fun i => ⟨⟨i.val, i.property.1.mono h, i.property.2⟩,
        i.property.1, i.property.2.anti h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (barcodeLabelMap k (fun i => (bars i).Alive s) (fun i => (bars i).Alive t)).range ≃ₗ[k] _
  rw [range_barcodeLabelMap]
  exact (Finsupp.supportedEquivFinsupp (R := k) _).trans (Finsupp.domLCongr e)

/-- The rank of a decorated interval sum counts its crossing labels. -/
theorem persistenceRank_decoratedBarModule {s t : ℝ≥0} (h : s ≤ t) :
    persistenceRank (decoratedBarModule k bars) h =
      Nat.card {i : ι // (bars i).BornBy s ∧ (bars i).DiesAfter t} := by
  unfold persistenceRank
  rw [(decoratedBarModuleRangeEquiv k bars h).finrank_eq, Module.finrank, rank_finsupp_self,
    Cardinal.toNat_lift, Nat.card]

/-- Q-tameness of an interval sum is equivalent to having finitely many labels
crossing each strictly ordered pair of scales. -/
theorem isQTame_decoratedBarModule_iff : IsQTamePersistenceModule (decoratedBarModule k bars) ↔
    ∀ s t : ℝ≥0, s < t → Finite {i : ι // (bars i).BornBy s ∧ (bars i).DiesAfter t} := by
  have h (s t : ℝ≥0) (hst : s < t) :=
    (Module.Finite.equiv_iff (decoratedBarModuleRangeEquiv k bars hst.le)).trans
      Module.finite_finsupp_self_iff
  exact ⟨fun ht s t hst => ((h s t hst).mp (ht hst)).resolve_left (not_subsingleton k),
    fun ht s t hst => (h s t hst).mpr (Or.inr (ht s t hst))⟩

end IntervalSum

end MetricReconstruction
