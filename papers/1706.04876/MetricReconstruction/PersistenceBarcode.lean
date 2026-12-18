module

public import MetricReconstruction.PersistenceRank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.ENNReal.Real

import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

/-!
# Persistence modules defined by barcodes

A barcode is a labeled family of half-open intervals, allowing an infinite
right endpoint. Its interval sum has a basis of the bars alive at each scale.
A structure map preserves every basis label that remains alive and sends
the others to zero.
-/

noncomputable section

open CategoryTheory Finsupp
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

/-- A nonempty half-open persistence bar. An infinite death gives an essential bar. -/
structure PersistenceBar where
  birth : ℝ≥0
  death : ℝ≥0∞
  birth_lt_death : (birth : ℝ≥0∞) < death

/-- A bar is alive after its birth and strictly before its death. -/
def PersistenceBar.Alive (b : PersistenceBar) (t : ℝ≥0) : Prop :=
  b.birth ≤ t ∧ (t : ℝ≥0∞) < b.death

theorem PersistenceBar.alive_of_between {b : PersistenceBar} {s t u : ℝ≥0}
    (hst : s ≤ t) (htu : t ≤ u) (hs : b.Alive s) (hu : b.Alive u) :
    b.Alive t :=
  ⟨hs.1.trans hst, (ENNReal.coe_le_coe.mpr htu).trans_lt hu.2⟩

/-- The interval labels alive at scale `t`. -/
abbrev BarAliveIndex {ι : Type*} (bars : ι → PersistenceBar) (t : ℝ≥0) :=
  {i : ι // (bars i).Alive t}

section Module

variable (k : Type*) [Field k] {ι : Type*} (bars : ι → PersistenceBar)

/-- Transition map of a barcode, dropping labels that have died at the target scale. -/
def barTransition (s t : ℝ≥0) :
    (BarAliveIndex bars s →₀ k) →ₗ[k] (BarAliveIndex bars t →₀ k) :=
  Finsupp.linearCombination k fun i =>
    if h : (bars i.val).Alive t then Finsupp.single ⟨i.val, h⟩ 1 else 0

theorem barTransition_single (s t : ℝ≥0) (i : BarAliveIndex bars s) (x : k) :
    barTransition k bars s t (Finsupp.single i x) =
      if h : (bars i.val).Alive t then Finsupp.single ⟨i.val, h⟩ x else 0 := by
  rw [barTransition, Finsupp.linearCombination_single]
  split <;> simp_all

@[simp] theorem barTransition_same (t : ℝ≥0) :
    barTransition k bars t t = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i x
  simp [barTransition_single, i.property]

theorem barTransition_comp {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) :
    (barTransition k bars t u).comp (barTransition k bars s t) = barTransition k bars s u := by
  apply Finsupp.lhom_ext
  intro i x
  simp only [LinearMap.comp_apply, barTransition_single]
  by_cases hu : (bars i.val).Alive u
  · have ht := PersistenceBar.alive_of_between hst htu i.property hu
    simp [ht, hu, barTransition_single]
  · by_cases ht : (bars i.val).Alive t
    · simp [ht, hu, barTransition_single]
    · simp [ht, hu]

/-- The persistence module that is the interval sum of a family of bars. -/
def barModule : ℝ≥0 ⥤ ModuleCat k where
  obj t := ModuleCat.of k (BarAliveIndex bars t →₀ k)
  map {s t} _ := ModuleCat.ofHom (barTransition k bars s t)
  map_id t := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id, barTransition_same]
  map_comp {s t u} f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp]
    exact (barTransition_comp k bars (leOfHom f) (leOfHom g)).symm

instance barModule_obj_finite [Finite ι] (t : ℝ≥0) :
    Module.Finite k ((barModule k bars).obj t) := by
  change Module.Finite k (BarAliveIndex bars t →₀ k)
  let := Fintype.ofFinite (BarAliveIndex bars t)
  infer_instance

theorem barModule_map_single {s t : ℝ≥0} (hst : s ≤ t) (i : BarAliveIndex bars s) (x : k) :
    ((barModule k bars).map (homOfLE hst)).hom (Finsupp.single i x) =
      if h : (bars i.val).Alive t then Finsupp.single ⟨i.val, h⟩ x else 0 :=
  barTransition_single k bars s t i x

private theorem range_barTransition (s t : ℝ≥0) :
    LinearMap.range (barTransition k bars s t) =
      Finsupp.supported k k {i : BarAliveIndex bars t | (bars i.val).Alive s} := by
  apply le_antisymm
  · rw [barTransition, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    by_cases h : (bars i.val).Alive t
    · rw [dite_eq_left h]
      exact Finsupp.single_mem_supported _ _ i.2
    · rw [dite_eq_right h]
      exact Submodule.zero_mem _
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Finsupp.single ⟨i.val, hi⟩ 1, ?_⟩
    rw [barTransition_single, dite_eq_left i.property]

/-- The rank invariant of a barcode counts the labels present at both endpoints, equivalently
those whose interval contains both endpoints. -/
theorem persistenceRank_barModule [Finite ι] {s t : ℝ≥0} (h : s ≤ t) :
    persistenceRank (barModule k bars) h =
      Nat.card {i : ι // (bars i).birth ≤ s ∧ (t : ℝ≥0∞) < (bars i).death} := by
  change Module.finrank k (LinearMap.range (barTransition k bars s t)) = _
  rw [range_barTransition, (Finsupp.supportedEquivFinsupp (R := k) _).finrank_eq]
  let A := {i : BarAliveIndex bars t // (bars i.val).Alive s}
  let B := {i : ι // (bars i).birth ≤ s ∧ (t : ℝ≥0∞) < (bars i).death}
  let e : A ≃ B :=
    { toFun := fun i => ⟨i.val.val, i.property.1, i.val.property.2⟩
      invFun := fun i => ⟨⟨i.val, i.property.1.trans h, i.property.2⟩,
        i.property.1, (ENNReal.coe_le_coe.mpr h).trans_lt i.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite A
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

end Module

/-- Two families of interval labels with the same active sets have the same module
after pulling back to the common scale order. -/
def barModuleIso_of_alive_iff {P : Type*} [Preorder P] {ι : Type*}
    (k : Type*) [Field k] (F G : P ⥤ ℝ≥0) (bars bars' : ι → PersistenceBar)
    (h : ∀ p j, (bars j).Alive (F.obj p) ↔ (bars' j).Alive (G.obj p)) :
    F ⋙ barModule k bars ≅ G ⋙ barModule k bars' := by
  let e (p : P) : BarAliveIndex bars (F.obj p) ≃ BarAliveIndex bars' (G.obj p) :=
    Equiv.subtypeEquivRight (h p)
  refine NatIso.ofComponents (fun p => (Finsupp.domLCongr (R := k) (M := k) (e p)).toModuleIso) ?_
  intro p q f
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro j z
  change Finsupp.domLCongr (R := k) (M := k) (e q)
      (barTransition k bars (F.obj p) (F.obj q) (Finsupp.single j z)) =
    barTransition k bars' (G.obj p) (G.obj q)
      (Finsupp.domLCongr (R := k) (M := k) (e p) (Finsupp.single j z))
  rw [Finsupp.domLCongr_single, barTransition_single, barTransition_single]
  by_cases hj : (bars j.val).Alive (F.obj q)
  · have hj' : (bars' (e p j).val).Alive (G.obj q) := (h q j.val).mp hj
    rw [dite_eq_left hj, dite_eq_left hj', Finsupp.domLCongr_single]
    rfl
  · have hj' : ¬ (bars' (e p j).val).Alive (G.obj q) := fun h' => hj ((h q j.val).mpr h')
    rw [dite_eq_right hj, dite_eq_right hj', map_zero]

end MetricReconstruction
