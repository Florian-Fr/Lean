module

public import MetricReconstruction.PersistenceBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving

import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

/-!
# Interval sums with open births and closed deaths

Right-closed intervals represent the finite open Rips filtration. Their endpoint
families may also be interpreted as left-closed intervals. The two interval sums
interleave at every positive shift.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

/-- A label is present strictly after its birth and through its death scale. -/
def PersistenceBar.RightClosedAlive (b : PersistenceBar) (t : ℝ≥0) : Prop :=
  b.birth < t ∧ (t : ℝ≥0∞) ≤ b.death

/-- The interval labels alive with the open-birth and closed-death convention. -/
abbrev RightClosedBarAliveIndex {ι : Type*} (bars : ι → PersistenceBar) (t : ℝ≥0) :=
  {i : ι // (bars i).RightClosedAlive t}

/-- Relabel unchanged basis elements present in a target label set and kill all others. -/
def barcodeLabelMap {ι : Type*} (k : Type*) [Field k] (A B : ι → Prop) :
    ({a // A a} →₀ k) →ₗ[k] ({b // B b} →₀ k) :=
  Finsupp.linearCombination k fun a =>
    if h : B a.val then Finsupp.single ⟨a.val, h⟩ 1 else 0

/-- The label map preserves a basis vector exactly when its label is present. -/
theorem barcodeLabelMap_single {ι : Type*} {k : Type*} [Field k] {A B : ι → Prop}
    (a : {a // A a}) (z : k) :
    barcodeLabelMap k A B (Finsupp.single a z) =
      if h : B a.val then Finsupp.single ⟨a.val, h⟩ z else 0 := by
  rw [barcodeLabelMap, Finsupp.linearCombination_single]
  split <;> simp_all

private theorem barcodeLabelMap_comp {ι : Type*} {k : Type*} [Field k] {A B D : ι → Prop}
    (h : ∀ a, A a → D a → B a) :
    (barcodeLabelMap k B D).comp (barcodeLabelMap k A B) = barcodeLabelMap k A D := by
  apply Finsupp.lhom_ext
  intro a z
  simp only [LinearMap.comp_apply, barcodeLabelMap_single]
  by_cases hd : D a.val
  · have hb := h a a.property hd
    simp [hb, hd, barcodeLabelMap_single]
  · by_cases hb : B a.val
    · simp [hb, hd, barcodeLabelMap_single]
    · simp [hb, hd]

/-- The interval sum with open births and closed deaths, using the same endpoint data
as `barModule`. -/
def rightClosedBarModule (k : Type*) [Field k] {ι : Type*} (bars : ι → PersistenceBar) :
    ℝ≥0 ⥤ ModuleCat k where
  obj t := ModuleCat.of k (RightClosedBarAliveIndex bars t →₀ k)
  map {s t} _ := ModuleCat.ofHom (barcodeLabelMap k
    (fun a => (bars a).RightClosedAlive s) (fun a => (bars a).RightClosedAlive t))
  map_id t := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro a z
    simp [barcodeLabelMap_single, a.property]
  map_comp {s t u} f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp]
    have h (a : ι) (ha : (bars a).RightClosedAlive s) (hb : (bars a).RightClosedAlive u) :
        (bars a).RightClosedAlive t :=
      ⟨ha.1.trans_le (leOfHom f), (ENNReal.coe_le_coe.mpr (leOfHom g)).trans hb.2⟩
    exact (barcodeLabelMap_comp h).symm

/-- Matching active label sets induce an isomorphism between the pulled-back
interval sums with opposite endpoint conventions. -/
def barModuleIso_rightClosedBarModule_of_alive_iff {P : Type*} [Category P] {ι : Type*}
    (k : Type*) [Field k] (F G : P ⥤ ℝ≥0) (bars : ι → PersistenceBar)
    (h : ∀ t j, (bars j).Alive (F.obj t) ↔ (bars j).RightClosedAlive (G.obj t)) :
    F ⋙ barModule k bars ≅ G ⋙ rightClosedBarModule k bars := by
  let e (t : P) : BarAliveIndex bars (F.obj t) ≃ RightClosedBarAliveIndex bars (G.obj t) :=
    Equiv.subtypeEquivRight (h t)
  refine NatIso.ofComponents (fun t => (Finsupp.domLCongr (R := k) (M := k) (e t)).toModuleIso) ?_
  intro s t f
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro a z
  change Finsupp.domLCongr (R := k) (M := k) (e t)
      (barTransition k bars (F.obj s) (F.obj t) (Finsupp.single a z)) =
    barcodeLabelMap k _ _ (Finsupp.domLCongr (R := k) (M := k) (e s) (Finsupp.single a z))
  rw [Finsupp.domLCongr_single, barTransition_single, barcodeLabelMap_single]
  by_cases ha : (bars a.val).Alive (F.obj t)
  · have ht : (bars (e s a).val).RightClosedAlive (G.obj t) := (h t a.val).1 ha
    rw [dite_eq_left ha, dite_eq_left ht, Finsupp.domLCongr_single]
    rfl
  · have ht : ¬ (bars (e s a).val).RightClosedAlive (G.obj t) := fun h' => ha ((h t a.val).2 h')
    rw [dite_eq_right ha, dite_eq_right ht, map_zero]

/-- An identification of the surviving labels at every scale induces an isomorphism
from a pullback of a left-closed interval sum to a right-closed interval sum. -/
def barModuleIso_rightClosedBarModule {ι : Type*} (k : Type*) [Field k]
    (F : ℝ≥0 ⥤ ℝ≥0) (bars : ι → PersistenceBar)
    (h : ∀ t j, (bars j).Alive (F.obj t) ↔ (bars j).RightClosedAlive t) :
    F ⋙ barModule k bars ≅ rightClosedBarModule k bars :=
  barModuleIso_rightClosedBarModule_of_alive_iff k F (𝟭 ℝ≥0) bars h ≪≫ Functor.leftUnitor _

open PaperLib.CategoryTheory in
/-- The two endpoint conventions interleave at every positive shift. -/
theorem barModule_rightClosedBarModule_interleaving {ι : Type*} (k : Type*) [Field k]
    (bars : ι → PersistenceBar) {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (Interleaving (barModule k bars) (rightClosedBarModule k bars) hδ.le) := by
  refine ⟨{
    φ := fun _ => ModuleCat.ofHom (barcodeLabelMap k _ _)
    ψ := fun _ => ModuleCat.ofHom (barcodeLabelMap k _ _)
    naturality_φ := ?_
    naturality_ψ := ?_
    φ_ψ := ?_
    ψ_φ := ?_ }⟩
  · intro s t h
    have hst : s + δ ≤ t + δ := add_le_add_left h _
    apply ModuleCat.hom_ext
    change (barcodeLabelMap k _ _).comp (barcodeLabelMap k _ _) = (barcodeLabelMap k _ _).comp (barcodeLabelMap k _ _)
    rw [barcodeLabelMap_comp (fun a (hs : (bars a).Alive s) (ht : (bars a).RightClosedAlive (t + δ)) =>
        show (bars a).Alive t from
          ⟨hs.1.trans h, (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hδ)).trans_le ht.2⟩),
      barcodeLabelMap_comp (fun a (hs : (bars a).Alive s) (ht : (bars a).RightClosedAlive (t + δ)) =>
        show (bars a).RightClosedAlive (s + δ) from
          ⟨hs.1.trans_lt (lt_add_of_pos_right _ hδ), (ENNReal.coe_le_coe.mpr hst).trans ht.2⟩)]
  · intro s t h
    have hst : s + δ ≤ t + δ := add_le_add_left h _
    apply ModuleCat.hom_ext
    change (barcodeLabelMap k _ _).comp (barcodeLabelMap k _ _) = (barcodeLabelMap k _ _).comp (barcodeLabelMap k _ _)
    rw [barcodeLabelMap_comp (fun a (hs : (bars a).RightClosedAlive s) (ht : (bars a).Alive (t + δ)) =>
        show (bars a).RightClosedAlive t from
          ⟨hs.1.trans_le h, (ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hδ.le)).trans ht.2.le⟩),
      barcodeLabelMap_comp (fun a (hs : (bars a).RightClosedAlive s) (ht : (bars a).Alive (t + δ)) =>
        show (bars a).Alive (s + δ) from
          ⟨hs.1.le.trans (le_add_of_nonneg_right hδ.le), (ENNReal.coe_le_coe.mpr hst).trans_lt ht.2⟩)]
  · intro t
    apply ModuleCat.hom_ext
    change (barcodeLabelMap k _ _).comp (barcodeLabelMap k _ _) = barcodeLabelMap k _ _
    exact barcodeLabelMap_comp fun a (hs : (bars a).Alive t) (ht : (bars a).Alive ((t + δ) + δ)) =>
      ⟨hs.1.trans_lt (lt_add_of_pos_right _ hδ),
        (ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hδ.le)).trans ht.2.le⟩
  · intro t
    apply ModuleCat.hom_ext
    change (barcodeLabelMap k _ _).comp (barcodeLabelMap k _ _) = barcodeLabelMap k _ _
    exact barcodeLabelMap_comp fun a (hs : (bars a).RightClosedAlive t)
        (ht : (bars a).RightClosedAlive ((t + δ) + δ)) =>
      ⟨hs.1.le.trans (le_add_of_nonneg_right hδ.le),
        (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hδ)).trans_le ht.2⟩

open PaperLib.CategoryTheory in
/-- Changing all intervals from closed births and open deaths to open births and
closed deaths has zero interleaving distance. -/
theorem barModule_rightClosedBarModule_interleavingDist_eq_zero {ι : Type*}
    (k : Type*) [Field k] (bars : ι → PersistenceBar) :
    interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (barModule k bars) (rightClosedBarModule k bars) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨I⟩ := barModule_rightClosedBarModule_interleaving k bars hδ
  exact interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id) I

end MetricReconstruction
