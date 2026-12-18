module

public import MetricReconstruction.PersistenceTameDiagramGrid
public import MetricReconstruction.PersistenceTameDiagramPointsRecovery

import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Grid barcode multiplicities from separated rectangle counts

The rank of a shift image at a pair of grid points shifts only the target
scale. A barcode multiplicity indexed by a positive birth grid index then
corresponds to a separated rectangle of the original module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped NNReal ENNReal BigOperators

namespace MetricReconstruction

variable {k : Type*} [Field k]

/-- The rank invariant is preserved by natural isomorphisms. -/
theorem persistenceRank_eq_of_iso {P : Type*} [Preorder P] {V W : P ⥤ ModuleCat k}
    (e : V ≅ W) {s t : P} (h : s ≤ t) : persistenceRank V h = persistenceRank W h := by
  have he : W.map (homOfLE h) = e.inv.app s ≫ V.map (homOfLE h) ≫ e.hom.app t := by
    rw [e.hom.naturality (homOfLE h), Iso.inv_hom_id_app_assoc]
  have hs : Function.Surjective (e.inv.app s).hom := (e.app s).toLinearEquiv.symm.surjective
  unfold persistenceRank
  rw [he, ← Category.assoc, ModuleCat.hom_comp, LinearMap.range_comp, ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top_of_surjective _ hs)]
  exact (Submodule.equivMapOfInjective (e.hom.app t).hom (e.app t).toLinearEquiv.injective
    (V.map (homOfLE h)).hom.range).finrank_eq

/-- Rank of a sampled shift image at two sampling times. -/
theorem persistenceRank_grid_shiftImage (V : ℝ≥0 ⥤ ModuleCat k)
    {δ : ℝ≥0} (hδ : 0 < δ) {a b : ℕ} (h : a ≤ b) :
    persistenceRank (persistenceUniformGridFloor δ ⋙ persistenceShiftImage V δ)
        (show (a : ℝ≥0) * δ ≤ b * δ from mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le) =
      persistenceRank V (show (a : ℝ≥0) * δ ≤ (b + 1 : ℕ) * δ from
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.trans (Nat.le_succ _))) zero_le) := by
  have he : (b : ℝ≥0) * δ + δ = (b + 1 : ℕ) * δ := by push_cast; ring
  have hgrid := leOfHom ((persistenceUniformGridFloor δ).map (homOfLE
    (show (a : ℝ≥0) * δ ≤ b * δ from mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le)))
  change persistenceRank (persistenceShiftImage V δ)
      hgrid = _
  simp only [persistenceUniformGridFloor_obj_mul hδ, persistenceRank_shiftImage, he]

/-- A separated cell in the original diagram corresponding to a sampled bar
with birth index `i + 1` and death index `j + 1`. -/
def persistenceShiftImageGridCell {δ : ℝ≥0} (hδ : 0 < δ) (i j : ℕ) (h : i < j) :
    PersistenceDiagramRectangle where
  left := i * δ
  right := (i + 1 : ℕ) * δ
  bottom := (j + 1 : ℕ) * δ
  top := (j + 2 : ℕ) * δ
  left_le_right := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) zero_le
  right_lt_bottom := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ h)) hδ
  bottom_le_top := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) zero_le

private theorem natCard_subtype_eq_sum_ite {J : Type*} [Fintype J] (p : J → Prop)
    [DecidablePred p] :
    (Nat.card {j // p j} : ℤ) = ∑ j, if p j then (1 : ℤ) else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]

private theorem persistenceRank_grid_barModule {J : Type*} [Finite J]
    (bars : J → PersistenceBar) {δ : ℝ≥0} (hδ : 0 < δ) (birth death : J → ℕ)
    (hb : ∀ j, (bars j).birth = (birth j : ℝ≥0) * δ)
    (hd : ∀ j, (bars j).death = (((death j : ℕ) : ℝ≥0) * δ : ℝ≥0)) {a b : ℕ} (h : a ≤ b) :
    persistenceRank (barModule k bars)
        (show (a : ℝ≥0) * δ ≤ b * δ from mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le) =
      Nat.card {j // birth j ≤ a ∧ b < death j} := by
  rw [persistenceRank_barModule]
  apply Nat.card_congr (Equiv.subtypeEquivRight (fun j => ?_))
  simp only [hb, hd, ENNReal.coe_lt_coe]
  constructor
  · exact fun ⟨hj₁, hj₂⟩ =>
      ⟨Nat.cast_le.mp (le_of_mul_le_mul_right hj₁ hδ), Nat.cast_lt.mp (lt_of_mul_lt_mul_right hj₂ hδ.le)⟩
  · exact fun ⟨hj₁, hj₂⟩ =>
      ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj₁) zero_le,
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj₂) hδ⟩

/-- The multiplicity of a positive-birth bar in the sampled shift image is
the count of its separated cell in the original module. -/
theorem persistenceShiftImageGridCell_count_eq_natCard
    {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    {J : Type*} [Finite J] (bars : J → PersistenceBar) {δ : ℝ≥0} (hδ : 0 < δ)
    (birth death : J → ℕ) (hb : ∀ j, (bars j).birth = (birth j : ℝ≥0) * δ)
    (hd : ∀ j, (bars j).death = (((death j : ℕ) : ℝ≥0) * δ : ℝ≥0))
    (e : barModule k bars ≅ persistenceUniformGridFloor δ ⋙ persistenceShiftImage V δ)
    (i j : ℕ) (hij : i < j) :
    (persistenceShiftImageGridCell hδ i j hij).count V =
      Nat.card {a // birth a = i + 1 ∧ death a = j + 1} := by
  classical
  let _ := Fintype.ofFinite J
  have hr (a b : ℕ) (hab : a ≤ b) :
      persistenceRank V (show (a : ℝ≥0) * δ ≤ (b + 1 : ℕ) * δ from
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hab.trans (Nat.le_succ _))) zero_le) =
        Nat.card {j // birth j ≤ a ∧ b < death j} := by
    rw [← persistenceRank_grid_shiftImage V hδ hab, ← persistenceRank_eq_of_iso e]
    exact persistenceRank_grid_barModule (k := k) bars hδ birth death hb hd hab
  have h₁ := hr (i + 1) j hij
  have h₂ := hr i (j + 1) (hij.le.trans (Nat.le_succ _))
  have h₃ := hr i j hij.le
  have h₄ := hr (i + 1) (j + 1) (Nat.succ_le_succ hij.le)
  apply Int.ofNat_inj.mp
  rw [PersistenceDiagramRectangle.count, persistenceRectangleCount_cast hV]
  dsimp only [persistenceShiftImageGridCell]
  rw [h₁, h₂, h₃, h₄]
  simp only [natCard_subtype_eq_sum_ite, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> omega

end MetricReconstruction
