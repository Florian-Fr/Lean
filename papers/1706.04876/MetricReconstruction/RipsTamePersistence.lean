module

public import MetricReconstruction.PersistenceTameDiagramBox
public import MetricReconstruction.PersistenceTameDiagramApproximation
public import MetricReconstruction.RipsOpenClosedInterleaving
public import MetricReconstruction.RipsRealizationInterleaving
public import MetricReconstruction.ThickeningStability

import MetricReconstruction.CrushingExamples
import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public section

/-!
# Rectangle counts of Rips thickening persistence

The homology of a closed Rips thickening filtration is q-tame on totally bounded
spaces. In positive degrees it vanishes past the diameter. The interleaving bound
controls the rank counts in off-diagonal rectangles.
-/

noncomputable section

open CategoryTheory TopComb AlgebraicTopology Metric Set
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

/-- The closed Vietoris–Rips thickening persistence module over a field. -/
abbrev closedRipsThickeningPersistence (X : Type u) [MetricSpace X]
    (k : Type u) [Field k] (i : ℕ) : ℝ≥0 ⥤ ModuleCat.{u} k :=
  thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
    (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

/-- The open Vietoris–Rips thickening persistence module over a field. -/
abbrev openRipsThickeningPersistence (X : Type u) [MetricSpace X]
    (k : Type u) [Field k] (i : ℕ) : ℝ≥0 ⥤ ModuleCat.{u} k :=
  vietorisRipsLtThickeningFunctor X ⋙
    (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Totally bounded metric spaces have q-tame closed Rips thickening persistence. -/
theorem isQTame_vietorisRipsLe_thickening (hX : TotallyBounded (univ : Set X))
    (k : Type u) [Field k] (i : ℕ) :
    IsQTamePersistenceModule (closedRipsThickeningPersistence X k i) :=
  fun _ _ h => finiteDimensional_range_vietorisRipsLe_thickening_map hX k i h

/-- In positive degrees, closed Rips thickening homology vanishes at scales at least the
diameter of a nonempty bounded metric space. -/
theorem isZero_closedRipsThickeningPersistence_of_diam_le [Nonempty X]
    (hX : Bornology.IsBounded (univ : Set X)) (k : Type u) [Field k] {i : ℕ} (hi : i ≠ 0)
    {r : ℝ≥0} (hr : diam (univ : Set X) ≤ r) :
    Limits.IsZero ((closedRipsThickeningPersistence X k i).obj r) := by
  let K := vietorisRipsLeFiltration X r
  have : ContractibleSpace (TopCat.of (ComplexThickening K)) :=
    contractibleSpace_of_forall_mem K (Classical.choice ‹Nonempty X›) fun σ hσ =>
      ⟨hσ, fun a _ b _ => (dist_le_diam_of_mem hX (mem_univ a) (mem_univ b)).trans hr⟩
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (ModuleCat.of k k) (TopCat.of (ComplexThickening K)) hi

/-- A rectangle count for closed Rips thickening persistence is bounded by
the count in the expanded rectangle on a nearby totally bounded metric space. -/
theorem closedRipsThickeningPersistence_rectangleCount_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) {δ : ℝ≥0}
    (hδ : 2 * correspondenceEGHDist X Y < (δ : ℝ≥0∞))
    {a b c d : ℝ≥0} (hab : a + δ ≤ b) (hbc : b + δ < c) (hcd : c + δ ≤ d) :
    persistenceRectangleCount (closedRipsThickeningPersistence X k i)
        hab (lt_of_le_of_lt (le_add_of_nonneg_right zero_le)
          (hbc.trans_le (le_add_of_nonneg_right zero_le))) hcd ≤
      persistenceRectangleCount (closedRipsThickeningPersistence Y k i)
        ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
          (hab.trans (le_add_of_nonneg_right zero_le))) hbc
        ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
          (hcd.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ)))) := by
  have h := (vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace
    (ModuleCat.{u} k) (ModuleCat.of k k) i X Y).trans_lt hδ
  obtain ⟨I⟩ := PaperLib.CategoryTheory.nonempty_interleaving_of_interleavingDist_lt h
  exact persistenceRectangleCount_le_of_interleaving I
    (isQTame_vietorisRipsLe_thickening hX k i) (isQTame_vietorisRipsLe_thickening hY k i) hab hbc hcd

/-- In positive degrees, the closed Rips thickening persistence module of a totally
bounded metric space admits finite barcode approximations at every positive shift. -/
theorem closedRipsThickeningPersistence_exists_interleaving_finiteBarcode [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k]
    {i : ℕ} (hi : i ≠ 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar), (∀ j, (bars j).death ≠ ⊤) ∧
      Nonempty (PaperLib.CategoryTheory.Interleaving (closedRipsThickeningPersistence X k i)
        (barModule k bars) (show 0 ≤ ε from zero_le)) := by
  let D : ℝ≥0 := ⟨diam (univ : Set X), diam_nonneg⟩
  exact (isQTame_vietorisRipsLe_thickening hX k i).exists_interleaving_finiteBarcode
    (L := D) (fun _ ht => isZero_closedRipsThickeningPersistence_of_diam_le
      hX.isBounded k hi (NNReal.coe_le_coe.mpr ht)) hε


/-- Totally bounded metric spaces have q-tame open Rips thickening persistence. -/
theorem isQTame_vietorisRipsLt_thickening (hX : TotallyBounded (univ : Set X))
    (k : Type u) [Field k] (i : ℕ) :
    IsQTamePersistenceModule (openRipsThickeningPersistence X k i) :=
  fun _ _ h => finiteDimensional_range_vietorisRipsLt_thickening_map hX k i h

/-- In positive degrees, open Rips thickening homology vanishes at scales strictly
above the diameter of a nonempty bounded metric space. -/
theorem isZero_openRipsThickeningPersistence_of_diam_lt [Nonempty X]
    (hX : Bornology.IsBounded (univ : Set X)) (k : Type u) [Field k] {i : ℕ} (hi : i ≠ 0)
    {r : ℝ≥0} (hr : diam (univ : Set X) < r) :
    Limits.IsZero ((openRipsThickeningPersistence X k i).obj r) := by
  let K := vietorisRipsLt X r
  have : ContractibleSpace (TopCat.of (ComplexThickening K)) :=
    contractibleSpace_of_forall_mem K (Classical.choice ‹Nonempty X›) fun σ hσ =>
      ⟨hσ, fun a _ b _ => (dist_le_diam_of_mem hX (mem_univ a) (mem_univ b)).trans_lt hr⟩
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (ModuleCat.of k k) (TopCat.of (ComplexThickening K)) hi

/-- In positive degrees, the open Rips thickening persistence module of a totally
bounded metric space admits finite barcode approximations at every positive shift. -/
theorem openRipsThickeningPersistence_exists_interleaving_finiteBarcode [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] {i : ℕ} (hi : i ≠ 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (J : Type) (_ : Finite J) (bars : J → PersistenceBar), (∀ j, (bars j).death ≠ ⊤) ∧
      Nonempty (PaperLib.CategoryTheory.Interleaving (openRipsThickeningPersistence X k i)
        (barModule k bars) (show 0 ≤ ε from zero_le)) := by
  let D : ℝ≥0 := ⟨diam (univ : Set X), diam_nonneg⟩
  exact (isQTame_vietorisRipsLt_thickening hX k i).exists_interleaving_finiteBarcode
    (L := D + 1) (fun _ ht => isZero_openRipsThickeningPersistence_of_diam_lt
      hX.isBounded k hi (NNReal.coe_lt_coe.mpr ((lt_add_of_pos_right D zero_lt_one).trans_le ht)))
    hε


/-- The bottleneck bound for finite barcode approximations of closed Rips thickening
persistence, with the two approximation shifts included. -/
theorem closedRipsThickeningPersistence_finite_approximants_bottleneckDistance_le
    (k : Type u) [Field k] (i : ℕ) {A B : Type} [Finite A] [Finite B]
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤) {εA εB : ℝ≥0}
    (IA : PaperLib.CategoryTheory.Interleaving (closedRipsThickeningPersistence X k i)
      (barModule k barsA) (show 0 ≤ εA from zero_le))
    (IB : PaperLib.CategoryTheory.Interleaving (closedRipsThickeningPersistence Y k i)
      (barModule k barsB) (show 0 ≤ εB from zero_le)) :
    persistenceBottleneckDistance barsA barsB ≤
      (εA : ℝ≥0∞) + 2 * correspondenceEGHDist X Y + εB :=
  (persistenceBottleneckDistance_le_of_finite_approximants barsA barsB hA hB IA IB).trans
    (add_le_add (add_le_add le_rfl (vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace
      (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)) le_rfl)

/-- The bottleneck bound for finite barcode approximations of open Rips thickening
persistence, with the two approximation shifts included. -/
theorem openRipsThickeningPersistence_finite_approximants_bottleneckDistance_le
    (k : Type u) [Field k] (i : ℕ) {A B : Type} [Finite A] [Finite B]
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤) {εA εB : ℝ≥0}
    (IA : PaperLib.CategoryTheory.Interleaving (openRipsThickeningPersistence X k i)
      (barModule k barsA) (show 0 ≤ εA from zero_le))
    (IB : PaperLib.CategoryTheory.Interleaving (openRipsThickeningPersistence Y k i)
      (barModule k barsB) (show 0 ≤ εB from zero_le)) :
    persistenceBottleneckDistance barsA barsB ≤
      (εA : ℝ≥0∞) + 2 * correspondenceEGHDist X Y + εB :=
  (persistenceBottleneckDistance_le_of_finite_approximants barsA barsB hA hB IA IB).trans
    (add_le_add (add_le_add le_rfl (vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace
      (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)) le_rfl)


end MetricReconstruction
