module

public import MetricReconstruction.CechWeakInterleaving
public import MetricReconstruction.PersistenceTameDecoratedStability

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

@[expose] public section

/-!
# Q-tameness and bottleneck stability of Čech persistence

A strict structure map factors through the ordinary Čech homology of a finite
net after a sufficiently small shift. Algebraic stability then bounds the
distance between the full persistence diagrams, including essential classes.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory TopComb AlgebraicTopology Metric Set
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

/-- Persistent homology of the ordinary open Čech filtration. -/
abbrev openCechRealizationPersistence (X : Type u) [MetricSpace X]
    (k : Type u) [Field k] (i : ℕ) : ℝ≥0 ⥤ ModuleCat.{u} k :=
  cechLtRealizationFunctor X ⋙ (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

/-- Persistent homology of the ordinary Čech filtration using closures of balls. -/
abbrev closedCechRealizationPersistence (X : Type u) [MetricSpace X]
    (k : Type u) [Field k] (i : ℕ) : ℝ≥0 ⥤ ModuleCat.{u} k :=
  cechLeRealizationFunctor X ⋙ (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

/-- Persistent homology of the open metric Čech thickening filtration. -/
abbrev openCechThickeningPersistence (X : Type u) [MetricSpace X]
    (k : Type u) [Field k] (i : ℕ) : ℝ≥0 ⥤ ModuleCat.{u} k :=
  cechLtThickeningFunctor X ⋙ (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

/-- Persistent homology of the metric Čech filtration using closures of balls. -/
abbrev closedCechThickeningPersistence (X : Type u) [MetricSpace X]
    (k : Type u) [Field k] (i : ℕ) : ℝ≥0 ⥤ ModuleCat.{u} k :=
  cechLeThickeningFunctor X ⋙ (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y] {k : Type u} [Field k]

private abbrev closedBallCechPersistence (Z : Type u) [MetricSpace Z] (i : ℕ) :
    ℝ≥0 ⥤ ModuleCat.{u} k :=
  realizationFunctor _ (monotone_cechClosedBallFiltration Z) ⋙
    (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)

private theorem finite_closedBallCechPersistence (Z : Type u) [MetricSpace Z] [Finite Z]
    (i : ℕ) (r : ℝ≥0) : Module.Finite k ((closedBallCechPersistence (k := k) Z i).obj r) := by
  let K := cechClosedBallFiltration Z r
  have : Finite (TauCeti.SetLike.Face K) := Finite.of_injective Subtype.val Subtype.val_injective
  exact TauCeti.finite_singularHomology_of_finiteCWType
    (AbstractSimplicialComplex.Realization K) (ModuleCat.of k k) i

private theorem qTame_of_zero_dist_cechClosedBall (hX : TotallyBounded (univ : Set X))
    (i : ℕ) {V : ℝ≥0 ⥤ ModuleCat.{u} k}
    (hV : interleavingDist (AddMonoidHom.id NNReal) monotone_id V
      (closedBallCechPersistence X i) = 0) :
    IsQTamePersistenceModule V := by
  intro r s hrs
  let ε : ℝ≥0 := (s - r) / 8
  let δ : ℝ≥0 := ε + ε + ε
  have hε : 0 < ε := div_pos (tsub_pos_of_lt hrs) (by norm_num)
  have hcut : r + δ + δ ≤ s := by
    apply NNReal.coe_le_coe.mp
    change (r : ℝ) + (δ : ℝ) + (δ : ℝ) ≤ (s : ℝ)
    dsimp [δ, ε]
    push_cast [NNReal.coe_sub hrs.le]
    linarith [show (r : ℝ) ≤ s from NNReal.coe_le_coe.mpr hrs.le]
  obtain ⟨A, hA, hcover⟩ := Metric.totallyBounded_iff.mp hX ε (NNReal.coe_pos.mpr hε)
  let Z := ↥A
  let _ : Finite Z := hA.to_subtype
  have hcover' : IsCover ε (univ : Set X) A := by
    apply IsCover.of_subset_iUnion_closedBall
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨haA, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haA, (mem_ball.mp hxa).le⟩⟩
  have hnet : correspondenceEGHDist X Z ≤ ε := by
    rw [correspondenceEGHDist_comm]
    exact hcover'.correspondenceEGHDist_subtype_le
  let G : ℝ≥0 ⥤ ModuleCat.{u} k := closedBallCechPersistence Z i
  have hdist : interleavingDist (AddMonoidHom.id NNReal) monotone_id V G < (δ : ℝ≥0∞) := by
    calc
      _ ≤ interleavingDist (AddMonoidHom.id NNReal) monotone_id V
          (closedBallCechPersistence X i) +
          interleavingDist (AddMonoidHom.id NNReal) monotone_id (closedBallCechPersistence X i) G :=
        interleavingDist_triangle _ _ _ _ _
      _ ≤ 2 * (ε : ℝ≥0∞) := by
        rw [hV, zero_add]
        exact (cechClosedBall_realization_interleavingDist_le (ModuleCat.{u} k)
          (ModuleCat.of k k) i X Z).trans (by gcongr)
      _ < (δ : ℝ≥0∞) := by
        rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_lt_coe, two_mul]
        exact lt_add_of_pos_right _ hε
  have hinterleaving : Nonempty (Interleaving V G (show 0 ≤ δ from zero_le)) :=
    nonempty_interleaving_of_interleavingDist_lt hdist
  obtain ⟨I⟩ := hinterleaving
  let g : G.obj (r + δ) ⟶ V.obj s := I.ψ (r + δ) ≫ V.map (homOfLE hcut)
  have he : V.map (homOfLE hrs.le) = I.φ r ≫ g := by
    dsimp only [g]
    rw [← Category.assoc, I.φ_ψ, ← V.map_comp]
    rfl
  have : Module.Finite k (G.obj (r + δ)) := finite_closedBallCechPersistence Z i (r + δ)
  have : Module.Finite k g.hom.range := Module.Finite.range _
  change Module.Finite k (V.map (homOfLE hrs.le)).hom.range
  rw [he, ModuleCat.hom_comp]
  have hle := LinearMap.range_comp_le_range (I.φ r).hom g.hom
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem zero_dist_trans {V W U : ℝ≥0 ⥤ ModuleCat.{u} k}
    (hVW : interleavingDist (AddMonoidHom.id NNReal) monotone_id V W = 0)
    (hWU : interleavingDist (AddMonoidHom.id NNReal) monotone_id W U = 0) :
    interleavingDist (AddMonoidHom.id NNReal) monotone_id V U = 0 := by
  apply le_antisymm _ zero_le
  simpa only [hVW, hWU, zero_add] using
    interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id V W U

/-- Ordinary open Čech persistence is q-tame on totally bounded spaces. -/
theorem isQTame_cechLt_realization (hX : TotallyBounded (univ : Set X))
    (k : Type u) [Field k] (i : ℕ) : IsQTamePersistenceModule (openCechRealizationPersistence X k i) :=
  qTame_of_zero_dist_cechClosedBall hX i
    (cechLtClosedBall_realization_interleavingDist_eq_zero (ModuleCat.{u} k) (ModuleCat.of k k) i X)

/-- Ordinary closed Čech persistence is q-tame on totally bounded spaces. -/
theorem isQTame_cechLe_realization (hX : TotallyBounded (univ : Set X))
    (k : Type u) [Field k] (i : ℕ) : IsQTamePersistenceModule (closedCechRealizationPersistence X k i) :=
  qTame_of_zero_dist_cechClosedBall hX i
    (cechLeClosedBall_realization_interleavingDist_eq_zero (ModuleCat.{u} k) (ModuleCat.of k k) i X)

/-- Open metric Čech persistence is q-tame on totally bounded spaces. -/
theorem isQTame_cechLt_thickening (hX : TotallyBounded (univ : Set X))
    (k : Type u) [Field k] (i : ℕ) : IsQTamePersistenceModule (openCechThickeningPersistence X k i) := by
  apply qTame_of_zero_dist_cechClosedBall hX i
  apply zero_dist_trans _ (cechLtClosedBall_realization_interleavingDist_eq_zero
    (ModuleCat.{u} k) (ModuleCat.of k k) i X)
  rw [interleavingDist_comm]
  exact cechLt_realization_thickening_interleavingDist_eq_zero (ModuleCat.{u} k) (ModuleCat.of k k) i X

/-- Closed metric Čech persistence is q-tame on totally bounded spaces. -/
theorem isQTame_cechLe_thickening (hX : TotallyBounded (univ : Set X))
    (k : Type u) [Field k] (i : ℕ) : IsQTamePersistenceModule (closedCechThickeningPersistence X k i) := by
  apply qTame_of_zero_dist_cechClosedBall hX i
  apply zero_dist_trans _ (cechLeClosedBall_realization_interleavingDist_eq_zero
    (ModuleCat.{u} k) (ModuleCat.of k k) i X)
  rw [interleavingDist_comm]
  exact cechLe_realization_thickening_interleavingDist_eq_zero (ModuleCat.{u} k) (ModuleCat.of k k) i X

/-- The full open ordinary Čech diagram is stable on totally bounded spaces. -/
theorem cechLt_realization_bottleneckDistance_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) :
    persistenceDecoratedDiagramBottleneckDistance
      (openCechRealizationPersistence X k i) (openCechRealizationPersistence Y k i) ≤
        2 * correspondenceEGHDist X Y :=
  (persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    (isQTame_cechLt_realization hX k i) (isQTame_cechLt_realization hY k i)).trans
      (cechLt_realization_interleavingDist_le (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)

/-- The full closed ordinary Čech diagram is stable on totally bounded spaces. -/
theorem cechLe_realization_bottleneckDistance_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) :
    persistenceDecoratedDiagramBottleneckDistance
      (closedCechRealizationPersistence X k i) (closedCechRealizationPersistence Y k i) ≤
        2 * correspondenceEGHDist X Y :=
  (persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    (isQTame_cechLe_realization hX k i) (isQTame_cechLe_realization hY k i)).trans
      (cechLe_realization_interleavingDist_le (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)

/-- The full open metric Čech diagram is stable on totally bounded spaces. -/
theorem cechLt_thickening_bottleneckDistance_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) :
    persistenceDecoratedDiagramBottleneckDistance
      (openCechThickeningPersistence X k i) (openCechThickeningPersistence Y k i) ≤
        2 * correspondenceEGHDist X Y :=
  (persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    (isQTame_cechLt_thickening hX k i) (isQTame_cechLt_thickening hY k i)).trans
      (cechLt_thickening_interleavingDist_le (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)

/-- The full closed metric Čech diagram is stable on totally bounded spaces. -/
theorem cechLe_thickening_bottleneckDistance_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    (k : Type u) [Field k] (i : ℕ) :
    persistenceDecoratedDiagramBottleneckDistance
      (closedCechThickeningPersistence X k i) (closedCechThickeningPersistence Y k i) ≤
        2 * correspondenceEGHDist X Y :=
  (persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    (isQTame_cechLe_thickening hX k i) (isQTame_cechLe_thickening hY k i)).trans
      (cechLe_thickening_interleavingDist_le (ModuleCat.{u} k) (ModuleCat.of k k) i X Y)

/-- Ordinary and metric open Čech diagrams have zero bottleneck distance on the same space. -/
theorem cechLt_realization_thickening_bottleneckDistance_eq_zero
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] (i : ℕ) :
    persistenceDecoratedDiagramBottleneckDistance
      (openCechRealizationPersistence X k i) (openCechThickeningPersistence X k i) = 0 :=
  le_antisymm ((persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    (isQTame_cechLt_realization hX k i) (isQTame_cechLt_thickening hX k i)).trans
      (cechLt_realization_thickening_interleavingDist_eq_zero
        (ModuleCat.{u} k) (ModuleCat.of k k) i X).le) zero_le

/-- Ordinary and metric closed Čech diagrams have zero bottleneck distance on the same space. -/
theorem cechLe_realization_thickening_bottleneckDistance_eq_zero
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] (i : ℕ) :
    persistenceDecoratedDiagramBottleneckDistance
      (closedCechRealizationPersistence X k i) (closedCechThickeningPersistence X k i) = 0 :=
  le_antisymm ((persistenceDecoratedDiagramBottleneckDistance_le_interleavingDist
    (isQTame_cechLe_realization hX k i) (isQTame_cechLe_thickening hX k i)).trans
      (cechLe_realization_thickening_interleavingDist_eq_zero
        (ModuleCat.{u} k) (ModuleCat.of k k) i X).le) zero_le

end MetricReconstruction
