module

public import MetricReconstruction.PersistenceDecomposition
public import MetricReconstruction.PersistenceFiniteFiltration

import MetricReconstruction.CrushingExamples
import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public section

/-!
# Barcode endpoints for finite Rips filtrations

A discrete interval in the finite critical-scale index becomes an interval from
its first critical scale to the critical scale after its last index, or to
infinity if it survives the last stage.
-/

noncomputable section

open CategoryTheory TopComb AlgebraicTopology
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

universe u v

variable (X : Type u) [MetricSpace X] [Finite X]

/-- An interval of the finite Rips filtration, with endpoints in the metric scale. -/
def vietorisRipsIndexedBar {a b : Fin (vietorisRipsCriticalScales X).card} (hab : a ≤ b) :
    PersistenceBar where
  birth := vietorisRipsCriticalScaleIndex X a
  death := if h : b.val + 1 < (vietorisRipsCriticalScales X).card then
    ((vietorisRipsCriticalScaleIndex X ⟨b.val + 1, h⟩ : ℝ≥0) : ℝ≥0∞) else ⊤
  birth_lt_death := by
    split_ifs with h
    · exact ENNReal.coe_lt_coe.mpr ((vietorisRipsCriticalScaleIndex X).strictMono
        (show a < ⟨b.val + 1, h⟩ from Nat.lt_succ_of_le hab))
    · exact ENNReal.coe_lt_top

theorem vietorisRipsCriticalScaleIndex_le_iff
    (a : Fin (vietorisRipsCriticalScales X).card) (r : ℝ≥0) :
    (vietorisRipsCriticalScaleIndex X a : ℝ≥0) ≤ r ↔
      a ≤ (vietorisRipsScaleIndexFunctor X).obj r := by
  let e := vietorisRipsCriticalScaleIndex X
  change (e a : ℝ≥0) ≤ r ↔ a ≤ e.symm (vietorisRipsScaleFloor X r)
  rw [← e.le_iff_le, e.apply_symm_apply]
  exact ⟨fun h => le_vietorisRipsScaleFloor X (e a).2 h,
    fun h => (show (e a : ℝ≥0) ≤ vietorisRipsScaleFloor X r from h).trans
      (vietorisRipsScaleFloor_le X r)⟩

@[simp] theorem vietorisRipsIndexedBar_alive
    {a b : Fin (vietorisRipsCriticalScales X).card} (hab : a ≤ b) (r : ℝ≥0) :
    (vietorisRipsIndexedBar X hab).Alive r ↔
      a ≤ (vietorisRipsScaleIndexFunctor X).obj r ∧ (vietorisRipsScaleIndexFunctor X).obj r ≤ b := by
  change _ ∧ (_ : ℝ≥0∞) < _ ↔ _
  unfold vietorisRipsIndexedBar
  simp only [vietorisRipsCriticalScaleIndex_le_iff]
  split_ifs with hb
  · rw [ENNReal.coe_lt_coe, ← not_le, vietorisRipsCriticalScaleIndex_le_iff]
    exact and_congr_right fun _ => by
      change ¬ b.val + 1 ≤ ((vietorisRipsScaleIndexFunctor X).obj r).val ↔
        ((vietorisRipsScaleIndexFunctor X).obj r).val ≤ b.val
      omega
  · exact and_congr_right fun _ =>
      ⟨fun _ => Fin.le_def.mpr (by have := ((vietorisRipsScaleIndexFunctor X).obj r).isLt; omega),
        fun _ => ENNReal.coe_lt_top⟩

/-- The singular persistence module of the closed Rips thickenings of a finite metric space
over a field is isomorphic to a finite sum of intervals with critical Rips endpoints. -/
theorem vietorisRipsLe_thickening_existsBarcode (k : Type u) [Field k] (i : ℕ) :
    ∃ (ι : Type) (_ : Finite ι) (bars : ι → PersistenceBar),
      (∀ j, ∃ a b : Fin (vietorisRipsCriticalScales X).card, ∃ hab : a ≤ b,
        bars j = vietorisRipsIndexedBar X hab) ∧
      Nonempty (barModule k bars ≅ thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)) := by
  let n := (vietorisRipsCriticalScales X).card
  let R := ModuleCat.of k k
  let V : Fin n ⥤ ModuleCat.{u} k :=
    thickeningFunctor _ (monotone_vietorisRipsLeIndexedFiltration X) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj R
  have : ∀ a, Module.Finite k (V.obj a) := fun a =>
    finiteDimensional_vietorisRipsLe_thickening_homology X k i (vietorisRipsCriticalScaleIndex X a)
  obtain ⟨ι, hι, bars, hend, ⟨e⟩⟩ := finitePersistence_existsBarcode V
  choose a b hab hb using hend
  let bars' : ι → PersistenceBar := fun j => vietorisRipsIndexedBar X (hab j)
  let π := vietorisRipsScaleIndexFunctor X
  have h (r : ℝ≥0) (j : ι) :
      (bars j).Alive ((π ⋙ finitePersistenceGrid n).obj r) ↔ (bars' j).Alive r := by
    change (bars j).Alive ((finitePersistenceGrid n).obj (π.obj r)) ↔
      (vietorisRipsIndexedBar X (hab j)).Alive r
    rw [hb j, finitePersistenceBar_alive, vietorisRipsIndexedBar_alive]
  let q := barModuleIso_of_alive_iff k (π ⋙ finitePersistenceGrid n) (𝟭 ℝ≥0) bars bars' h
  refine ⟨ι, hι, bars', fun j => ⟨a j, b j, hab j, rfl⟩, ⟨?_⟩⟩
  exact (Functor.leftUnitor _).symm ≪≫ q.symm ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft π e ≪≫
    (vietorisRipsLe_persistentHomologyIso_finiteIndex X (ModuleCat.{u} k) R i).symm


/-- In positive degrees the barcode of a finite nonempty Rips thickening has only
finite deaths. At scales above all pairwise distances the thickening is contractible. -/
theorem vietorisRipsLe_thickening_existsBarcode_finiteDeaths [Nonempty X] (k : Type u) [Field k]
    (i : ℕ) :
    ∃ (ι : Type) (_ : Finite ι) (bars : ι → PersistenceBar), (∀ j, (bars j).death ≠ ⊤) ∧
      Nonempty (barModule k bars ≅ thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} k) (i + 1)).obj (ModuleCat.of k k)) := by
  obtain ⟨ι, hι, bars, _, ⟨e⟩⟩ := vietorisRipsLe_thickening_existsBarcode X k (i + 1)
  refine ⟨ι, hι, bars, fun j hj => ?_, ⟨e⟩⟩
  let A := vietorisRipsCriticalScales X
  let d := A.max' ⟨0, zero_mem_vietorisRipsCriticalScales X⟩
  let r := max d (bars j).birth
  have hdist (x y : X) : nndist x y ≤ r :=
    (Finset.le_max' A _ (nndist_mem_vietorisRipsCriticalScales X x y)).trans (le_max_left _ _)
  let K := vietorisRipsLeFiltration X r
  have : ContractibleSpace (TopCat.of (ComplexThickening K)) :=
    contractibleSpace_of_forall_mem K (Classical.choice ‹Nonempty X›) fun σ hσ =>
      ⟨hσ, fun x _ y _ => NNReal.coe_le_coe.mpr (hdist x y)⟩
  have hz := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (ModuleCat.of k k) (TopCat.of (ComplexThickening K)) (Nat.succ_ne_zero i)
  have hsub : Subsingleton (BarAliveIndex bars r →₀ k) :=
    ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso (e.app r))
  let a : BarAliveIndex bars r := ⟨j, le_max_right _ _, hj ▸ ENNReal.coe_lt_top⟩
  have he := congrArg (fun f : BarAliveIndex bars r →₀ k => f a)
    (hsub.elim (Finsupp.single a 1) 0)
  simp at he


end MetricReconstruction
