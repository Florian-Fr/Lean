module

public import MetricReconstruction.PersistenceBottleneck
public import MetricReconstruction.PersistenceRipsBarcode
public import MetricReconstruction.Stability

@[expose] public section

/-!
# Positive-degree bottleneck stability for finite Rips thickenings

The finite critical-scale filtrations supply finite barcodes. Their interleavings
from small-distortion correspondences give the diagram bound in positive degree.
-/

noncomputable section

open CategoryTheory TopComb Metric AlgebraicTopology
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y] [Finite X] [Finite Y]

/-- Any two finite barcodes with finite deaths representing closed Rips thickening
homology satisfy the bottleneck bound by twice the extended Gromov–Hausdorff distance. -/
theorem vietorisRipsLe_thickening_bottleneckDistance_le
    (k : Type u) [Field k] (i : ℕ) {A B : Type} [Finite A] [Finite B]
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar)
    (hA : ∀ a, (barsA a).death ≠ ⊤) (hB : ∀ b, (barsB b).death ≠ ⊤)
    (eA : barModule k barsA ≅ thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k))
    (eB : barModule k barsB ≅ thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)) :
    persistenceBottleneckDistance barsA barsB ≤ 2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  obtain ⟨I⟩ := vietorisRipsLe_thickening_interleaving_of_correspondenceEGHDist_lt hδ
    (ModuleCat.{u} k) (ModuleCat.of k k) i
  let J := ((PaperLib.CategoryTheory.Interleaving.ofIso eA).trans I).trans
    (PaperLib.CategoryTheory.Interleaving.ofIso eB.symm)
  have hJ : PaperLib.CategoryTheory.Interleaving (barModule k barsA) (barModule k barsB)
      (show 0 ≤ a.toNNReal from zero_le) :=
    PaperLib.CategoryTheory.Interleaving.mono (show 0 + a.toNNReal + 0 ≤ a.toNNReal by simp) J
  obtain ⟨m⟩ := nonempty_persistencePartialMatching_of_interleaving barsA barsB hJ hA hB
  exact ha'.not_ge ((persistenceBottleneckDistance_le_of_matching m).trans
    (ENNReal.coe_toNNReal ha₀).le)

/-- The positive-degree case of the bottleneck bound for closed Vietoris–Rips thickenings of
finite nonempty metric spaces, with explicit finite barcode representations. -/
theorem corollary_6_13_finite_positiveDegree [Nonempty X] [Nonempty Y]
    (k : Type u) [Field k] (i : ℕ) :
    ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (barsA : A → PersistenceBar)
      (barsB : B → PersistenceBar),
      Nonempty (barModule k barsA ≅ thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} k) (i + 1)).obj (ModuleCat.of k k)) ∧
      Nonempty (barModule k barsB ≅ thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor (ModuleCat.{u} k) (i + 1)).obj (ModuleCat.of k k)) ∧
      persistenceBottleneckDistance barsA barsB ≤ 2 * correspondenceEGHDist X Y := by
  obtain ⟨A, hfiniteA, barsA, hA, ⟨eA⟩⟩ := vietorisRipsLe_thickening_existsBarcode_finiteDeaths X k i
  obtain ⟨B, hfiniteB, barsB, hB, ⟨eB⟩⟩ := vietorisRipsLe_thickening_existsBarcode_finiteDeaths Y k i
  exact ⟨A, B, hfiniteA, hfiniteB, barsA, barsB, ⟨eA⟩, ⟨eB⟩,
    vietorisRipsLe_thickening_bottleneckDistance_le k (i + 1) barsA barsB hA hB eA eB⟩

end MetricReconstruction
