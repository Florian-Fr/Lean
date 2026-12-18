module

public import MetricReconstruction.Persistence

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Finset.Sort
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

@[expose] public section

/-!
# A finite scale index for closed Rips persistence

The closed Rips filtration of a finite metric space changes only at pairwise
distances. Taking the greatest such distance at most the scale gives a monotone
map to the finite ordered set of critical scales.
-/

noncomputable section

open Metric TopComb CategoryTheory AlgebraicTopology
open scoped NNReal

namespace MetricReconstruction

universe u v w

variable (X : Type u) [MetricSpace X] [Finite X]

/-- Zero and all pairwise distances of a finite metric space. -/
def vietorisRipsCriticalScales : Finset ℝ≥0 := by
  classical
  letI := Fintype.ofFinite (X × X)
  exact insert 0 (Finset.univ.image (fun p : X × X => nndist p.1 p.2))

@[simp] theorem zero_mem_vietorisRipsCriticalScales :
    0 ∈ vietorisRipsCriticalScales X := by
  classical
  simp [vietorisRipsCriticalScales]

theorem nndist_mem_vietorisRipsCriticalScales (x y : X) :
    nndist x y ∈ vietorisRipsCriticalScales X := by
  classical
  let := Fintype.ofFinite (X × X)
  unfold vietorisRipsCriticalScales
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)

private def scalesBelow (r : ℝ≥0) :=
  (vietorisRipsCriticalScales X).filter (· ≤ r)

private theorem scalesBelow_nonempty (r : ℝ≥0) : (scalesBelow X r).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨zero_mem_vietorisRipsCriticalScales X, zero_le⟩⟩

/-- The greatest critical Rips scale at most the input scale. -/
def vietorisRipsScaleFloor (r : ℝ≥0) : ↥(vietorisRipsCriticalScales X) :=
  ⟨((vietorisRipsCriticalScales X).filter (· ≤ r)).max'
      ⟨0, Finset.mem_filter.mpr ⟨zero_mem_vietorisRipsCriticalScales X, zero_le⟩⟩,
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩

theorem vietorisRipsScaleFloor_le (r : ℝ≥0) :
    (vietorisRipsScaleFloor X r : ℝ≥0) ≤ r :=
  (Finset.mem_filter.mp (Finset.max'_mem (scalesBelow X r) (scalesBelow_nonempty X r))).2

theorem le_vietorisRipsScaleFloor {d r : ℝ≥0}
    (hd : d ∈ vietorisRipsCriticalScales X) (hdr : d ≤ r) :
    d ≤ (vietorisRipsScaleFloor X r : ℝ≥0) :=
  Finset.le_max' (scalesBelow X r) d (Finset.mem_filter.mpr ⟨hd, hdr⟩)

theorem monotone_vietorisRipsScaleFloor : Monotone (vietorisRipsScaleFloor X) :=
  fun r _s hrs => le_vietorisRipsScaleFloor X (vietorisRipsScaleFloor X r).2
    ((vietorisRipsScaleFloor_le X r).trans hrs)

@[simp] theorem vietorisRipsScaleFloor_coe (r : ↥(vietorisRipsCriticalScales X)) :
    vietorisRipsScaleFloor X (r : ℝ≥0) = r :=
  Subtype.ext (le_antisymm (vietorisRipsScaleFloor_le X _) (le_vietorisRipsScaleFloor X r.2 le_rfl))

/-- A scale and its critical-scale floor have the same closed Rips complex. -/
theorem vietorisRipsLeFiltration_scaleFloor (r : ℝ≥0) :
    vietorisRipsLeFiltration X (vietorisRipsScaleFloor X r : ℝ≥0) = vietorisRipsLeFiltration X r := by
  ext σ
  constructor
  · intro hσ
    exact monotone_vietorisRipsLeFiltration X (vietorisRipsScaleFloor_le X r) hσ
  · intro hσ
    refine ⟨hσ.1, fun x hx y hy => ?_⟩
    have hd : nndist x y ≤ r := NNReal.coe_le_coe.mp (hσ.2 x hx y hy)
    have hb : nndist x y ≤ (vietorisRipsScaleFloor X r : ℝ≥0) :=
      le_vietorisRipsScaleFloor X (nndist_mem_vietorisRipsCriticalScales X x y) hd
    exact NNReal.coe_le_coe.mpr hb

/-- A finite line indexes the critical scales in increasing order. -/
def vietorisRipsCriticalScaleIndex :
    Fin (vietorisRipsCriticalScales X).card ≃o ↥(vietorisRipsCriticalScales X) :=
  (vietorisRipsCriticalScales X).orderIsoOfFin rfl

/-- The scale projection onto the finite line of critical Rips scales. -/
def vietorisRipsScaleIndexFunctor : ℝ≥0 ⥤ Fin (vietorisRipsCriticalScales X).card :=
  ((vietorisRipsCriticalScaleIndex X).symm.monotone.comp
    (monotone_vietorisRipsScaleFloor X)).functor

/-- The closed Rips complexes at the increasingly ordered critical scales. -/
def vietorisRipsLeIndexedFiltration (a : Fin (vietorisRipsCriticalScales X).card) :
    AbstractSimplicialComplex X :=
  vietorisRipsLeFiltration X (vietorisRipsCriticalScaleIndex X a : ℝ≥0)

theorem monotone_vietorisRipsLeIndexedFiltration : Monotone (vietorisRipsLeIndexedFiltration X) :=
  fun _ _ h => monotone_vietorisRipsLeFiltration X ((vietorisRipsCriticalScaleIndex X).monotone h)

/-- The closed Rips thickening filtration of a finite metric space is pulled back
from its finite line of critical scales. -/
def vietorisRipsLe_filtrationIso_finiteIndex :
    thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ≅
      vietorisRipsScaleIndexFunctor X ⋙
        thickeningFunctor _ (monotone_vietorisRipsLeIndexedFiltration X) := by
  let π := vietorisRipsScaleIndexFunctor X
  let K := vietorisRipsLeIndexedFiltration X
  have hK := monotone_vietorisRipsLeIndexedFiltration X
  have h : vietorisRipsLeFiltration X = K ∘ π.obj := funext fun (r : ℝ≥0) => by
    change _ = vietorisRipsLeFiltration X
      ((vietorisRipsCriticalScaleIndex X) ((vietorisRipsCriticalScaleIndex X).symm
        (vietorisRipsScaleFloor X r)) : ℝ≥0)
    rw [OrderIso.apply_symm_apply]
    exact (vietorisRipsLeFiltration_scaleFloor X r).symm
  let F := thickeningFunctor (K ∘ π.obj) (hK.comp π.monotone)
  have hF : F = thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) :=
    congrArg (fun A : {K : ℝ≥0 → _ // Monotone K} => thickeningFunctor A.1 A.2)
      (Subtype.ext (a1 := ⟨K ∘ π.obj, hK.comp π.monotone⟩)
        (a2 := ⟨_, monotone_vietorisRipsLeFiltration X⟩) h.symm)
  exact eqToIso hF.symm

/-- The same finite-index description applies after taking singular homology
in any degree. -/
def vietorisRipsLe_persistentHomologyIso_finiteIndex
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙ (singularHomologyFunctor C i).obj R ≅
      vietorisRipsScaleIndexFunctor X ⋙
        (thickeningFunctor _ (monotone_vietorisRipsLeIndexedFiltration X) ⋙
          (singularHomologyFunctor C i).obj R) :=
  Functor.isoWhiskerRight (vietorisRipsLe_filtrationIso_finiteIndex X) _ ≪≫
    Functor.associator _ _ _

/-- Homology of a closed Rips thickening of a finite metric space is finite-dimensional
over a field at every scale. -/
theorem finiteDimensional_vietorisRipsLe_thickening_homology
    (k : Type u) [Field k] (i : ℕ) (r : ℝ≥0) :
    FiniteDimensional k (((thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj r)) := by
  let K := vietorisRipsLeFiltration X r
  let R := ModuleCat.of k k
  have : Finite (TauCeti.SetLike.Face K) := Finite.of_injective Subtype.val Subtype.val_injective
  have : Module.Finite k (((realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (singularHomologyFunctor (ModuleCat.{u} k) i).obj R).obj r)) :=
    TauCeti.finite_singularHomology_of_finiteCWType (AbstractSimplicialComplex.Realization K) R i
  exact Module.Finite.equiv ((persistentHomologyIso _ (monotone_vietorisRipsLeFiltration X)
    (ModuleCat.{u} k) R i).app r).toLinearEquiv


end MetricReconstruction
