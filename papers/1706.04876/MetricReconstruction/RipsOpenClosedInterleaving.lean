module

public import MetricReconstruction.ThickeningStability

import MetricReconstruction.RipsRealizationInterleaving

/-!
# Open and closed Rips persistence

The open metric Rips filtration is indexed by all nonnegative scales, including the empty
thickening at zero. Inclusions of faces give an interleaving with the closed metric Rips
filtration at every positive shift. The open filtration inherits the q-tameness of the
closed filtration on totally bounded metric spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology Metric TopComb
open scoped ENNReal NNReal

noncomputable section

namespace MetricReconstruction

universe u v w

variable {X : Type u} [MetricSpace X]

/-- Open Vietoris–Rips metric thickenings with scale inclusions and the empty term at zero. -/
def vietorisRipsLtThickeningFunctor (X : Type u) [MetricSpace X] : ℝ≥0 ⥤ TopCat.{u} where
  obj r := TopCat.of (ComplexThickening (vietorisRipsLt X r))
  map {_ _} f := TopCat.ofHom ⟨fun μ ↦ ⟨μ.1,
    ⟨μ.2.1, fun x hx y hy ↦ (μ.2.2 x hx y hy).trans_le (NNReal.coe_le_coe.mpr (leOfHom f))⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The term at scale zero of the open filtration is empty. -/
theorem vietorisRipsLtThickeningFunctor_zero_isEmpty (X : Type u) [MetricSpace X] :
    IsEmpty ((vietorisRipsLtThickeningFunctor X).obj 0) :=
  isEmpty_vietorisRipsLt (X := X) (r := 0) le_rfl

private def openToClosed {r s : ℝ≥0} (h : r ≤ s) :
    (vietorisRipsLtThickeningFunctor X).obj r ⟶
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)).obj s :=
  TopCat.ofHom ⟨fun μ ↦ ⟨μ.1, ⟨μ.2.1,
    fun x hx y hy ↦ (μ.2.2 x hx y hy).le.trans (NNReal.coe_le_coe.mpr h)⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

private def closedToOpen {r s : ℝ≥0} (h : r < s) :
    (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)).obj r ⟶
      (vietorisRipsLtThickeningFunctor X).obj s :=
  TopCat.ofHom ⟨fun μ ↦ ⟨μ.1, ⟨μ.2.1,
    fun x hx y hy ↦ (μ.2.2 x hx y hy).trans_lt (NNReal.coe_lt_coe.mpr h)⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Inclusions of Rips faces give a topological interleaving at every positive shift. -/
theorem vietorisRipsLtLe_thickening_interleaving {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (vietorisRipsLtThickeningFunctor X)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)) hδ.le) :=
  ⟨{ φ := fun r ↦ openToClosed (le_add_of_nonneg_right hδ.le : r ≤ r + δ)
     ψ := fun r ↦ closedToOpen (lt_add_of_pos_right r hδ)
     naturality_φ := fun _ ↦ rfl
     naturality_ψ := fun _ ↦ rfl
     φ_ψ := fun _ ↦ rfl
     ψ_φ := fun _ ↦ rfl }⟩

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- The homology of the open metric Rips filtration and the closed metric Rips filtration
have zero interleaving distance. -/
theorem vietorisRipsLtLe_thickening_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (vietorisRipsLtThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) (zero_le)
  obtain ⟨I⟩ := vietorisRipsLtLe_thickening_interleaving (X := X) hδ
  simpa only [zero_add] using PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id)
    (I.whiskerRight ((singularHomologyFunctor C i).obj R))

/-- The open Rips thickening homology of a totally bounded metric space is q-tame over a field. -/
theorem finiteDimensional_range_vietorisRipsLt_thickening_map
    (hX : TotallyBounded (Set.univ : Set X)) (k : Type u) [Field k] (i : ℕ)
    {r s : ℝ≥0} (hrs : r < s) :
    FiniteDimensional k
      (((vietorisRipsLtThickeningFunctor X ⋙
        (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map
          (homOfLE hrs.le)).hom.range) := by
  obtain ⟨m, hrm, hms⟩ := exists_between hrs
  let F := vietorisRipsLtThickeningFunctor X
  let G := thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)
  let H := (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)
  let a : F.obj r ⟶ G.obj r := openToClosed le_rfl
  let b : G.obj r ⟶ G.obj m := G.map (homOfLE hrm.le)
  let c : G.obj m ⟶ F.obj s := closedToOpen hms
  have he : (F ⋙ H).map (homOfLE hrs.le) = H.map a ≫ H.map b ≫ H.map c := by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  have hmid : Module.Finite k (H.map b).hom.range :=
    finiteDimensional_range_vietorisRipsLe_thickening_map hX k i hrm
  let d := (H.map c).hom.comp (H.map b).hom.range.subtype
  have hd : Module.Finite k d.range := Module.Finite.range _
  rw [he]
  have hle : (H.map a ≫ H.map b ≫ H.map c).hom.range ≤ d.range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨(H.map b).hom ((H.map a).hom x), ⟨_, rfl⟩⟩, ?_⟩
    rfl
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The interleaving distance of open Vietoris–Rips thickening homology is at most twice
the extended Gromov–Hausdorff distance. -/
theorem vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (vietorisRipsLtThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (vietorisRipsLtThickeningFunctor Y ⋙ (singularHomologyFunctor C i).obj R) ≤
        2 * correspondenceEGHDist X Y := by
  let H := (singularHomologyFunctor C i).obj R
  let F (Z : Type u) [MetricSpace Z] : NNReal ⥤ C := vietorisRipsLtThickeningFunctor Z ⋙ H
  let G (Z : Type u) [MetricSpace Z] : NNReal ⥤ C :=
    thickeningFunctor _ (monotone_vietorisRipsLeFiltration Z) ⋙ H
  let d : (NNReal ⥤ C) → (NNReal ⥤ C) → ℝ≥0∞ :=
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
  have htri (a b c : NNReal ⥤ C) : d a c ≤ d a b + d b c :=
    PaperLib.CategoryTheory.interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id a b c
  have hx : d (F X) (G X) = 0 := vietorisRipsLtLe_thickening_interleavingDist_eq_zero C R i X
  have hy : d (G Y) (F Y) = 0 := by
    dsimp only [d]
    rw [PaperLib.CategoryTheory.interleavingDist_comm]
    exact vietorisRipsLtLe_thickening_interleavingDist_eq_zero C R i Y
  change d (F X) (F Y) ≤ _
  calc
    d (F X) (F Y) ≤ d (F X) (G X) + (d (G X) (G Y) + d (G Y) (F Y)) :=
      (htri (F X) (G X) (F Y)).trans (add_le_add le_rfl (htri (G X) (G Y) (F Y)))
    _ = d (G X) (G Y) := by rw [hx, hy, add_zero, zero_add]
    _ ≤ _ := vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace C R i X Y

end MetricReconstruction
