module

public import MetricReconstruction.CechStability

@[expose] public section

/-!
# Čech persistence in the open and closure conventions

Open balls lie in their closures and those closures lie in closed balls.
A closed ball lies in each open ball with the same center and larger radius.
The resulting interleavings transfer the closed-ball comparison to the
two Čech conventions, including their empty thickenings at scale zero.
-/

noncomputable section

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex TopComb Metric
open scoped NNReal ENNReal

namespace MetricReconstruction

universe u v w

variable {X : Type u} [MetricSpace X] {P : Type*} [Preorder P]

/-- The thickenings of a monotone family of complexes, allowing the empty complex. -/
def preAbstractThickeningFunctor
    (K : P → PreAbstractSimplicialComplex X) (hK : Monotone K) : P ⥤ TopCat.{u} where
  obj r := TopCat.of (ComplexThickening (K r))
  map {_ _} f := TopCat.ofHom ⟨fun μ => ⟨μ.1, hK (leOfHom f) μ.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem monotone_cechLt_preFiltration (X : Type u) [MetricSpace X] :
    Monotone (fun r : ℝ≥0 => cechLt X r) := by
  intro r s hrs σ hσ
  obtain ⟨hne, z, hz⟩ := mem_cechLt.mp hσ
  exact mem_cechLt.mpr ⟨hne, z, fun x hx => Metric.ball_subset_ball (NNReal.coe_le_coe.mpr hrs)
    (hz x hx)⟩

theorem monotone_cechLe_preFiltration (X : Type u) [MetricSpace X] :
    Monotone (fun r : ℝ≥0 => cechLe X r) := by
  intro r s hrs σ hσ
  obtain ⟨hne, z, hz⟩ := mem_cechLe.mp hσ
  exact mem_cechLe.mpr ⟨hne, z, fun x hx => closure_mono
    (Metric.ball_subset_ball (NNReal.coe_le_coe.mpr hrs)) (hz x hx)⟩

/-- The metric Čech filtration built from open balls, with the empty term at scale zero. -/
def cechLtThickeningFunctor (X : Type u) [MetricSpace X] : ℝ≥0 ⥤ TopCat.{u} :=
  preAbstractThickeningFunctor _ (monotone_cechLt_preFiltration X)

/-- The metric Čech filtration built from closures of open balls, with the empty term at zero. -/
def cechLeThickeningFunctor (X : Type u) [MetricSpace X] : ℝ≥0 ⥤ TopCat.{u} :=
  preAbstractThickeningFunctor _ (monotone_cechLe_preFiltration X)

theorem cechLe_le_cechClosedBallFiltration (X : Type u) [MetricSpace X] (r : ℝ≥0) :
    cechLe X r ≤ (cechClosedBallFiltration X r).toPreAbstractSimplicialComplex :=
  fun _ ⟨hne, z, hz⟩ => ⟨hne, z, fun x hx => Metric.closure_ball_subset_closedBall (hz x hx)⟩

theorem cechClosedBallFiltration_le_cechLt (X : Type u) [MetricSpace X]
    {r s : ℝ≥0} (hrs : r < s) :
    (cechClosedBallFiltration X r).toPreAbstractSimplicialComplex ≤ cechLt X s :=
  fun _ ⟨hne, z, hz⟩ => ⟨hne, z, fun x hx => (hz x hx).trans_lt (NNReal.coe_lt_coe.mpr hrs)⟩

private theorem cechBallConvention_thickening_interleaving
    {K : ℝ≥0 → PreAbstractSimplicialComplex X} (hK : Monotone K)
    (hSub : ∀ r, K r ≤ (cechClosedBallFiltration X r).toPreAbstractSimplicialComplex)
    (hSup : ∀ {r s}, r < s → (cechClosedBallFiltration X r).toPreAbstractSimplicialComplex ≤ K s)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (preAbstractThickeningFunctor K hK)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le) :=
  ⟨{ φ := fun r => TopCat.ofHom ⟨fun μ => ⟨μ.1, monotone_cechClosedBallFiltration X
        (le_add_of_nonneg_right hδ.le : r ≤ r + δ) (hSub r μ.2)⟩,
        continuous_subtype_val.subtype_mk _⟩
     ψ := fun r => TopCat.ofHom ⟨fun μ => ⟨μ.1, hSup (lt_add_of_pos_right r hδ) μ.2⟩,
        continuous_subtype_val.subtype_mk _⟩
     naturality_φ := fun _ => rfl
     naturality_ψ := fun _ => rfl
     φ_ψ := fun _ => rfl
     ψ_φ := fun _ => rfl }⟩

/-- The open-ball and closed-ball metric Čech filtrations are interleaved at every positive shift. -/
theorem cechLtClosedBall_thickening_interleaving {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (cechLtThickeningFunctor X)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le) :=
  cechBallConvention_thickening_interleaving (monotone_cechLt_preFiltration X)
    (fun r => cechLt_le_cechLe.trans (cechLe_le_cechClosedBallFiltration X r))
    (cechClosedBallFiltration_le_cechLt X) hδ

/-- The closure-of-open-ball and closed-ball Čech thickenings are interleaved at every positive shift. -/
theorem cechLeClosedBall_thickening_interleaving {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving (cechLeThickeningFunctor X)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le) :=
  cechBallConvention_thickening_interleaving (monotone_cechLe_preFiltration X)
    (cechLe_le_cechClosedBallFiltration X)
    (fun hrs => (cechClosedBallFiltration_le_cechLt X hrs).trans cechLt_le_cechLe) hδ

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

private theorem cechBallConvention_thickening_interleavingDist_eq_zero
    {F : ℝ≥0 ⥤ TopCat.{u}} (hF : ∀ δ : ℝ≥0, ∀ hδ : 0 < δ,
      Nonempty (PaperLib.CategoryTheory.Interleaving F
        (thickeningFunctor _ (monotone_cechClosedBallFiltration X)) hδ.le)) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (F ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  obtain ⟨I⟩ := hF δ hδ
  simpa only [zero_add] using PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id)
    (I.whiskerRight ((singularHomologyFunctor C i).obj R))

/-- Open-ball metric Čech homology has zero interleaving distance to closed-ball Čech homology. -/
theorem cechLtClosedBall_thickening_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLtThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 :=
  cechBallConvention_thickening_interleavingDist_eq_zero C R i
    (fun _ => cechLtClosedBall_thickening_interleaving)

/-- Metric Čech homology using closures has zero interleaving distance to closed-ball Čech homology. -/
theorem cechLeClosedBall_thickening_interleavingDist_eq_zero (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLeThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 :=
  cechBallConvention_thickening_interleavingDist_eq_zero C R i
    (fun _ => cechLeClosedBall_thickening_interleaving)

private theorem cechBallConvention_thickening_interleavingDist_le
    (X Y : Type u) [MetricSpace X] [MetricSpace Y]
    (F G : ℝ≥0 ⥤ TopCat.{u})
    (hF : PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (F ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0)
    (hG : PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (G ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_cechClosedBallFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) = 0) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (F ⋙ (singularHomologyFunctor C i).obj R)
      (G ⋙ (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  let H := (singularHomologyFunctor C i).obj R
  let K (Z : Type u) [MetricSpace Z] := thickeningFunctor _ (monotone_cechClosedBallFiltration Z) ⋙ H
  let d : (NNReal ⥤ C) → (NNReal ⥤ C) → ℝ≥0∞ :=
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
  have htri (a b c : NNReal ⥤ C) : d a c ≤ d a b + d b c :=
    PaperLib.CategoryTheory.interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id a b c
  have hg : d (K Y) (G ⋙ H) = 0 := by
    dsimp only [d]
    rw [PaperLib.CategoryTheory.interleavingDist_comm]
    exact hG
  change d (F ⋙ H) (G ⋙ H) ≤ _
  calc
    _ ≤ d (F ⋙ H) (K X) + (d (K X) (K Y) + d (K Y) (G ⋙ H)) :=
      (htri _ _ _).trans (add_le_add le_rfl (htri _ _ _))
    _ = d (K X) (K Y) := by
      change d (F ⋙ H) (K X) = 0 at hF
      rw [hF, hg, add_zero, zero_add]
    _ ≤ _ := cechClosedBall_thickening_interleavingDist_le C R i X Y

/-- The interleaving distance of open metric Čech homology is at most twice
the correspondence Gromov–Hausdorff distance. -/
theorem cechLt_thickening_interleavingDist_le
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLtThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (cechLtThickeningFunctor Y ⋙ (singularHomologyFunctor C i).obj R) ≤
        2 * correspondenceEGHDist X Y :=
  cechBallConvention_thickening_interleavingDist_le C R i X Y _ _
    (cechLtClosedBall_thickening_interleavingDist_eq_zero C R i X)
    (cechLtClosedBall_thickening_interleavingDist_eq_zero C R i Y)

/-- The interleaving distance of closed metric Čech homology, with closures of open balls,
is at most twice the correspondence Gromov–Hausdorff distance. -/
theorem cechLe_thickening_interleavingDist_le
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (cechLeThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R)
      (cechLeThickeningFunctor Y ⋙ (singularHomologyFunctor C i).obj R) ≤
        2 * correspondenceEGHDist X Y :=
  cechBallConvention_thickening_interleavingDist_le C R i X Y _ _
    (cechLeClosedBall_thickening_interleavingDist_eq_zero C R i X)
    (cechLeClosedBall_thickening_interleavingDist_eq_zero C R i Y)

end MetricReconstruction
