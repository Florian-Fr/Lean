module

public import MetricReconstruction.FinitePartitionIntegration
public import MetricReconstruction.PersistenceFiniteFiltration
public import MetricReconstruction.Stability
public import MetricReconstruction.ThickeningHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Basic

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.EMetricSpace.Paracompact
import TopComb.MetricThickening.Isometry

@[expose] public section

/-!
# Rips thickening persistence of totally bounded spaces

Integrating a partition of unity subordinate to the balls of a finite net gives a map to
the Rips thickenings of the net. Each atom moves by at most the covering radius, so the
maps commute with the scale inclusions and their composites are homotopic to the shifted
inclusions. Approximation by finite nets gives the Gromov–Hausdorff interleaving bound.
-/

noncomputable section

open Metric Set TopComb AbstractSimplicialComplex CategoryTheory AlgebraicTopology
open GromovHausdorff
open scoped NNReal ENNReal ContinuousMap Topology

namespace MetricReconstruction

universe u v w

variable {X : Type u} [MetricSpace X]

section FiniteNet

variable (A : Finset X) (ε : ℝ≥0)

private abbrev Net := {x : X // x ∈ A}

private theorem netBallCover (h : ∀ x : X, ∃ a ∈ A, dist x a < ε) :
    ∃ ρ : PartitionOfUnity (Net A) X univ,
      ρ.IsSubordinate (fun a : Net A => ball (a : X) ε) := by
  refine PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun _ => isOpen_ball) ?_
  intro x _
  obtain ⟨a, ha, hd⟩ := h x
  exact mem_iUnion.mpr ⟨⟨a, ha⟩, hd⟩

private theorem netSupportDistance
    {ρ : PartitionOfUnity (Net A) X univ}
    (hρ : ρ.IsSubordinate (fun a : Net A => ball (a : X) ε))
    {μ : FiniteProbability X} {a : Net A} (ha : a ∈ (FiniteProbability.integratePartition ρ μ).weights.support) :
    ∃ x ∈ μ.weights.support, dist (a : X) x ≤ ε := by
  obtain ⟨x, hx, hax⟩ := FiniteProbability.mem_integratePartition_support_iff.mp ha
  exact ⟨x, hx, (dist_comm _ _).trans_le
    ((hρ a (subset_tsupport _ hax) : dist x (a : X) < ε).le)⟩

private abbrev ripsThickening (X : Type u) [MetricSpace X] (r : ℝ≥0) :=
  ComplexThickening (vietorisRipsLe X r)

private abbrev ripsThickeningFunctor (X : Type u) [MetricSpace X] :=
  thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)

private theorem le_shift (r δ : ℝ≥0) : r ≤ r + δ := le_add_of_nonneg_right zero_le

private def netProjection {ρ : PartitionOfUnity (Net A) X univ}
    (hρ : ρ.IsSubordinate (fun a : Net A => ball (a : X) ε)) (r : ℝ≥0) :
    C(ripsThickening X r, ripsThickening (Net A) (r + (ε + ε))) where
  toFun μ := by
    refine ⟨FiniteProbability.integratePartition ρ μ.1, (FiniteProbability.integratePartition ρ μ.1).support_nonempty, ?_⟩
    intro a ha b hb
    obtain ⟨x, hx, hax⟩ := netSupportDistance A ε hρ ha
    obtain ⟨y, hy, hby⟩ := netSupportDistance A ε hρ hb
    change dist (a : X) (b : X) ≤ _
    have hd := μ.2.2 x hx y hy
    push_cast
    linarith [dist_triangle (a : X) x b, dist_triangle x y b, dist_comm x (a : X),
      dist_comm y (b : X)]
  continuous_toFun := (FiniteProbability.continuous_integratePartition ρ |>.comp continuous_subtype_val).subtype_mk _

private def netInclusion (r δ : ℝ≥0) :
    C(ripsThickening (Net A) r, ripsThickening X (r + δ)) where
  toFun μ := by
    let ν := FiniteProbability.map Subtype.val μ.1
    refine ⟨ν, ν.support_nonempty, ?_⟩
    classical
    have hh : ν.weights.support = μ.1.weights.support.image Subtype.val :=
      FiniteProbability.support_map _ _
    intro x hx y hy
    rw [hh] at hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (μ.2.2 a ha b hb).trans (NNReal.coe_le_coe.mpr (le_shift r δ))
  continuous_toFun :=
    ((FiniteProbability.isometry_map _ isometry_subtype_coe).continuous.comp
      continuous_subtype_val).subtype_mk _

private theorem le_double_shift (r δ : ℝ≥0) : r ≤ r + δ + δ :=
  (le_shift r δ).trans (le_shift (r + δ) δ)

private theorem union_mem_rips_of_near {Y : Type u} [MetricSpace Y] [DecidableEq Y]
    {σ τ : Finset Y} {r δ : ℝ≥0} (hσ : σ ∈ vietorisRipsLe Y r)
    (hnear : ∀ a ∈ τ, ∃ x ∈ σ, dist a x ≤ δ) :
    τ ∪ σ ∈ vietorisRipsLe Y (r + δ + δ : ℝ≥0) := by
  have h (a : Y) (ha : a ∈ τ ∪ σ) : ∃ x ∈ σ, dist a x ≤ δ := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hnear a ha
    · exact ⟨a, ha, by simp⟩
  refine ⟨hσ.1.mono Finset.subset_union_right, fun a ha b hb => ?_⟩
  obtain ⟨x, hx, hax⟩ := h a ha
  obtain ⟨y, hy, hby⟩ := h b hb
  push_cast
  linarith [hσ.2 x hx y hy, dist_triangle a x b, dist_triangle x y b, dist_comm y b]

private def netProjectionNatTrans {ρ : PartitionOfUnity (Net A) X univ}
    (hρ : ρ.IsSubordinate (fun a : Net A => ball (a : X) ε)) :
    ripsThickeningFunctor X ⟶
      PaperLib.CategoryTheory.Preorder.shiftFunctor (ε + ε) ⋙ ripsThickeningFunctor (Net A) where
  app r := TopCat.ofHom (netProjection A ε hρ r)
  naturality _ _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

private def netInclusionNatTrans (δ : ℝ≥0) :
    ripsThickeningFunctor (Net A) ⟶
      PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ ripsThickeningFunctor X where
  app r := TopCat.ofHom (netInclusion A r δ)
  naturality _ _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

private theorem netProjection_homotopy {ρ : PartitionOfUnity (Net A) X univ}
    (hρ : ρ.IsSubordinate (fun a : Net A => ball (a : X) ε)) (r : ℝ≥0) :
    ((netInclusion A (r + (ε + ε)) (ε + ε)).comp (netProjection A ε hρ r)).Homotopic
      ((ripsThickeningFunctor X).map (homOfLE (le_double_shift r (ε + ε)))).hom := by
  classical
  refine complexThickening_homotopic_of_support_union _ _ fun μ => ?_
  change (FiniteProbability.map Subtype.val (FiniteProbability.integratePartition ρ μ.1)).weights.support ∪
    μ.1.weights.support ∈ vietorisRipsLe X (r + (ε + ε) + (ε + ε) : ℝ≥0)
  refine union_mem_rips_of_near μ.2 fun y hy => ?_
  rw [FiniteProbability.support_map] at hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x, hx, hax⟩ := netSupportDistance A ε hρ ha
  exact ⟨x, hx, hax.trans (NNReal.coe_le_coe.mpr (le_shift ε ε))⟩

private theorem netInclusion_homotopy {ρ : PartitionOfUnity (Net A) X univ}
    (hρ : ρ.IsSubordinate (fun a : Net A => ball (a : X) ε)) (r : ℝ≥0) :
    ((netProjection A ε hρ (r + (ε + ε))).comp (netInclusion A r (ε + ε))).Homotopic
      ((ripsThickeningFunctor (Net A)).map (homOfLE (le_double_shift r (ε + ε)))).hom := by
  classical
  refine complexThickening_homotopic_of_support_union _ _ fun μ => ?_
  change (FiniteProbability.integratePartition ρ (FiniteProbability.map Subtype.val μ.1)).weights.support ∪
    μ.1.weights.support ∈ vietorisRipsLe (Net A) (r + (ε + ε) + (ε + ε) : ℝ≥0)
  refine union_mem_rips_of_near μ.2 fun a ha => ?_
  obtain ⟨x, hx, hax⟩ := netSupportDistance A ε hρ ha
  rw [FiniteProbability.support_map] at hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨b, hb, hax.trans (NNReal.coe_le_coe.mpr (le_shift ε ε))⟩

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- A finite open ε-net gives a 2ε-interleaving of closed Rips thickening homology. -/
theorem vietorisRipsLe_thickening_interleaving_finiteNet
    (h : ∀ x : X, ∃ a ∈ A, dist x a < ε) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration {a : X // a ∈ A}) ⋙
        (singularHomologyFunctor C i).obj R)
      (show 0 ≤ ε + ε from zero_le)) := by
  obtain ⟨ρ, hρ⟩ := netBallCover A ε h
  refine ⟨PaperLib.CategoryTheory.Interleaving.ofNatTransPair (show 0 ≤ ε + ε from zero_le)
    (Functor.whiskerRight (netProjectionNatTrans A ε hρ) _)
    (Functor.whiskerRight (netInclusionNatTrans A (ε + ε)) _) ?_ ?_⟩
  · intro r
    let H := (singularHomologyFunctor C i).obj R
    change H.map (TopCat.ofHom (netProjection A ε hρ r)) ≫
      H.map (TopCat.ofHom (netInclusion A (r + (ε + ε)) (ε + ε))) = _
    rw [← H.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (netProjection_homotopy A ε hρ r).some R i
  · intro r
    let H := (singularHomologyFunctor C i).obj R
    change H.map (TopCat.ofHom (netInclusion A r (ε + ε))) ≫
      H.map (TopCat.ofHom (netProjection A ε hρ (r + (ε + ε)))) = _
    rw [← H.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (netInclusion_homotopy A ε hρ r).some R i


end FiniteNet

private theorem exists_finite_net {Y : Type u} [MetricSpace Y]
    (hY : TotallyBounded (univ : Set Y)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ A : Finset Y, ∀ y : Y, ∃ a ∈ A, dist y a < ε := by
  classical
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hY ε (NNReal.coe_pos.mpr hε)
  refine ⟨hs.toFinset, fun y => ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (mem_univ y))
  obtain ⟨has, hya⟩ := mem_iUnion.mp ha
  exact ⟨a, hs.mem_toFinset.mpr has, hya⟩

private theorem correspondenceEGHDist_finiteNet_le {ε : ℝ≥0} {A : Finset X}
    (h : ∀ x : X, ∃ a ∈ A, dist x a < ε) :
    correspondenceEGHDist {x : X // x ∈ A} X ≤ ε := by
  have hcover : IsCover ε (univ : Set X) (A : Set X) := by
    apply IsCover.of_subset_iUnion_closedBall
    intro x _
    obtain ⟨a, ha, hxa⟩ := h x
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hxa.le⟩⟩
  exact hcover.correspondenceEGHDist_subtype_le

/-- The persistent homology of closed Vietoris–Rips thickenings of totally bounded
metric spaces has interleaving distance at most twice their extended Gromov–Hausdorff distance. -/
theorem vietorisRipsLe_thickening_interleavingDist_le_of_totallyBounded
    {Y : Type u} [MetricSpace Y] (hX : TotallyBounded (univ : Set X))
    (hY : TotallyBounded (univ : Set Y))
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  let ε : ℝ≥0 := η / 8
  have hε : 0 < ε := div_pos hη (by norm_num)
  obtain ⟨A, hA⟩ := exists_finite_net hX hε
  obtain ⟨B, hB⟩ := exists_finite_net hY hε
  let X' := {x : X // x ∈ A}
  let Y' := {y : Y // y ∈ B}
  let H (Z : Type u) [MetricSpace Z] :=
    thickeningFunctor _ (monotone_vietorisRipsLeFiltration Z) ⋙
      (singularHomologyFunctor C i).obj R
  let d : (NNReal ⥤ C) → (NNReal ⥤ C) → ℝ≥0∞ :=
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
  have htriangle (F G K : NNReal ⥤ C) : d F K ≤ d F G + d G K :=
    PaperLib.CategoryTheory.interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id F G K
  obtain ⟨a⟩ := vietorisRipsLe_thickening_interleaving_finiteNet A ε C R i hA
  obtain ⟨b⟩ := vietorisRipsLe_thickening_interleaving_finiteNet B ε C R i hB
  have ha : d (H X) (H X') ≤ ((ε + ε : ℝ≥0) : ℝ≥0∞) :=
    PaperLib.CategoryTheory.interleavingDist_le_of_interleaving a
  have hb : d (H Y') (H Y) ≤ ((ε + ε : ℝ≥0) : ℝ≥0∞) :=
    PaperLib.CategoryTheory.interleavingDist_le_of_interleaving b.symm
  have hfinite : d (H X') (H Y') ≤ 2 * correspondenceEGHDist X' Y' :=
    vietorisRipsLe_thickening_interleavingDist_le C R i
  have hg₁ : correspondenceEGHDist X' X ≤ ε := correspondenceEGHDist_finiteNet_le hA
  have hg₂ : correspondenceEGHDist Y Y' ≤ ε := by
    rw [correspondenceEGHDist_comm]
    exact correspondenceEGHDist_finiteNet_le hB
  have hg : correspondenceEGHDist X' Y' ≤
      (ε : ℝ≥0∞) + correspondenceEGHDist X Y + ε := by
    refine (correspondenceEGHDist_triangle X' Y Y').trans (add_le_add ?_ hg₂)
    exact (correspondenceEGHDist_triangle X' X Y).trans (add_le_add hg₁ le_rfl)
  change d (H X) (H Y) ≤ _
  calc
    d (H X) (H Y) ≤ d (H X) (H X') + (d (H X') (H Y') + d (H Y') (H Y)) :=
      (htriangle (H X) (H X') (H Y)).trans (add_le_add le_rfl (htriangle _ _ _))
    _ ≤ ((ε + ε : ℝ≥0) : ℝ≥0∞) + (2 * ((ε : ℝ≥0∞) + correspondenceEGHDist X Y + ε) +
        ((ε + ε : ℝ≥0) : ℝ≥0∞)) :=
      add_le_add ha (add_le_add
        (hfinite.trans (show 2 * correspondenceEGHDist X' Y' ≤ _ by gcongr)) hb)
    _ = 2 * correspondenceEGHDist X Y + η := by
      rw [ENNReal.coe_add]
      have he : (8 : ℝ≥0∞) * (ε : ℝ≥0∞) = η := by
        rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
        congr 1
        change 8 * (η / 8) = η
        rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
      rw [← he]
      ring


/-- Gromov–Hausdorff interleaving stability of closed Rips thickening homology
on compact nonempty metric spaces. -/
theorem vietorisRipsLe_thickening_interleavingDist_le_ghDist
    {Y : Type u} [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ ENNReal.ofReal (2 * ghDist X Y) := by
  simpa only [correspondenceEGHDist_eq_ofReal_ghDist, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] using
    vietorisRipsLe_thickening_interleavingDist_le_of_totallyBounded (X := X) (Y := Y)
      isCompact_univ.totallyBounded isCompact_univ.totallyBounded C R i

/-- The closed Rips thickening homology of a totally bounded metric space is q-tame
over a field: every map across a strict increase in scale has finite-dimensional image. -/
theorem finiteDimensional_range_vietorisRipsLe_thickening_map
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] (i : ℕ)
    {r s : ℝ≥0} (hrs : r < s) :
    FiniteDimensional k
      (((thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).map
          (homOfLE hrs.le)).hom.range) := by
  classical
  let ε : ℝ≥0 := (s - r) / 8
  let δ : ℝ≥0 := ε + ε
  have hε : 0 < ε := div_pos (tsub_pos_of_lt hrs) (by norm_num)
  have hcut : r + δ + δ ≤ s := by
    apply NNReal.coe_le_coe.mp
    change (r : ℝ) + (δ : ℝ) + (δ : ℝ) ≤ (s : ℝ)
    dsimp [δ, ε]
    push_cast [NNReal.coe_sub hrs.le]
    linarith [show (r : ℝ) ≤ s from NNReal.coe_le_coe.mpr hrs.le]
  obtain ⟨A, hA⟩ := exists_finite_net hX hε
  let X' := {x : X // x ∈ A}
  let C := ModuleCat.{u} k
  let R : C := ModuleCat.of k k
  let H : NNReal ⥤ C := ripsThickeningFunctor X ⋙ (singularHomologyFunctor C i).obj R
  let G : NNReal ⥤ C := ripsThickeningFunctor X' ⋙ (singularHomologyFunctor C i).obj R
  have hI : Nonempty (PaperLib.CategoryTheory.Interleaving H G (show 0 ≤ δ from zero_le)) :=
    vietorisRipsLe_thickening_interleaving_finiteNet A ε C R i hA
  obtain ⟨I⟩ := hI
  let g : G.obj (r + δ) ⟶ H.obj s := I.ψ (r + δ) ≫ H.map (homOfLE hcut)
  have he : H.map (homOfLE hrs.le) = I.φ r ≫ g := by
    dsimp only [g]
    rw [← Category.assoc, I.φ_ψ, ← H.map_comp]
    rfl
  have : Module.Finite k (G.obj (r + δ)) :=
    finiteDimensional_vietorisRipsLe_thickening_homology X' k i (r + δ)
  have : Module.Finite k g.hom.range := Module.Finite.range _
  change Module.Finite k (H.map (homOfLE hrs.le)).hom.range
  rw [he, ModuleCat.hom_comp]
  have hle := LinearMap.range_comp_le_range (I.φ r).hom g.hom
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)


end MetricReconstruction
