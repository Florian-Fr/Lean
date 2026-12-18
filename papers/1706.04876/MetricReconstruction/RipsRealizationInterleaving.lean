module

public import MetricReconstruction.Stability

import MetricReconstruction.LatschevGeneralRealization
import TopComb.MetricThickening.Mass
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

/-!
# Comparing Rips realizations and thickenings up to scale shift

A partition of unity on the space of finite probability laws places each barycentric
coordinate at a vertex near an atom. The resulting realization maps commute with the
scale inclusions. Their composites with the canonical barycentric maps stay in a common
face with the shifted inclusion, giving interleavings at every positive shift.
-/

noncomputable section

open Metric Set TopComb TopComb.Nerve AbstractSimplicialComplex CategoryTheory AlgebraicTopology
open scoped NNReal ENNReal ContinuousMap Topology

namespace MetricReconstruction

universe u v w

variable {X : Type u} [MetricSpace X]

private abbrev ripsRealizationFunctor (X : Type u) [MetricSpace X] :=
  realizationFunctor _ (monotone_vietorisRipsLeFiltration X)

private abbrev ripsThickeningFunctor (X : Type u) [MetricSpace X] :=
  thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)

private def nearSupport (ε : ℝ≥0) (x : X) : Set (FiniteProbability X) :=
  {μ | ∃ y ∈ μ.weights.support, dist y x < ε}

private theorem exists_nearSupport_partition {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ ρ : PartitionOfUnity X (FiniteProbability X) univ, ρ.IsSubordinate (nearSupport ε) := by
  refine PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun x => ?_) ?_
  · convert (FiniteProbability.isClosed_support_avoid_ball x (ε : ℝ)).isOpen_compl using 1
    ext μ
    simp [nearSupport, not_forall, not_le]
  · intro μ _
    obtain ⟨x, hx⟩ := μ.support_nonempty
    exact mem_iUnion.mpr ⟨x, x, hx, by simpa using NNReal.coe_pos.mpr hε⟩

private theorem near_of_mem_partition_support {ε : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε))
    {μ : FiniteProbability X} {a : X} (ha : a ∈ (partitionNerveMap ρ μ).1.support) :
    ∃ x ∈ μ.weights.support, dist a x ≤ ε := by
  rw [support_partitionNerveMap, ρ.mem_finsupport] at ha
  obtain ⟨x, hx, hd⟩ := mem_of_isSubordinate ρ hρ ha
  exact ⟨x, hx, (dist_comm _ _).trans_le hd.le⟩


section FilteredComparison

variable (K : NNReal → AbstractSimplicialComplex X) (hK : Monotone K)

/-- Adjoining vertices each within distance `ε` of an original face preserves faces
after increasing scale by `2ε`. -/
def AdmitsNearbyFaceEnlargement (K : NNReal → AbstractSimplicialComplex X) : Prop :=
  ∀ decEq : DecidableEq X, letI := decEq
    ∀ {r ε : NNReal} {σ τ : Finset X}, σ ∈ K r →
      (∀ a ∈ τ, ∃ x ∈ σ, dist a x ≤ ε) → τ ∪ σ ∈ K (r + (ε + ε))

variable (hmove : AdmitsNearbyFaceEnlargement K)

private abbrev realizationAt (K : NNReal → AbstractSimplicialComplex X) (r : NNReal) :=
  Realization (K r)

private abbrev thickeningAt (K : NNReal → AbstractSimplicialComplex X) (r : NNReal) :=
  ComplexThickening (K r)

include hmove in
private theorem union_partition_support_mem {ε r : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε))
    (μ : thickeningAt K r) [DecidableEq X] :
    (partitionNerveMap ρ μ.1).1.support ∪ μ.1.weights.support ∈ K (r + (ε + ε)) :=
  hmove inferInstance μ.2 (fun _ ha => near_of_mem_partition_support hρ ha)

private def partitionRealizationMap' {ε : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε))
    (r : ℝ≥0) (μ : thickeningAt K r) : realizationAt K (r + (ε + ε)) := by
  classical
  let x := partitionNerveMap ρ μ.1
  have hx := union_partition_support_mem K hmove hρ μ
  refine ⟨x.1, mem_realization_iff.mpr ⟨_, hx, ?_⟩⟩
  rw [Finset.coe_image]
  exact mem_standardSimplex_iff.mpr ⟨x.nonneg _, x.sum_eq_one _, Finset.subset_union_left⟩

private def partitionRealizationMap {ε : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε))
    (r : ℝ≥0) : C(thickeningAt K r, realizationAt K (r + (ε + ε))) where
  toFun := partitionRealizationMap' K hmove hρ r
  continuous_toFun := by
    let L := partitionNerve ρ
    have h : K (r + (ε + ε)) ≤ ⊤ := le_top
    have hL : L ≤ ⊤ := le_top
    apply (isClosedEmbedding_realizationMap h).isEmbedding.isInducing.continuous_iff.mpr
    refine ((continuous_realizationMap hL).comp
      ((partitionNerveMap ρ).continuous.comp continuous_subtype_val)).congr fun μ => ?_
    apply Subtype.ext
    simp only [Function.comp_apply, realizationMap_val]
    rfl

private theorem le_add_shift (r δ : ℝ≥0) : r ≤ r + δ := le_add_of_nonneg_right zero_le

private theorem le_add_shift_twice (r δ : ℝ≥0) : r ≤ r + δ + δ :=
  (le_add_shift r δ).trans (le_add_shift (r + δ) δ)

private def shiftedBarycentric (r δ : ℝ≥0) :
    C(realizationAt K r, thickeningAt K (r + δ)) :=
  (((thickeningFunctor K hK).map (homOfLE (le_add_shift r δ))).hom).comp
    (ComplexThickening.toThickening (K r))

private def shiftedBarycentricNatTrans (δ : ℝ≥0) :
    realizationFunctor K hK ⟶
      PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ thickeningFunctor K hK where
  app r := TopCat.ofHom (shiftedBarycentric K hK r δ)
  naturality r s a := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply FiniteProbability.ext
    change (realizationMap (hK (leOfHom a)) x).1 = x.1
    exact realizationMap_val _ _

private def partitionRealizationNatTrans {ε : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε)) :
    thickeningFunctor K hK ⟶
      PaperLib.CategoryTheory.Preorder.shiftFunctor (ε + ε) ⋙ realizationFunctor K hK where
  app r := TopCat.ofHom (partitionRealizationMap K hmove hρ r)
  naturality (r : ℝ≥0) (s : ℝ≥0) a := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro μ
    change thickeningAt K r at μ
    apply Subtype.ext
    have hs : r + (ε + ε) ≤ s + (ε + ε) := add_le_add_left (leOfHom a) _
    exact (realizationMap_val (hK hs)
      (partitionRealizationMap K hmove hρ r μ)).symm

private theorem realization_composite_homotopic {ε : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε))
    (r : ℝ≥0) :
    ((partitionRealizationMap K hmove hρ (r + (ε + ε))).comp (shiftedBarycentric K hK r (ε + ε))).Homotopic
      ((realizationFunctor K hK).map (homOfLE (le_add_shift_twice r (ε + ε)))).hom := by
  classical
  refine realization_homotopic_of_common_face _ _ fun x => ?_
  let μ := shiftedBarycentric K hK r (ε + ε) x
  let σ : Finset X := (partitionNerveMap ρ μ.1).1.support ∪ μ.1.weights.support
  have h : σ ∈ K (r + (ε + ε) + (ε + ε)) :=
    union_partition_support_mem K hmove hρ μ
  refine ⟨σ, h, ?_, ?_⟩
  · change (partitionNerveMap ρ μ.1).1.support ⊆ σ
    exact Finset.subset_union_left
  · change (realizationMap (hK
      (le_add_shift_twice r (ε + ε))) x).1.support ⊆ σ
    rw [realizationMap_val]
    exact Finset.subset_union_right

private theorem thickening_composite_homotopic {ε : ℝ≥0}
    {ρ : PartitionOfUnity X (FiniteProbability X) univ} (hρ : ρ.IsSubordinate (nearSupport ε))
    (r : ℝ≥0) :
    ((shiftedBarycentric K hK (r + (ε + ε)) (ε + ε)).comp (partitionRealizationMap K hmove hρ r)).Homotopic
      ((thickeningFunctor K hK).map (homOfLE (le_add_shift_twice r (ε + ε)))).hom := by
  classical
  refine complexThickening_homotopic_of_support_union _ _ fun μ => ?_
  exact hK (le_add_shift (r + (ε + ε)) (ε + ε))
    (union_partition_support_mem K hmove hρ μ)

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)


include hmove in
/-- Nearby-face enlargement gives interleavings between ordinary and metric homology
at all positive shifts. -/
theorem realization_thickening_interleaving_of_nearbyFaceEnlargement
    {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (realizationFunctor K hK ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor K hK ⋙ (singularHomologyFunctor C i).obj R)
      (show 0 ≤ δ from zero_le)) := by
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hε₂ : ε + ε = δ := add_halves δ
  obtain ⟨ρ, hρ⟩ := exists_nearSupport_partition (X := X) hε
  rw [← hε₂]
  let H : TopCat.{u} ⥤ C := (singularHomologyFunctor C i).obj R
  refine ⟨PaperLib.CategoryTheory.Interleaving.ofNatTransPair (show 0 ≤ ε + ε from zero_le)
    (Functor.whiskerRight (shiftedBarycentricNatTrans K hK (ε + ε)) H)
    (Functor.whiskerRight (partitionRealizationNatTrans K hK hmove hρ) H) ?_ ?_⟩
  · intro (r : ℝ≥0)
    change H.map (TopCat.ofHom (shiftedBarycentric K hK r (ε + ε))) ≫
      H.map (TopCat.ofHom (partitionRealizationMap K hmove hρ (r + (ε + ε)))) = _
    rw [← H.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (realization_composite_homotopic K hK hmove hρ r).some R i
  · intro (r : ℝ≥0)
    change H.map (TopCat.ofHom (partitionRealizationMap K hmove hρ r)) ≫
      H.map (TopCat.ofHom (shiftedBarycentric K hK (r + (ε + ε)) (ε + ε))) = _
    rw [← H.map_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (thickening_composite_homotopic K hK hmove hρ r).some R i

include hmove in
/-- Nearby-face enlargement gives zero interleaving distance between ordinary and metric homology. -/
theorem realization_thickening_interleavingDist_eq_zero_of_nearbyFaceEnlargement :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (realizationFunctor K hK ⋙ (singularHomologyFunctor C i).obj R)
      (thickeningFunctor K hK ⋙ (singularHomologyFunctor C i).obj R) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  obtain ⟨I⟩ := realization_thickening_interleaving_of_nearbyFaceEnlargement K hK hmove C R i hδ
  rw [zero_add]
  exact PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id) (δ := δ) I

end FilteredComparison

private theorem ripsLe_admitsNearbyFaceEnlargement (X : Type u) [MetricSpace X] :
    AdmitsNearbyFaceEnlargement (vietorisRipsLeFiltration X) := by
  intro decEq
  let := decEq
  intro r ε σ τ hσ hnear
  change _ ∈ vietorisRipsLe X (r + (ε + ε) : ℝ≥0)
  simpa only [add_assoc] using union_mem_rips_of_near (show _ ∈ vietorisRipsLe X r from hσ) hnear

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- The ordinary and metric closed Vietoris–Rips homology filtrations of any metric
space admit an interleaving at every positive shift. -/
theorem vietorisRipsLe_realization_thickening_interleaving (X : Type u) [MetricSpace X]
    {δ : ℝ≥0} (hδ : 0 < δ) :
    Nonempty (PaperLib.CategoryTheory.Interleaving
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) (show 0 ≤ δ from zero_le)) :=
  realization_thickening_interleaving_of_nearbyFaceEnlargement _
    (monotone_vietorisRipsLeFiltration X) (ripsLe_admitsNearbyFaceEnlargement X) C R i hδ

/-- The ordinary and metric closed Rips homology filtrations have zero interleaving distance. -/
theorem vietorisRipsLe_realization_thickening_interleavingDist_eq_zero
    (X : Type u) [MetricSpace X] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) = 0 :=
  realization_thickening_interleavingDist_eq_zero_of_nearbyFaceEnlargement _
    (monotone_vietorisRipsLeFiltration X) (ripsLe_admitsNearbyFaceEnlargement X) C R i

/-- Closed ordinary Vietoris–Rips persistence is interleaving-stable on arbitrary metric spaces. -/
theorem vietorisRipsLe_realization_interleavingDist_le
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (realizationFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  obtain ⟨I⟩ := vietorisRipsLe_interleaving_of_correspondenceEGHDist_lt hδ C R i
  have hle := PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (σ := AddMonoidHom.id NNReal) (hσ := monotone_id) (δ := a.toNNReal) I
  exact ha'.not_ge (hle.trans (ENNReal.coe_toNNReal ha₀).le)

/-- The interleaving distance between closed Vietoris–Rips thickening homology filtrations
is at most twice the extended Gromov–Hausdorff distance, on arbitrary metric spaces. -/
theorem vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace
    (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R)
      (thickeningFunctor _ (monotone_vietorisRipsLeFiltration Y) ⋙
        (singularHomologyFunctor C i).obj R) ≤ 2 * correspondenceEGHDist X Y := by
  let H := (singularHomologyFunctor C i).obj R
  let F (Z : Type u) [MetricSpace Z] : NNReal ⥤ C := ripsRealizationFunctor Z ⋙ H
  let G (Z : Type u) [MetricSpace Z] : NNReal ⥤ C := ripsThickeningFunctor Z ⋙ H
  let d : (NNReal ⥤ C) → (NNReal ⥤ C) → ℝ≥0∞ :=
    PaperLib.CategoryTheory.interleavingDist (AddMonoidHom.id NNReal) monotone_id
  have htri (a b c : NNReal ⥤ C) : d a c ≤ d a b + d b c :=
    PaperLib.CategoryTheory.interleavingDist_triangle (AddMonoidHom.id NNReal) monotone_id a b c
  have hx : d (G X) (F X) = 0 := by
    dsimp only [d]
    rw [PaperLib.CategoryTheory.interleavingDist_comm]
    exact vietorisRipsLe_realization_thickening_interleavingDist_eq_zero C R i X
  have hy : d (F Y) (G Y) = 0 :=
    vietorisRipsLe_realization_thickening_interleavingDist_eq_zero C R i Y
  change d (G X) (G Y) ≤ _
  calc
    d (G X) (G Y) ≤ d (G X) (F X) + (d (F X) (F Y) + d (F Y) (G Y)) :=
      (htri (G X) (F X) (G Y)).trans (add_le_add le_rfl (htri (F X) (F Y) (G Y)))
    _ = d (F X) (F Y) := by rw [hx, hy, add_zero, zero_add]
    _ ≤ _ := vietorisRipsLe_realization_interleavingDist_le C R i X Y


end MetricReconstruction
