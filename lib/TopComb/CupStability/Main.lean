module

public import TopComb.CupStability.Partition
public import TopComb.OperationStability.Geometry
public import Mathlib.Data.ZMod.Basic

/-!
# Stability of persistence modules of cup products with prescribed degrees

Theorem 24 of arXiv:2212.01633 bounds the interleaving distances of the mod-2 partition
modules for two filtrations of point sets. For the diameter filtration on Vietoris–Rips
complexes the bound is twice the Gromov–Hausdorff distance. For ambient Čech complexes
with closed balls the Hausdorff distance itself suffices.

The real-indexed diagrams have values in the opposite category of modules, so a map
from scale `a` to scale `b` represents a restriction from `b` to `a`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open TopComb.OperationStability

universe u

namespace TopComb.CupStability

variable (k : Type u) [CommRing k] {q : ℕ} (P : Nat.Partition q)

/-- The partition module of the Rips filtration, Definition 22 and Section 5
of arXiv:2212.01633. -/
abbrev ripsPartition (X : Type u) [MetricSpace X] : ℝ ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  closedRips X ⋙ partitionFunctor k P

/-- The partition module of the ambient Čech filtration, Definition 23 and Section 5
of arXiv:2212.01633. -/
abbrev cechPartition {E : Type u} [MetricSpace E] (X : Set E) : ℝ ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  cech X ⋙ partitionFunctor k P

/-- Homotopy invariance for the interleaving argument of Theorem 24 of arXiv:2212.01633. -/
theorem invariant_partitionFunctor : Invariant (partitionFunctor k P) :=
  fun _ _ h ↦ partitionFunctor_map_eq_of_homotopic k P h

/-- Theorem 24 of arXiv:2212.01633 for Rips filtrations, with arbitrary metric spaces
and coefficients in a commutative ring. -/
theorem half_dI_ripsPartition_le (X Y : Type u) [MetricSpace X] [MetricSpace Y] :
    dI (ripsPartition k P X) (ripsPartition k P Y) / 2 ≤ Metric.correspondenceEGHDist X Y :=
  (ENNReal.div_le_iff' two_ne_zero ENNReal.ofNat_ne_top).mpr
    (closedRips_le _ (invariant_partitionFunctor k P) X Y)

/-- A bound for ambient Čech filtrations strengthening the second inequality of Theorem 24
of arXiv:2212.01633. A displacement of at most `δ` preserves a common witness after
increasing the radius by `δ`. -/
theorem dI_cechPartition_le {E : Type u} [MetricSpace E] (X Y : Set E) :
    dI (cechPartition k P X) (cechPartition k P Y) ≤ Metric.hausdorffEDist X Y :=
  cech_le _ (invariant_partitionFunctor k P) X Y

/-- Theorem 24 of arXiv:2212.01633. The two estimates for mod-2 cohomology hold for
nonempty compact subsets of any metric space, including finite point sets in Euclidean
space. -/
theorem partition_stability {E : Type} [MetricSpace E] (X Y : Set E)
    [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y] :
    dI (ripsPartition (ZMod 2) P X) (ripsPartition (ZMod 2) P Y) / 2 ≤
        ENNReal.ofReal (GromovHausdorff.ghDist X Y) ∧
      dI (cechPartition (ZMod 2) P X) (cechPartition (ZMod 2) P Y) / 2 ≤
        ENNReal.ofReal (Metric.hausdorffDist X Y) := by
  constructor
  · rw [← GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]
    exact half_dI_ripsPartition_le _ P X Y
  · have h : Metric.hausdorffEDist X Y ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        Set.Nonempty.of_subtype Set.Nonempty.of_subtype
        (isCompact_iff_compactSpace.mpr inferInstance).isBounded
        (isCompact_iff_compactSpace.mpr inferInstance).isBounded
    rw [Metric.hausdorffDist, ENNReal.ofReal_toReal h]
    exact ENNReal.half_le_self.trans (dI_cechPartition_le _ P X Y)

end TopComb.CupStability
