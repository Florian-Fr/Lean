module

public import TopComb.PlanarSierksma.Count
public import TopComb.PlanarSierksma.Limits
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TopComb.Convex.GenericConfigurations
import Mathlib.Tactic.FinCases

/-! # Four Tverberg partitions of seven points in the plane

The elementary proof of Theorem 2 of P. Soberón, arXiv:2604.18485.
The points can be put in general position while preserving every
non-intersection. The depth-region count in the complex plane then
applies in Euclidean coordinates.
-/

@[expose] public section
noncomputable section
namespace TopComb

open Finset PlanarSierksma

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "toC" => Complex.orthonormalBasisOneI.repr.symm

variable {ι : Type*}

private theorem plane_general {p : ι → Plane} (h : EuclideanSpace.InGeneralPosition p) :
    General (toC ∘ p) := by
  refine ⟨(toC).injective.comp (h.injective two_pos),?_⟩
  intro i j k hij hik hjk
  have hinj : Function.Injective ![i,j,k] := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all
  have ha := (h.comp_injective hinj).affineIndependent_of_card_le (by simp)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hm := ha.map' e.toLinearEquiv.toAffineEquiv.toAffineMap e.injective
  have hd := (affineIndependent_iff_det_ne_zero (d := 2) _).mp hm
  rw [Matrix.det_fin_two] at hd
  change (p i 0-p k 0)*(p j 1-p k 1) - (p j 0-p k 0)*(p i 1-p k 1) ≠ 0 at hd
  simp [area,Complex.orthonormalBasisOneI_repr_symm_apply]
  intro he
  exact hd (by linarith)

variable [Fintype ι] [DecidableEq ι]

private theorem pull_back (p : ι → Plane) :
    tverbergPartitions (toC ∘ p) 3 ⊆ tverbergPartitions p 3 := by
  rintro P ⟨hP,z,hz⟩
  refine ⟨hP,(toC).symm z,Set.mem_iInter₂.mpr fun s hs => ?_⟩
  have hm := Set.mem_iInter₂.mp hz s hs
  rw [Set.image_comp] at hm
  change z ∈ convexHull ℝ ((toC).toLinearEquiv.toLinearMap '' (p '' (s : Set ι))) at hm
  rw [← (toC).toLinearEquiv.toLinearMap.image_convexHull] at hm
  obtain ⟨w,hw,rfl⟩ := hm
  change (toC).symm (toC w) ∈ _
  rwa [LinearIsometryEquiv.symm_apply_apply]

/-- **Four Tverberg partitions of seven planar points** (Theorem 2 of
arXiv:2604.18485, the elementary depth-region proof). The parts are
unordered. The indexed points may coincide. -/
theorem four_le_ncard_tverbergPartitions (p : ι → Plane) (hn : Fintype.card ι = 7) :
    4 ≤ (tverbergPartitions p 3).ncard := by
  obtain ⟨q,hq,hsub⟩ := (dense_inGeneralPosition ι 2).inter_nhds_nonempty
    (eventually_subset p 3)
  exact (four_general hn (plane_general hq)).trans
    (Set.ncard_le_ncard ((pull_back q).trans hsub))

/-- Theorem 2 of arXiv:2604.18485 in the formulation for sets. -/
theorem four_le_ncard_tverbergPartitions_finset (X : Finset Plane) (hX : #X = 7) :
    4 ≤ (tverbergPartitions ((↑) : X → Plane) 3).ncard :=
  four_le_ncard_tverbergPartitions _ (by simpa)

end TopComb
