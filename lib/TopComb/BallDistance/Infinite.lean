module

public import TopComb.BallDistance.Limit
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The unit ball of the Hilbert sequence space

Proposition 4.5 of arXiv:2609.09652 uses finite coordinate subspheres
of the unit sphere of real square-summable sequences.
-/

@[expose] public section
noncomputable section
namespace TopComb.BallDistance

open Metric Filter Examples

/-- Real `ℓ²` indexed by the natural numbers. -/
abbrev Sequences := lp (fun _ : ℕ => ℝ) 2

theorem sphere_in_sequences (m : ℕ) :
    ∃ j : Sphere m → Disk Sequences, Isometry j := by
  classical
  let v : ℕ → Sequences := fun i => lp.single 2 i (1 : ℝ)
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [v,lp.inner_single_left,lp.single_apply,Pi.single_apply]
  let b := OrthonormalBasis.span ho (Finset.range (m+1))
  let e : ↥(Finset.range (m+1)) ≃ Fin (m+1) := Fintype.equivOfCardEq (by simp)
  let L := (b.reindex e).repr.symm
  have h (x : Sphere m) : (L x.val).val ∈ closedBall (0 : Sequences) 1 := by
    rw [mem_closedBall_zero_iff]
    change ‖L x.val‖ ≤ 1
    rw [L.norm_map]
    exact mem_closedBall_zero_iff.mp (sphere_subset_closedBall x.property)
  exact ⟨fun x => ⟨(L x.val).val,h x⟩,fun x y => L.isometry x.val y.val⟩

/-- Proposition 4.5 of arXiv:2609.09652. The distance for the noncompact
source is the extended Gromov–Hausdorff distance by correspondences. -/
theorem infinite_eq_one (n : ℕ) :
    correspondenceEGHDist (Disk Sequences) (Ball n) = 1 := by
  have hu := distance_le_one Sequences (Space n)
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  refine le_antisymm hu ?_
  rw [← ENNReal.ofReal_one,ENNReal.ofReal_le_iff_le_toReal hf]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and (eventual_cover (Ball n) hε)).exists
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨j,hj⟩ := sphere_in_sequences m
    have h₁ := cover_lower hj hc
    rw [ENNReal.ofReal_le_iff_le_toReal hf] at h₁
    linarith

end TopComb.BallDistance
