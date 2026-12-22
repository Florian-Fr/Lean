module

public import NormedGH.Line
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# The integer lattice in the sup norm

Theorem 9.5 and Corollary 9.6 of Ivanov, Mikhailov and Tuzhilin,
*Gromov–Hausdorff geometry of metric trees* (arXiv:2412.18888), obtained here as consequences
of Theorem 1.1 of arXiv:2607.18447 (`theorem_1_1_general`).
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ENNReal

namespace NormedGH

/-- Integer coordinates in sup-norm space. -/
def integerLattice (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ range (Int.cast : ℤ → ℝ)}

theorem integerLattice_closed (n : ℕ) : IsClosed (integerLattice n) := by
  have heq : integerLattice n =
      ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [integerLattice]
  rw [heq]
  exact isClosed_iInter fun i ↦ Real.isClosed_range_intCast.preimage (continuous_apply i)

/-- Theorem 9.5. The Gromov–Hausdorff distance to the integer lattice equals its
Hausdorff distance to the ambient space. -/
theorem ivanov_mikhailov_tuzhilin_9_5 (n : ℕ) :
    correspondenceEGHDist (integerLattice n) (Fin n → ℝ) =
      hausdorffEDist (integerLattice n) univ :=
  theorem_1_1_general _

private theorem integerLattice_upper (n : ℕ) :
    hausdorffEDist (integerLattice n) univ ≤ ENNReal.ofReal (1 / 2) := by
  refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, mem_univ _, by simp⟩) fun x _ ↦ ?_
  refine ⟨fun i ↦ ↑(round (x i)), fun _ ↦ mem_range_self _, ?_⟩
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff (by norm_num)).mpr fun i ↦ ?_)
  rw [Real.dist_eq]
  exact abs_sub_round (x i)

/-- The common distance in Theorem 9.5 is `1/2` in every positive dimension. -/
theorem integerLattice_dist {n : ℕ} (hn : 0 < n) :
    correspondenceEGHDist (integerLattice n) (Fin n → ℝ) = ENNReal.ofReal (1 / 2) := by
  rw [ivanov_mikhailov_tuzhilin_9_5]
  refine le_antisymm (integerLattice_upper n) ?_
  rw [hausdorffEDist_comm]
  let x : Fin n → ℝ := fun _ ↦ 1 / 2
  let i : Fin n := ⟨0, hn⟩
  apply le_trans _ (infEDist_le_hausdorffEDist_of_mem (mem_univ x))
  rw [le_infEDist]
  intro y hy
  obtain ⟨z, hz⟩ := hy i
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (dist_le_pi_dist x y i)
  rw [Real.dist_eq, ← hz]
  apply le_trans _ (round_le _ _)
  norm_num [x, round_eq]

/-- Corollary 9.6. The closed neighborhoods of the integer lattice trace a shortest
curve to the whole sup-norm space. -/
theorem ivanov_mikhailov_tuzhilin_9_6 (n : ℕ) :
    neighborhoodPath (integerLattice n) 0 = integerLattice n ∧
    neighborhoodPath (integerLattice n) 1 = univ ∧
    (∀ t, (neighborhoodPath (integerLattice n) t).Nonempty ∧
          IsClosed (neighborhoodPath (integerLattice n) t)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      correspondenceEGHDist (neighborhoodPath (integerLattice n) s)
        (neighborhoodPath (integerLattice n) t) =
          ENNReal.ofReal |s - t| * correspondenceEGHDist (integerLattice n) (Fin n → ℝ) := by
  have heq := ivanov_mikhailov_tuzhilin_9_5 n
  have hD := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heq.le.trans (integerLattice_upper n))
  have hne : (integerLattice n).Nonempty :=
    ⟨fun _ ↦ ↑(0 : ℤ), fun _ ↦ mem_range_self _⟩
  exact ⟨neighborhoodPath_zero (integerLattice_closed n), neighborhoodPath_one heq hD,
    fun _ ↦ ⟨hne.mono (self_subset_cthickening _), isClosed_cthickening⟩,
    fun _ hs _ ht ↦ (neighborhoodPath_dist heq (integerLattice_closed n) hD hs ht).1⟩

end NormedGH
