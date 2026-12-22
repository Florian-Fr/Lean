module

public import GHRTopology.TwoTwo
public import TopComb.MassPartition.Atomic

/-!
# Eight-partitions of finite point sets

The open-orthant bound in F. F. Yao, D. P. Dobkin, H. Edelsbrunner and M. S. Paterson,
*Partitioning Space for Range Queries*, SIAM J. Comput. 18 (1989), 371–384,
doi:10.1137/0218025, follows from Corollary 4.5 of arXiv:1502.02975.
The formulation counts each strict sign pattern and allows repeated point locations.
-/

@[expose] public section

open TopComb.MassPartition
open scoped Classical

namespace GHRTopology

/-- The strict octant estimate of *Partitioning Space for Range Queries*
(doi:10.1137/0218025). For any `n` labeled points in three-space there are
three affine planes such that each of the eight strict sign patterns occurs
at most `⌊n/8⌋` times. Points on the planes are counted in no open octant. -/
theorem discrete_octants {n : ℕ} (p : Fin n → E 3) :
    ∃ (u : Fin 3 → E 3) (a : Fin 3 → ℝ), (∀ i, u i ≠ 0) ∧
      ∀ β, 8 * (Finset.univ.filter (fun i => p i ∈ affineOrthant u a β)).card ≤ n := by
  have h := massEquipartPropK_massDelta (j := 1) (k := 3) le_rfl
  rw [corollary_4_5] at h
  obtain ⟨u, a, hu, hle⟩ := h.discrete le_rfl (n := fun _ => n) (fun _ => p)
  exact ⟨u, a, hu, hle 0⟩

end GHRTopology
