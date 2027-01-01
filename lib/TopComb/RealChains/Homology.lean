module

public import TopComb.RealChains.Data

/-!
# Betti numbers of a tuple of differentials

Identify each numerical Betti number with the dimension of the
quotient of cycles by boundaries.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {n : ℕ} {a r : ℕ → ℕ}

variable (d : Ambient n a)

/-- The kernel of the outgoing arrow, with zero outgoing arrow in degree zero. -/
def cycles (i : Fin (n+1)) : Submodule ℝ (Vec (a i.val)) :=
  Fin.cases ⊤ (fun j => (d j).toLinearMap.ker) i

theorem included (hd : d ∈ locus n a) (i : Fin (n+1)) :
    boundary d i ≤ cycles d i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_top
  exact hd j

theorem cycle_dim (i : Fin (n+1)) :
    finrank ℝ (cycles d i) + ranks d i.val = a i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change finrank ℝ (⊤ : Submodule ℝ (Vec (a 0))) + 0 = a 0
    simp [Vec]
  have ht := (d j).toLinearMap.finrank_range_add_finrank_ker
  rw [← boundary_eq] at ht
  erw [← rank_at d j.castSucc] at ht
  rw [add_comm]
  change ranks d (j.val+1) + finrank ℝ (d j).toLinearMap.ker = a (j.val+1)
  simpa [Vec] using ht

/-- The homology quotient. The chain condition ensures that its denominator
is isomorphic to the boundary subspace. -/
abbrev homology (i : Fin (n+1)) :=
  (cycles d i) ⧸ (boundary d i).comap (cycles d i).subtype

theorem homology_dim (hd : d ∈ locus n a) (i : Fin (n+1)) :
    finrank ℝ (homology d i) = betti a (ranks d) i.val := by
  have hh := ((boundary d i).comap (cycles d i).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (included d hd i)).finrank_eq] at hh
  change finrank ℝ (homology d i) + finrank ℝ (boundary d i) = _ at hh
  have hc := cycle_dim d i
  rw [betti,rank_at]
  omega

end TopComb.RealChains
