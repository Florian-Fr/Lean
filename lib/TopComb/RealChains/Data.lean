module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TopComb.ChainOpt.Basic

/-!
# The real locus of complexes and its rank strata

The ambient coordinates are the linear maps, with their operator norms.
All norms on these finite-dimensional spaces are equivalent.
The boundary in the last degree is zero.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains


/-- Real coordinate space of dimension b. -/
abbrev Vec (b : ℕ) := Fin b → ℝ

/-- The tuple of all differentials, in increasing order. -/
abbrev Ambient (n : ℕ) (a : ℕ → ℕ) :=
  (i : Fin n) → Vec (a (i.val+1)) →L[ℝ] Vec (a i.val)

variable {n : ℕ} {a r : ℕ → ℕ}

/-- The image of the incoming arrow in each degree. -/
def boundary (d : Ambient n a) (i : Fin (n+1)) : Submodule ℝ (Vec (a i.val)) :=
  if h : i.val < n then (d ⟨i.val,h⟩).toLinearMap.range else ⊥

theorem boundary_eq (d : Ambient n a) (i : Fin n) :
    boundary d i.castSucc = (d i).toLinearMap.range := by
  simp [boundary,i.isLt]

theorem boundary_last (d : Ambient n a) : boundary d (Fin.last n) = ⊥ := by
  simp [boundary]

/-- The chain condition, including the zero image at the right end. -/
def locus (n : ℕ) (a : ℕ → ℕ) : Set (Ambient n a) :=
  {d | ∀ i : Fin n, boundary d i.succ ≤ (d i).toLinearMap.ker}

/-- Ranks of the arrows extended by zero at indices 0 and n+1. -/
def ranks (d : Ambient n a) : ℕ → ℕ
  | 0 => 0
  | j+1 => if h : j ≤ n then finrank ℝ (boundary d ⟨j,by omega⟩) else 0

theorem rank_at (d : Ambient n a) (i : Fin (n+1)) :
    ranks d (i.val+1) = finrank ℝ (boundary d i) := by
  rw [ranks,dite_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem rank_last (d : Ambient n a) : ranks d (n+1) = 0 := by
  refine (rank_at d (Fin.last n)).trans ?_
  erw [boundary_last,finrank_bot]

/-- Chain complexes with the prescribed rank vector. -/
def stratum (n : ℕ) (a r : ℕ → ℕ) : Set (Ambient n a) :=
  {d ∈ locus n a | r 0 = 0 ∧ ∀ i : Fin (n+1), finrank ℝ (boundary d i) = r (i.val+1)}

theorem mem_ranks {d : Ambient n a} (h : d ∈ locus n a) : d ∈ stratum n a (ranks d) :=
  ⟨h,rfl,fun i => (rank_at d i).symm⟩

theorem feasible {d : Ambient n a} (h : d ∈ stratum n a r) : Feasible n a r := by
  refine ⟨h.2.1,(h.2.2 (Fin.last n)).symm.trans ?_,?_⟩
  · rw [boundary_last,finrank_bot]
  intro j hj
  cases j with
  | zero =>
    rw [h.2.1,zero_add,← h.2.2 ⟨0,by omega⟩]
    simpa [Vec] using (boundary d ⟨0,by omega⟩).finrank_le
  | succ j =>
    let i : Fin n := ⟨j,hj⟩
    have ht := (d i).toLinearMap.finrank_range_add_finrank_ker
    rw [← boundary_eq] at ht
    erw [h.2.2 i.castSucc] at ht
    have hi := Submodule.finrank_mono (h.1 i)
    erw [h.2.2 i.succ] at hi
    simp only [Vec,finrank_pi,Fintype.card_fin,Fin.val_castSucc,Fin.val_succ,i] at ht hi
    omega

end TopComb.RealChains
