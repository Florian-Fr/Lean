module

public import TopComb.RealChains.Block

/-!
# Local parameters for tuples of differentials

Each arrow factors through the quotient by one graph and the
inclusion of the preceding graph.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains


/-- Boundary coordinates in degree i. -/
abbrev I (r : ℕ → ℕ) (i : ℕ) := Vec (r (i+1))

/-- Complementary coordinates in degree i. -/
abbrev W (a r : ℕ → ℕ) (i : ℕ) := Vec (a i - r (i+1))

/-- Splittings of the graded vector space. -/
abbrev Axes (n : ℕ) (a r : ℕ → ℕ) :=
  (i : Fin (n+1)) → Vec (a i.val) ≃L[ℝ] I r i.val × W a r i.val

/-- A graph for each boundary. -/
abbrev Slopes (n : ℕ) (a r : ℕ → ℕ) :=
  (i : Fin (n+1)) → I r i.val →L[ℝ] W a r i.val

/-- Blocks representing the quotient-to-image maps. -/
abbrev Blocks (n : ℕ) (a r : ℕ → ℕ) :=
  (i : Fin n) → W a r (i.val+1) →L[ℝ] I r i.val

/-- Parameters for a rank stratum. -/
abbrev Param (n : ℕ) (a r : ℕ → ℕ) := Slopes n a r × Blocks n a r

/-- Fixed columns used to test surjectivity on a chart. -/
abbrev Columns (n : ℕ) (a r : ℕ → ℕ) :=
  (i : Fin n) → I r i.val →L[ℝ] W a r (i.val+1)

variable {n : ℕ} {a r : ℕ → ℕ}

variable (e : Axes n a r) (d : Ambient n a) (z : Param n a r)

/-- The polynomial parametrization of the differentials. -/
def pack : Ambient n a := fun i =>
  (graph (e i.castSucc) (z.1 i.castSucc)).comp
    ((z.2 i).comp (residue (e i.succ) (z.1 i.succ)))

/-- The linear part of the inverse chart. -/
def blocks : Blocks n a r := fun i =>
  (fstCoord (e i.castSucc)).comp ((d i).comp (side (e i.succ)))

theorem pack_apply (i : Fin n) (x : Vec (a (i.val+1))) :
    pack e z i x = graph (e i.castSucc) (z.1 i.castSucc)
      (z.2 i (residue (e i.succ) (z.1 i.succ) x)) := rfl

theorem blocks_pack : blocks e (pack e z) = z.2 := by
  funext i
  apply ContinuousLinearMap.ext
  intro w
  simp only [blocks,ContinuousLinearMap.comp_apply,pack_apply,side_id,fst_graph]

theorem differentiable_pack : Differentiable ℝ (pack e) := by
  unfold pack graph residue
  fun_prop

theorem differentiable_blocks : Differentiable ℝ (blocks e) := by
  unfold blocks
  fun_prop

end TopComb.RealChains
