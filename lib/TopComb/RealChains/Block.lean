module

public import TopComb.RealChains.Data

/-!
# Graph coordinates on a boundary subspace

An adapted splitting identifies a varying subspace with the graph of
a linear map. The complementary coordinate descends to its quotient.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace TopComb.RealChains

variable {E U W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : E ≃L[ℝ] U × W)

open ContinuousLinearMap

/-- Projection onto the first summand of the splitting. -/
def fstCoord := (fst ℝ U W).comp e.toContinuousLinearMap
/-- Projection along the first summand. -/
def sndCoord := (snd ℝ U W).comp e.toContinuousLinearMap
/-- Inclusion of the second summand. -/
def side := e.symm.toContinuousLinearMap.comp (inr ℝ U W)

variable (t : U →L[ℝ] W)

/-- The graph embedding in the chosen splitting. -/
def graph := e.symm.toContinuousLinearMap.comp (inl ℝ U W + (inr ℝ U W).comp t)

/-- The quotient by the graph, with a fixed target. -/
def residue := sndCoord e - t.comp (fstCoord e)

theorem graph_apply (u : U) : graph e t u = e.symm (u,t u) := by
  apply e.injective
  simp [graph]

theorem fst_graph (u : U) : fstCoord e (graph e t u) = u := by
  simp [fstCoord,graph_apply]

theorem snd_graph (u : U) : sndCoord e (graph e t u) = t u := by
  simp [sndCoord,graph_apply]

theorem cancel (u : U) : residue e t (graph e t u) = 0 := by
  simp [residue,fst_graph,snd_graph]

theorem side_id (w : W) : residue e t (side e w) = w := by
  simp [residue,sndCoord,fstCoord,side]

theorem decompose (x : E) : graph e t (fstCoord e x) + side e (residue e t x) = x := by
  apply e.injective
  simp [side,residue,fstCoord,sndCoord,graph_apply]

theorem graph_dim : finrank ℝ (graph e t).toLinearMap.range = finrank ℝ U :=
  LinearMap.finrank_range_of_inj (show Function.Injective (graph e t) from
    Function.LeftInverse.injective (fst_graph e t))

theorem graph_iff {x : E} : x ∈ (graph e t).toLinearMap.range ↔
    sndCoord e x = t (fstCoord e x) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact (snd_graph e t u).trans (congrArg t (fst_graph e t u)).symm
  intro h
  refine ⟨fstCoord e x,?_⟩
  have hh : residue e t x = 0 := sub_eq_zero.mpr h
  change graph e t (fstCoord e x) = x
  simpa only [hh,map_zero,add_zero] using decompose e t x

end TopComb.RealChains
