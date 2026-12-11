module

public import PaperLib.Combinatorics.Configuration.BorsukUlam
public import TopologicalFLM.Bounds
public import TopComb.Index.Antipodal
public import Mathlib.Topology.TietzeExtension
public import TopComb.Index.Sphere

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Examples Metric
open scoped RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X]

theorem exponential_bound {x n r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) (hx : x ≤ 4*r*Real.log (2*n)^2) :
    Real.exp (Real.sqrt (x/r)/2) / 2 ≤ n := by
  have hlog : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith)
  have h : Real.sqrt (x/r) ≤ 2*Real.log (2*n) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hr).mpr (by nlinarith only [hx])⟩
  have he := Real.exp_le_exp.mpr (show Real.sqrt (x/r)/2 ≤ Real.log (2*n) by linarith)
  rw [Real.exp_log (by positivity)] at he
  linarith

end TopologicalFLM
