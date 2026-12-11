module

public import TopologicalFLM.GrassmannProjective
public import TauCeti.Topology.Grassmannian.DirectSum
public import TopologicalFLM.Detection
public import TopologicalFLM.GeometricPowers
public import TopologicalFLM.UniversalFactor
public import TopComb.Cohomology.Grassmann.Defs

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

theorem complex_grassmannian (h : ComplexGrInput) (k n) (hk : k ≤ n) (e : HomotopyEquiv K.Realization (CGr k n)) :
    Estimates 2 (2*(k*(n-k))) (Fintype.card V) := by
  have : Nonempty (CGr k n) := finiteGrassmannian.nonempty_iff_le.mpr hk
  exact power_bound K e (by decide) (h k n hk)

theorem rescale {r d N D : ℕ} (h : Estimates r d N) {C : ℝ} (hc : 0 < C) (hD : (D:ℝ)*constant r ≤ d*C) :
    Scaled C D N := by
  have hratio := (div_le_div_iff₀ hc (constant_pos r)).mpr hD
  refine ⟨?_,(Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hratio)).trans h.2⟩
  rw [mul_comm];exact (div_le_iff₀ hc).mp (hratio.trans ((div_le_iff₀ (constant_pos r)).mpr (by rw [mul_comm];exact h.1)))

end TopologicalFLM.Geometry
