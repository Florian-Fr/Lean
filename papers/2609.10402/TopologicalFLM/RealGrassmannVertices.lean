module

public import TopComb.Cohomology.Grassmann.RealPower
public import TopologicalFLM.GrassmannHeight
public import TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.Grassmann.RealDegreeFour

/-! The real Grassmannian vertex inequalities in unrestricted rank and
corank. A complex flag test supplies the quadratic range of the degree-four
power. The orientation cover handles the small ranks. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open CategoryTheory ContinuousMap TauCeti Postnikov IntegralCup Isotropic

/-- Both inequalities of the paper for finite simplicial homotopy models
of every ordinary real Grassmannian, with the original constant. -/
theorem real_grassmannian_vertices_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (k n : ℕ) (hk : k≤n) (e : HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) := by
  by_cases small : min k (n-k)<64
  · exact real_grassmannian_bounded_rank K k n hk (by omega) e
  have : Nonempty (RGr k n) := finiteGrassmannian.nonempty_iff_le.mpr hk
  have h := power_bound K e (by decide : 0<4) (real_grassmannian_degree_four_powers ℚ k n hk)
  have hc := constant_pos 4
  apply rescale h (by positivity)
  have bound := area_le k (n-k) (by omega) (by omega)
  have H := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr bound) hc.le
  push_cast at H ⊢
  linarith

end TopologicalFLM.Geometry
