module

public import TopComb.Geometry.AlmostDisjointTrianglesSeparation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A family of triangles approaching an equilateral triangle

The three types of vertices in Theorem 1.1 of Hexagon 2612.06757v2 approach
(0, √3, 0), (−1, 0, 0) and (1, 0, 0). Take u positive and tending to zero.
The exponents make the product of the slope and the width equal to the depth
on every selected cell. They are all positive, so no inverse powers are needed.
-/

@[expose] public section

noncomputable section

namespace TopComb.AlmostDisjointTriangles

open Filter Topology
open scoped Real EuclideanGeometry

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- A nondegenerate triangle whose three angles are within ε radians of π / 3. -/
def NearEquilateral (ε : ℝ) (A B C : Point) : Prop :=
  ¬ Collinear ℝ ({A, B, C} : Set Point) ∧ |∠ A B C - π / 3| < ε ∧
    |∠ B C A - π / 3| < ε ∧ |∠ C A B - π / 3| < ε

/-- Vertical coordinate of the diagonal vertex. -/
def slope (r t : ℕ) (u : ℝ) : ℝ := u ^ (2 * (r - t) + 1)

/-- The x-coordinate of the column generator in the homogeneous coordinates (w,s,x,z). -/
def width (m k : ℕ) (u : ℝ) : ℝ := u ^ (2 * (m - k) + 1)

/-- Vertical scale of the row, prior to multiplication by u. -/
def depth (m r j : ℕ) (u : ℝ) : ℝ := u ^ (2 * (m + r - (j + r / 2)) + 2)

def apex (r t : ℕ) (u : ℝ) : Point :=
  !₂[0, √3, slope r t u]

def left (m r j : ℕ) (u : ℝ) : Point :=
  !₂[-offset u j, 0, u * depth m r j u]

def right (m k : ℕ) (u : ℝ) : Point :=
  !₂[offset u k / (1 + width m k u), √3 * (width m k u / (1 + width m k u)), 0]

private theorem point_continuous {x y z : ℝ → ℝ} (hx : ContinuousAt x 0)
    (hy : ContinuousAt y 0) (hz : ContinuousAt z 0) :
    ContinuousAt (fun u => (!₂[x u, y u, z u] : Point)) 0 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
    (f := fun u => ![x u, y u, z u]) ?_
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem angle_of_dist_two {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C : E} (hab : dist A B = 2) (hbc : dist B C = 2)
    (hca : dist C A = 2) : ∠ A B C = π / 3 := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  apply Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
  rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
    ← dist_eq_norm_vsub, hab, dist_comm C B, hbc, dist_comm A C, hca, Real.cos_pi_div_three]
  norm_num

private theorem angle_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C : ℝ → E} (ha : ContinuousAt A 0) (hb : ContinuousAt B 0)
    (hc : ContinuousAt C 0) (hab : dist (A 0) (B 0) = 2) (hbc : dist (B 0) (C 0) = 2)
    (hca : dist (C 0) (A 0) = 2) :
    Tendsto (fun u => ∠ (A u) (B u) (C u)) (𝓝 0) (𝓝 (π / 3)) := by
  have h₁ : A 0 ≠ B 0 := dist_ne_zero.mp (by rw [hab]; norm_num)
  have h₂ : C 0 ≠ B 0 := Ne.symm (dist_ne_zero.mp (by rw [hbc]; norm_num))
  rw [← angle_of_dist_two hab hbc hca]
  change ContinuousAt (fun u => ∠ (A u) (B u) (C u)) 0
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  have hd : ‖A 0 -ᵥ B 0‖ * ‖C 0 -ᵥ B 0‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr (mt vsub_eq_zero_iff_eq.mp h₁))
      (norm_ne_zero_iff.mpr (mt vsub_eq_zero_iff_eq.mp h₂))
  fun_prop (disch := exact hd)

private theorem near_of_limits {ε : ℝ} (hε : 0 < ε) {A B C : ℝ → Point}
    (ha : ContinuousAt A 0) (hb : ContinuousAt B 0) (hc : ContinuousAt C 0)
    (hab : dist (A 0) (B 0) = 2) (hbc : dist (B 0) (C 0) = 2) (hca : dist (C 0) (A 0) = 2) :
    ∀ᶠ u in 𝓝 0, NearEquilateral ε (A u) (B u) (C u) := by
  have h₁ := angle_limit ha hb hc hab hbc hca
  have h₂ := angle_limit hb hc ha hbc hca hab
  have h₃ := angle_limit hc ha hb hca hab hbc
  filter_upwards [Metric.tendsto_nhds.mp h₁ ε hε, Metric.tendsto_nhds.mp h₂ ε hε,
    Metric.tendsto_nhds.mp h₃ ε hε, h₁.eventually_ne (show π / 3 ≠ 0 by positivity),
    h₁.eventually_ne (show π / 3 ≠ π by linarith [Real.pi_pos]),
    h₁.eventually_ne (show π / 3 ≠ π / 2 by linarith [Real.pi_pos])] with u h i j nz np nh
  rw [Real.dist_eq] at h i j
  refine ⟨?_, h, i, j⟩
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  rintro (e | e | e | e)
  · exact nh (by rw [e, EuclideanGeometry.angle_self_left])
  · exact nh (by rw [e, EuclideanGeometry.angle_self_right])
  · exact nz e
  · exact np e

/-- Each triangle in the array converges to an equilateral triangle as u tends to zero.
This gives the angle condition of Theorem 1.1 of Hexagon 2612.06757v2. -/
theorem eventually_near {ε : ℝ} (hε : 0 < ε) (m r t j k : ℕ) :
    ∀ᶠ u in 𝓝 0, NearEquilateral ε (apex r t u) (left m r j u) (right m k u) := by
  have ha : ContinuousAt (apex r t) 0 := by
    unfold apex slope
    apply point_continuous <;> fun_prop
  have hb : ContinuousAt (left m r j) 0 := by
    unfold left offset depth
    apply point_continuous <;> fun_prop
  have hc : ContinuousAt (right m k) 0 := by
    unfold right offset width
    apply point_continuous <;> fun_prop (disch := simp)
  apply near_of_limits hε ha hb hc
  all_goals
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    norm_num [apex, left, right, slope, width, depth, offset, Real.dist_eq,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end TopComb.AlmostDisjointTriangles
