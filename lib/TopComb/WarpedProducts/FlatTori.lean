module

public import TopComb.MetricGluing.Homogeneous
public import TopComb.AlexandrovSpaces.Spheres
public import TopComb.SplittingTheorem.Splitting
public import Mathlib.Analysis.Complex.Angle
import Mathlib.Tactic.Linarith

/-!
# Flat tori in products of spheres

The product of two circles of length `2π` is locally isometric to the Euclidean plane
(`isFlat_circleProd`). The product of a great circle of the unit sphere of `E` and a great circle of
the unit sphere of `F` is an isometric copy of this torus in the direct product of the spheres
(`torusMap`), and such tori pass through all points (`exists_torusMap_eq`). For example, the direct
product `S² × S²` contains many isometrically embedded flat tori.

The spheres have their angular metrics (`AngSphere`), and the circle is the unit circle of `ℂ`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.6.2.
-/

@[expose] public section

open Set Filter TauCeti TopComb.Discontinuity TopComb.MetricGluing TopComb.LengthSpaces
open scoped Topology Real

noncomputable section

namespace TopComb.WarpedProducts

/-! ### The circle -/

/-- The point of the unit circle with the angle `t`. -/
def circlePoint (t : ℝ) : AngSphere ℂ :=
  AngSphere.ofSphere ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩

theorem dist_circlePoint (s t : ℝ) :
    dist (circlePoint s) (circlePoint t) = |toIocMod Real.two_pi_pos (-π) (s - t)| :=
  Complex.angle_exp_exp s t

theorem dist_circlePoint_of_lt {s t : ℝ} (h : |s - t| < π) :
    dist (circlePoint s) (circlePoint t) = |s - t| := by
  rw [dist_circlePoint, (toIocMod_eq_self _).2]
  have := abs_lt.1 h
  exact ⟨this.1, by linarith⟩

/-- Every point of the circle has an angle that differs from `s` by the distance. -/
theorem exists_circlePoint_eq (u : AngSphere ℂ) (s : ℝ) :
    ∃ t, circlePoint t = u ∧ |t - s| = dist u (circlePoint s) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, circlePoint θ = u := by
    refine ⟨Complex.arg (u : ℂ), AngSphere.ext ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
    rwa [AngSphere.coe_norm, Complex.ofReal_one, one_mul] at h
  refine ⟨s + toIocMod Real.two_pi_pos (-π) (θ - s), ?_, ?_⟩
  · rw [← hθ]
    apply AngSphere.ext
    change Complex.exp _ = Complex.exp _
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (θ - s), ?_⟩
    rw [toIocMod]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · rw [add_sub_cancel_left, ← hθ, dist_circlePoint]

/-! ### The product of two circles -/

/-- The covering map of the plane onto the product of two circles. -/
def torusPoint (w : EuclideanSpace ℝ (Fin 2)) : WithLp 2 (AngSphere ℂ × AngSphere ℂ) :=
  WithLp.toLp 2 (circlePoint (w 0), circlePoint (w 1))

theorem dist_torusPoint {w w' : EuclideanSpace ℝ (Fin 2)} (h0 : |w 0 - w' 0| < π)
    (h1 : |w 1 - w' 1| < π) : dist (torusPoint w) (torusPoint w') = dist w w' := by
  rw [← Real.sqrt_sq (dist_nonneg (x := torusPoint w)), SplittingTheorem.prod_dist_sq,
    EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  change √(dist (circlePoint _) (circlePoint _) ^ 2 + dist (circlePoint _) (circlePoint _) ^ 2) = _
  rw [dist_circlePoint_of_lt h0, dist_circlePoint_of_lt h1]

/-- **The product of two circles is flat**: it is locally isometric to the Euclidean plane. -/
theorem isLocallyIsometricTo_circleProd :
    IsLocallyIsometricTo (WithLp 2 (AngSphere ℂ × AngSphere ℂ)) (EuclideanSpace ℝ (Fin 2)) := by
  intro z
  obtain ⟨s, hs, -⟩ := exists_circlePoint_eq z.fst 0
  obtain ⟨t, ht, -⟩ := exists_circlePoint_eq z.snd 0
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {w | |w 0 - s| < π / 2 ∧ |w 1 - t| < π / 2}
  have hV : IsOpen V := by
    have h (i : Fin 2) (r : ℝ) :
        IsOpen {w : EuclideanSpace ℝ (Fin 2) | |w i - r| < π / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (h 0 s).inter (h 1 t)
  have hG : Isometry fun w : V => torusPoint w := Isometry.of_dist_eq fun w w' => by
    have h (i : Fin 2) (r : ℝ) (h1 : |(w : EuclideanSpace ℝ (Fin 2)) i - r| < π / 2)
        (h2 : |(w' : EuclideanSpace ℝ (Fin 2)) i - r| < π / 2) :
        |(w : EuclideanSpace ℝ (Fin 2)) i - (w' : EuclideanSpace ℝ (Fin 2)) i| < π := by
      rw [abs_lt] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact dist_torusPoint (h 0 s w.2.1 w'.2.1) (h 1 t w.2.2 w'.2.2)
  refine ⟨range fun w : V => torusPoint w, ?_, V, hV, ⟨hG.isometryEquivOnRange.symm⟩⟩
  refine mem_of_superset (Metric.ball_mem_nhds z (half_pos Real.pi_pos)) fun z' hz' => ?_
  rw [Metric.mem_ball] at hz'
  obtain ⟨s', hs', hs''⟩ := exists_circlePoint_eq z'.fst s
  obtain ⟨t', ht', ht''⟩ := exists_circlePoint_eq z'.snd t
  rw [hs] at hs''
  rw [ht] at ht''
  have h := SplittingTheorem.prod_dist_sq z' z
  have h1 : dist z'.fst z.fst ≤ dist z' z :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist z'.snd z.snd)]) dist_nonneg |>.2
  have h2 : dist z'.snd z.snd ≤ dist z' z :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist z'.fst z.fst)]) dist_nonneg |>.2
  refine ⟨⟨!₂[s', t'], ?_, ?_⟩, ?_⟩
  · simpa [hs''] using h1.trans_lt hz'
  · simpa [ht''] using h2.trans_lt hz'
  · change WithLp.toLp 2 (circlePoint s', circlePoint t') = z'
    rw [hs', ht']
    rfl

theorem isFlat_circleProd : IsFlat (WithLp 2 (AngSphere ℂ × AngSphere ℂ)) :=
  ⟨2, isLocallyIsometricTo_circleProd⟩

/-- The product of two circles is a geodesic space. -/
theorem isGeodesicSpace_circleProd : IsGeodesicSpace (WithLp 2 (AngSphere ℂ × AngSphere ℂ)) := by
  have : IsGeodesicSpace (AngSphere ℂ) := AlexandrovSpaces.isGeodesicSpace_angSphere (by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat)
  exact SplittingTheorem.isGeodesicSpace_prod

/-! ### Tori in products of spheres -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The product of the great circles in the planes `i ℂ` and `j ℂ`. -/
def torusMap (i : ℂ →ₗᵢ[ℝ] E) (j : ℂ →ₗᵢ[ℝ] F) (z : WithLp 2 (AngSphere ℂ × AngSphere ℂ)) :
    WithLp 2 (AngSphere E × AngSphere F) :=
  WithLp.toLp 2 (AngSphere.map i z.fst, AngSphere.map j z.snd)

/-- **Flat tori in the product of two spheres**: the map `torusMap i j` is an isometric embedding of
the flat torus. -/
theorem isometry_torusMap (i : ℂ →ₗᵢ[ℝ] E) (j : ℂ →ₗᵢ[ℝ] F) : Isometry (torusMap i j) :=
  Isometry.of_dist_eq fun z z' => by
    rw [← Real.sqrt_sq (dist_nonneg (x := torusMap i j z)), SplittingTheorem.prod_dist_sq,
      ← Real.sqrt_sq (dist_nonneg (x := z)), SplittingTheorem.prod_dist_sq]
    congr 3
    · exact (AngSphere.isometry_map i).dist_eq _ _
    · exact (AngSphere.isometry_map j).dist_eq _ _

/-- The isometric embedding of the plane `ℂ` with the orthonormal vectors `x`, `y` as the images of
`1` and `i`. -/
def planeMap (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) : ℂ →ₗᵢ[ℝ] E where
  toFun z := z.re • x + z.im • y
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  map_smul' c z := by simp [mul_smul]
  norm_map' z := by
    change ‖z.re • x + z.im • y‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, hx, hy,
      inner_smul_left, inner_smul_right, hxy, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]

/-- A great circle through a given point. -/
theorem exists_planeMap_eq (h : 1 < Module.rank ℝ E) (x : AngSphere E) :
    ∃ i : ℂ →ₗᵢ[ℝ] E, AngSphere.map i (circlePoint 0) = x := by
  obtain ⟨y, hy, hxy⟩ : ∃ y : E, ‖y‖ = 1 ∧ inner ℝ (x : E) y = 0 := by
    have h1 : (Submodule.span ℝ {(x : E)})ᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff]
      intro h2
      have h3 := rank_span_le (R := ℝ) {(x : E)}
      rw [h2, rank_top, Cardinal.mk_singleton] at h3
      exact h3.not_gt h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], ?_⟩
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv, mul_zero]
  refine ⟨planeMap x y x.coe_norm hy hxy, AngSphere.ext ?_⟩
  change (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)).re • (x : E) + (Complex.exp _).im • y = x
  simp

/-- **Through every point** of the product of two spheres of positive dimension there is a flat
torus. -/
theorem exists_torusMap_eq (hE : 1 < Module.rank ℝ E) (hF : 1 < Module.rank ℝ F)
    (p : WithLp 2 (AngSphere E × AngSphere F)) :
    ∃ (i : ℂ →ₗᵢ[ℝ] E) (j : ℂ →ₗᵢ[ℝ] F), p ∈ range (torusMap i j) := by
  obtain ⟨i, hi⟩ := exists_planeMap_eq hE p.fst
  obtain ⟨j, hj⟩ := exists_planeMap_eq hF p.snd
  refine ⟨i, j, WithLp.toLp 2 (circlePoint 0, circlePoint 0), ?_⟩
  change WithLp.toLp 2 (AngSphere.map i (circlePoint 0), AngSphere.map j (circlePoint 0)) = p
  rw [hi, hj]
  rfl

end TopComb.WarpedProducts
