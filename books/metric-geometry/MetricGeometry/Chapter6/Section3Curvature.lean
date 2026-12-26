module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TopComb.RiemannianMetrics.ConstantCurvature
public import TopComb.RiemannianMetrics.SectionalCurvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Chapter 6, Section 3: the curvature tensor and the sectional curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 6.3.3, pp. 224–225.

The curvature operator of the book is `R(X, Y)Z = ∇_Y ∇_X Z - ∇_X ∇_Y Z` for coordinate fields `X`
and `Y`. The library operator `curvatureTensor x u v w` has the opposite sign, so that `R(X, Y)Z` at
`x` is `curvatureTensor x Y X Z` (`definition_curvatureOperator`), and
`K(X, Y) = ⟪R(X, Y)X, Y⟫` is the same number in both conventions. For arbitrary vector fields the
operator contains the additional term `∇_[X, Y] Z`, which vanishes if `X` and `Y` commute. The area
of a parallelogram is entered through its square `‖X‖² ‖Y‖² - ⟪X, Y⟫²`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics VectorField
open scoped ContDiff Manifold Topology UpperHalfPlane

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I Ω
local notation "R" => CovariantDerivative.curvatureTensor (leviCivitaConnection I Ω)

/-- **The curvature operator** (p. 224): for coordinate fields `X`, `Y` of a map `φ` and a field `Z`
along `φ`, `∇_Y ∇_X Z - ∇_X ∇_Y Z = R(X, Y)Z`, where the right-hand side is a trilinear function of
the values of `X`, `Y` and `Z` at the point. -/
theorem definition_curvatureOperator {φ : ℝ → ℝ → Ω} {Z : ∀ x y, TangentSpace I (φ x y)} {x y : ℝ}
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (φ z.1 z.2) (Z z.1 z.2)) (x, y)) :
    alongCurve ∇ (φ x) (fun s ↦ alongCurve ∇ (fun r ↦ φ r s) (fun r ↦ Z r s) x) y -
        alongCurve ∇ (fun r ↦ φ r y) (fun r ↦ alongCurve ∇ (φ r) (Z r) y) x =
      R (φ x y) (curveVelocity I (φ x) y) (curveVelocity I (fun r ↦ φ r y) x) (Z x y) := by
  rw [curvatureTensor_antisymm, LinearMap.neg_apply,
    ← alongCurve_alongCurve_sub_alongCurve_alongCurve _ hZ, neg_sub]

section Fields

variable {X Y Z : Π x : Ω, TangentSpace I x} {f : Ω → ℝ} {p : Ω}

/-- The curvature operator for vector fields that commute at `p`. -/
theorem curvatureOperator_of_mlieBracket_eq_zero (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hXY : mlieBracket I X Y p = 0) :
    ∇ (fun y ↦ ∇ Z y (X y)) p (Y p) - ∇ (fun y ↦ ∇ Z y (Y y)) p (X p) = R p (Y p) (X p) (Z p) := by
  rw [curvatureTensor_antisymm, LinearMap.neg_apply, curvatureTensor_apply _ p hX hY hZ,
    curvatureOperator_apply, hXY, map_zero, sub_zero, neg_sub]

omit [T2Space Ω] in
/-- **Exercise 6.3.7 (1)** (p. 224): for commuting fields `X`, `Y` and a smooth function `f`,
`∇_X ∇_Y (f Z) - ∇_Y ∇_X (f Z) = f (∇_X ∇_Y Z - ∇_Y ∇_X Z)`. -/
theorem exercise_6_3_7_1 (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hXY : mlieBracket I X Y p = 0) :
    ∇ (fun y ↦ ∇ (f • Z) y (Y y)) p (X p) - ∇ (fun y ↦ ∇ (f • Z) y (X y)) p (Y p) =
      f p • (∇ (fun y ↦ ∇ Z y (Y y)) p (X p) - ∇ (fun y ↦ ∇ Z y (X y)) p (Y p)) := by
  have h := congrFun (curvatureOperator_smul_section (cov := ∇) hf hX hY hZ) p
  rw [Pi.smul_apply', curvatureOperator_apply, curvatureOperator_apply, hXY, map_zero, map_zero,
    sub_zero, sub_zero] at h
  exact h

omit [T2Space Ω] in
/-- **Exercise 6.3.7 (2)** (p. 224): for commuting fields `X`, `Y` and a smooth function `f`,
`∇_X ∇_(f Y) Z - ∇_(f Y) ∇_X Z = f (∇_X ∇_Y Z - ∇_Y ∇_X Z) + (X f) ∇_Y Z`. The last term is the
covariant derivative in the direction of the field `[X, f Y] = (X f) Y`. -/
theorem exercise_6_3_7_2 (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hXY : mlieBracket I X Y p = 0) :
    ∇ (fun y ↦ ∇ Z y ((f • Y) y)) p (X p) - ∇ (fun y ↦ ∇ Z y (X y)) p ((f • Y) p) =
      f p • (∇ (fun y ↦ ∇ Z y (Y y)) p (X p) - ∇ (fun y ↦ ∇ Z y (X y)) p (Y p)) +
        mvfderiv I f p (X p) • ∇ Z p (Y p) := by
  have h := congrFun (curvatureOperator_smul_second (cov := ∇) (X := X) hf hY hZ) p
  rw [Pi.smul_apply', curvatureOperator_apply, curvatureOperator_apply, hXY, map_zero, sub_zero,
    mlieBracket_smul_right (hf.mdifferentiable (by simp) p) (hY.mdifferentiable (by simp) p), hXY,
    smul_zero, add_zero, map_smul] at h
  rw [← h, sub_add_cancel]

omit [T2Space Ω] in
/-- **Exercise 6.3.7 (2)** (p. 224) for the curvature operator of arbitrary vector fields,
`R(X, Y)Z = ∇_Y ∇_X Z - ∇_X ∇_Y Z + ∇_[X, Y] Z`: it is linear over the smooth functions in the
second argument. The library operator is `-R(X, Y)Z`. -/
theorem exercise_6_3_7_2_curvatureOperator (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    curvatureOperator ∇ X (f • Y) Z = f • curvatureOperator ∇ X Y Z :=
  curvatureOperator_smul_second hf hY hZ

/-- **Exercise 6.3.9** (p. 224): the curvature operator of three smooth vector fields vanishes at
`p` if one of the fields vanishes at `p`. -/
theorem exercise_6_3_9_1 (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (h : X p = 0 ∨ Y p = 0 ∨ Z p = 0) : curvatureOperator ∇ X Y Z p = 0 := by
  rw [← curvatureTensor_apply _ p hX hY hZ]
  rcases h with h | h | h <;> simp [h]

/-- **Exercise 6.3.9** (p. 224): `R(X, Y)Z` at `p` depends only on the values of the three vector
fields at `p`. -/
theorem exercise_6_3_9_2 {X' Y' Z' : Π x : Ω, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hX' : CMDiff ∞ (T% X')) (hY' : CMDiff ∞ (T% Y'))
    (hZ' : CMDiff ∞ (T% Z')) (h1 : X p = X' p) (h2 : Y p = Y' p) (h3 : Z p = Z' p) :
    curvatureOperator ∇ X Y Z p = curvatureOperator ∇ X' Y' Z' p :=
  curvatureOperator_congr hX hX' hY hY' hZ hZ' h1 h2 h3

end Fields

section Tensor

variable {p : Ω}

/-- **Exercise 6.3.8 (1)** (p. 224): `R(X, Y)Z = -R(Y, X)Z` and `R(X, X)Z = 0`. -/
theorem exercise_6_3_8_1 (X Y Z : TangentSpace I p) :
    R p Y X Z = -R p X Y Z ∧ R p X X Z = 0 := by
  constructor
  · rw [curvatureTensor_antisymm, LinearMap.neg_apply]
  · rw [curvatureTensor_self, LinearMap.zero_apply]

/-- **Exercise 6.3.8 (2)** (p. 224): `⟪R(X, Y)Z, W⟫ = ⟪R(Z, W)X, Y⟫`. -/
theorem exercise_6_3_8_2 (X Y Z W : TangentSpace I p) :
    inner ℝ (R p Y X Z) W = inner ℝ (R p W Z X) Y := by
  rw [curvatureTensor_antisymm, curvatureTensor_antisymm _ _ W Z, LinearMap.neg_apply,
    LinearMap.neg_apply, inner_neg_left, inner_neg_left,
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_swap_pairs
      (torsion_leviCivitaConnection_eq_zero I)]

/-- **The sectional curvature** (pp. 224–225): for all tangent vectors, `K(X, Y) = ⟪R(X, Y)X, Y⟫` is
the product of the sectional curvature `K_σ` of the library and the square of the area of the
parallelogram spanned by `X` and `Y`. In particular, `K_σ = K(X, Y)` if this area is `1`. -/
theorem definition_sectionalCurvature (X Y : TangentSpace I p) :
    inner ℝ (R p Y X X) Y =
        (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) p X Y *
          (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) ∧
      (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2 = 1 →
        (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) p X Y =
          inner ℝ (R p Y X X) Y) := by
  have h : inner ℝ (R p Y X X) Y =
      (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) p X Y *
        (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) := by
    rw [inner_curvatureTensor_eq_sectionalCurvature_mul,
      (isMetricCompatible_leviCivitaConnection I).sectionalCurvature_comm, real_inner_comm X Y]
    ring
  exact ⟨h, fun h1 ↦ by rw [h, h1, mul_one]⟩

/-- **Exercise 6.3.14** (p. 225): `K(X, Y) = K(X₁, Y₁)` if the parallelograms spanned by `X, Y` and
by `X₁, Y₁` have equal areas and belong to the same plane. -/
theorem exercise_6_3_14 {X Y X₁ Y₁ : TangentSpace I p} (hX : X₁ ∈ Submodule.span ℝ {X, Y})
    (hY : Y₁ ∈ Submodule.span ℝ {X, Y})
    (h : ‖X₁‖ ^ 2 * ‖Y₁‖ ^ 2 - inner ℝ X₁ Y₁ ^ 2 = ‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) :
    inner ℝ (R p Y₁ X₁ X₁) Y₁ = inner ℝ (R p Y X X) Y := by
  rw [Set.pair_comm] at hX hY
  refine inner_curvatureTensor_eq_of_mem_span p hY hX ?_
  rw [real_inner_comm X₁, real_inner_comm X]
  linarith

/-- **Exercise 6.3.10** (p. 224): in dimension two `K(X, Y)` depends only on the area of the
parallelogram spanned by `X` and `Y`; more precisely, it is the product of the square of the area
and a number `K` that depends only on the point. -/
theorem exercise_6_3_10 (hdim : Module.finrank ℝ E = 2) (p : Ω) :
    (∃ K : ℝ, ∀ X Y : TangentSpace I p,
      inner ℝ (R p Y X X) Y = K * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2)) ∧
    ∀ X Y X₁ Y₁ : TangentSpace I p,
      ‖X₁‖ ^ 2 * ‖Y₁‖ ^ 2 - inner ℝ X₁ Y₁ ^ 2 = ‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2 →
        inner ℝ (R p Y₁ X₁ X₁) Y₁ = inner ℝ (R p Y X X) Y := by
  obtain ⟨K, hK⟩ := (∇).exists_curvatureTensor_eq_smul_inner_sub_of_finrank_eq_two
    (isMetricCompatible_leviCivitaConnection I) (x := p) hdim
  have h (X Y : TangentSpace I p) :
      inner ℝ (R p Y X X) Y = K * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) := by
    rw [hK, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm X Y]
    ring
  exact ⟨⟨K, h⟩, fun X Y X₁ Y₁ h1 ↦ by rw [h, h, h1]⟩

/-- **Exercise 6.3.13** (p. 225): let `X` and `Y` be orthonormal vectors on a surface, and let `J`
be the rotation through `π / 2` from `X` to `Y`. Then `R(X, Y)Z` is the vector `|K| Z` rotated by
`J` if `K ≥ 0` and rotated in the opposite direction if `K ≤ 0`, where `K` is the curvature. -/
theorem exercise_6_3_13 (hdim : Module.finrank ℝ E = 2) {X Y : TangentSpace I p}
    (h : Orthonormal ℝ ![X, Y]) :
    ∃ J : TangentSpace I p →ₗᵢ[ℝ] TangentSpace I p, J X = Y ∧ J Y = -X ∧
      (∀ Z, inner ℝ (J Z) Z = (0 : ℝ)) ∧
      ∀ Z, (0 ≤ inner ℝ (R p Y X X) Y → R p Y X Z = J (|inner ℝ (R p Y X X) Y| • Z)) ∧
        (inner ℝ (R p Y X X) Y ≤ 0 → R p Y X Z = -J (|inner ℝ (R p Y X X) Y| • Z)) := by
  have hX : ‖X‖ = 1 := h.1 0
  have hY : ‖Y‖ = 1 := h.1 1
  have hXY : inner ℝ X Y = (0 : ℝ) := h.2 (i := 0) (j := 1) (by decide)
  have hYX : inner ℝ Y X = (0 : ℝ) := by rw [real_inner_comm, hXY]
  have hXX : inner ℝ X X = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hX, one_pow]
  have hYY : inner ℝ Y Y = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hY, one_pow]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I p) := by
    rw [Fintype.card_fin]; exact hdim.symm
  let b := basisOfOrthonormalOfCardEqFinrank h hcard
  have hb : ⇑b = ![X, Y] := coe_basisOfOrthonormalOfCardEqFinrank h hcard
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p) :=
    b.toOrthonormalBasis (by rw [hb]; exact h)
  have he : ⇑e = ![X, Y] := by rw [Module.Basis.coe_toOrthonormalBasis, hb]
  have hnorm (Z : TangentSpace I p) : ‖Z‖ ^ 2 = inner ℝ X Z ^ 2 + inner ℝ Y Z ^ 2 := by
    have := e.sum_sq_norm_inner_right Z
    rw [Fin.sum_univ_two, he] at this
    simpa using this.symm
  let J₀ : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    (innerₗ (TangentSpace I p) X).smulRight Y - (innerₗ (TangentSpace I p) Y).smulRight X
  have hJ₀ (Z : TangentSpace I p) : J₀ Z = (inner ℝ X Z : ℝ) • Y - (inner ℝ Y Z : ℝ) • X := rfl
  let J : TangentSpace I p →ₗᵢ[ℝ] TangentSpace I p :=
    { J₀ with
      norm_map' := fun Z ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [hnorm Z, ← real_inner_self_eq_norm_sq]
        change inner ℝ (J₀ Z) (J₀ Z) = _
        rw [hJ₀]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          hXY, hYX, hXX, hYY]
        ring }
  have hJ (Z : TangentSpace I p) : J Z = (inner ℝ X Z : ℝ) • Y - (inner ℝ Y Z : ℝ) • X := rfl
  obtain ⟨K, hK⟩ := (∇).exists_curvatureTensor_eq_smul_inner_sub_of_finrank_eq_two
    (isMetricCompatible_leviCivitaConnection I) (x := p) hdim
  have hK' : inner ℝ (R p Y X X) Y = K := by
    rw [hK, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hXX,
      hYY, hYX, hXY]
    ring
  refine ⟨J, ?_, ?_, fun Z ↦ ?_, fun Z ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · rw [hJ, hXX, hYX, one_smul, zero_smul, sub_zero]
  · rw [hJ, hXY, hYY, one_smul, zero_smul, zero_sub]
  · rw [hJ, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  · rw [abs_of_nonneg h0, hK', hK, map_smul, hJ]
  · rw [abs_of_nonpos h0, hK', hK, neg_smul, map_neg, neg_neg, map_smul, hJ]

/-- **Exercise 6.3.13, higher dimensions** (p. 225): for orthonormal vectors `X`, `Y` of a plane `σ`
in a tangent space of any dimension, and for `Z` and `W` in `σ`, the component of `R(X, Y)Z` in the
direction `W` is `K_σ ⟪J Z, W⟫`, where `J Z = ⟪X, Z⟫ Y - ⟪Y, Z⟫ X` is the rotation of the plane `σ`
through `π / 2`. If all sectional curvatures at `p` are equal to `k`, then
`R(X, Y)Z = k (⟪X, Z⟫ Y - ⟪Y, Z⟫ X)` for all `Z`: the vector `Z` is projected orthogonally to `σ`,
rotated and multiplied by `k`. -/
theorem exercise_6_3_13_general {X Y : TangentSpace I p} (h : Orthonormal ℝ ![X, Y]) :
    (∀ Z ∈ Submodule.span ℝ {X, Y}, ∀ W ∈ Submodule.span ℝ {X, Y}, inner ℝ (R p Y X Z) W =
      inner ℝ (R p Y X X) Y * inner ℝ ((inner ℝ X Z : ℝ) • Y - (inner ℝ Y Z : ℝ) • X) W) ∧
    ∀ k : ℝ, (∇).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) p k →
      ∀ Z, R p Y X Z = k • ((inner ℝ X Z : ℝ) • Y - (inner ℝ Y Z : ℝ) • X) := by
  have hX : ‖X‖ = 1 := h.1 0
  have hY : ‖Y‖ = 1 := h.1 1
  have hXY : inner ℝ X Y = (0 : ℝ) := h.2 (i := 0) (j := 1) (by decide)
  have hYX : inner ℝ Y X = (0 : ℝ) := by rw [real_inner_comm, hXY]
  have hXX : inner ℝ X X = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hX, one_pow]
  have hYY : inner ℝ Y Y = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hY, one_pow]
  have hskew (w z : TangentSpace I p) : inner ℝ (R p Y X w) z = -inner ℝ (R p Y X z) w := by
    rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg p Y X w z,
      real_inner_comm]
  have h1 : inner ℝ (R p Y X X) X = (0 : ℝ) := by linarith [hskew X X]
  have h2 : inner ℝ (R p Y X Y) Y = (0 : ℝ) := by linarith [hskew Y Y]
  refine ⟨fun Z hZ W hW ↦ ?_, fun k hk Z ↦
    hk.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I) Y X Z⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hZ
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hW
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, hXX, hYY, hXY, hYX, h1, h2, hskew Y X]
  ring

omit [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] in
/-- **Exercise 6.3.11** (p. 225): if the metric coefficients are multiplied by `c²`, then the
curvature is divided by `c²`. This holds for the sectional curvatures in every dimension. -/
theorem exercise_6_3_11
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : Ω ↦ TangentSpace I x)) {c : ℝ} (hc : 0 < c)
    (X Y : TangentSpace I p) :
    (letI : RiemannianBundle (fun x : Ω ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ pow_pos hc 2).toRiemannianMetric⟩;
      (leviCivitaConnection I Ω).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p X Y) =
    (letI : RiemannianBundle (fun x : Ω ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      (leviCivitaConnection I Ω).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p X Y) / c ^ 2 := by
  rw [g.sectionalCurvature_leviCivitaConnection_rescale_const (pow_pos hc 2), div_eq_inv_mul]

end Tensor

section Polar

variable {φ : ℝ × ℝ → Ω} {z : ℝ × ℝ}

/-- **Exercise 6.3.12, spheres** (p. 225): in coordinates with the coefficients (5.8) of the polar
coordinates of the sphere of radius `r`, namely `E = 1`, `F = 0`, `G = r² sin² (x / r)`, the
curvature is `1 / r²`. -/
theorem exercise_6_3_12_sphere (hdim : Module.finrank ℝ E = 2) {r : ℝ} (hr : 0 < r)
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 φ z) (hinj : Function.Injective (coordVector I φ z))
    (hE : ∀ᶠ w in 𝓝 z, coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 z, coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 z, coeffG I φ w = r ^ 2 * Real.sin (w.1 / r) ^ 2) :
    (∇).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) (φ z) (1 / r ^ 2) := by
  have h0 : Real.sin (z.1 / r) ≠ 0 := fun h ↦ by
    have := coeffG_pos hinj
    rw [hG.self_of_nhds, h] at this
    simp at this
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x / r) (1 / r) x := (hasDerivAt_id x).div_const r
  have h := hasSectionalCurvatureAt_of_coeffG_eq_sq hdim (g := fun x ↦ r * Real.sin (x / r))
    (g' := fun x ↦ r * (Real.cos (x / r) * (1 / r))) hφ hinj hE hF
    (hG.mono fun w hw ↦ by rw [hw, mul_pow])
    (.of_forall fun x ↦ (hd x).sin.const_mul r) (((hd z.1).cos.mul_const (1 / r)).const_mul r)
  convert h using 1
  field_simp

/-- **Exercise 6.3.12, hyperbolic planes** (p. 225): in coordinates with the coefficients (5.9) of
the polar coordinates of the hyperbolic plane of curvature `k < 0`, namely `E = 1`, `F = 0`,
`G = sinh² (√-k x) / (-k)`, the curvature is `k`. -/
theorem exercise_6_3_12_hyperbolic (hdim : Module.finrank ℝ E = 2) {k : ℝ} (hk : k < 0)
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 φ z) (hinj : Function.Injective (coordVector I φ z))
    (hE : ∀ᶠ w in 𝓝 z, coeffE I φ w = 1) (hF : ∀ᶠ w in 𝓝 z, coeffF I φ w = 0)
    (hG : ∀ᶠ w in 𝓝 z, coeffG I φ w = Real.sinh (√(-k) * w.1) ^ 2 / (-k)) :
    (∇).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) (φ z) k := by
  have hs : 0 < √(-k) := Real.sqrt_pos.2 (neg_pos.2 hk)
  have hs2 : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_pos.2 hk).le
  have h0 : Real.sinh (√(-k) * z.1) ≠ 0 := fun h ↦ by
    have := coeffG_pos hinj
    rw [hG.self_of_nhds, h] at this
    simp at this
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ √(-k) * x) (√(-k)) x := by
    simpa using (hasDerivAt_id x).const_mul √(-k)
  have h := hasSectionalCurvatureAt_of_coeffG_eq_sq hdim
    (g := fun x ↦ Real.sinh (√(-k) * x) / √(-k))
    (g' := fun x ↦ Real.cosh (√(-k) * x) * √(-k) / √(-k)) hφ hinj hE hF
    (hG.mono fun w hw ↦ by rw [hw, div_pow, hs2])
    (.of_forall fun x ↦ (hd x).sinh.div_const _) (((hd z.1).cosh.mul_const _).div_const _)
  convert h using 1
  field_simp
  linarith

end Polar

section Models

open scoped TauCeti

/-- **Exercise 6.3.12** (p. 225) for the models: the sphere of radius `r` in a
three-dimensional Euclidean space `V` has the curvature `1 / r²`, and the hyperbolic plane, the
upper half-plane with the metric `(dx² + dy²) / y²`, has the curvature `-1`. The metric of the
sphere of radius `r` is transported to the unit sphere by `p ↦ r p`. -/
theorem exercise_6_3_12 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2 + 1)] :
    (∀ (r : ℝ) (hr : 0 < r),
      letI : RiemannianBundle (fun x : Metric.sphere (0 : V) 1 ↦
          TangentSpace (𝓡 2) x) := ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
      (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : V) 1)).HasConstantSectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 2)) (r ^ 2)⁻¹) ∧
      (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1) :=
  ⟨fun _ hr ↦ hasConstantSectionalCurvature_sphereRoundMetricOfRadius hr,
    UpperHalfPlane.hasConstantSectionalCurvature⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Exercise 6.3.16** (p. 225) for a product of two Riemannian manifolds with the curvatures `k`
and `l` at the points `p.1` and `p.2`: if a plane `σ` is spanned by the orthonormal vectors `X` and
`Y`, then `K_σ = k A₁² + l A₂²`, where `A₁` and `A₂` are the areas of the projections of the square
spanned by `X` and `Y` to the two factors. -/
theorem exercise_6_3_16 {p : Ω × N} {k l : ℝ}
    (hk : (∇).HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) p.1 k)
    (hl : (leviCivitaConnection J N).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J) p.2 l) {X Y : TangentSpace (I.prod J) p}
    (h : Orthonormal ℝ ![X, Y]) :
    (leviCivitaConnection (I.prod J) (Ω × N)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p X Y =
      k * (‖(tangentSpaceProdEquiv p X).1‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).1‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).1 (tangentSpaceProdEquiv p Y).1 ^ 2) +
      l * (‖(tangentSpaceProdEquiv p X).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).2‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).2 (tangentSpaceProdEquiv p Y).2 ^ 2) := by
  rw [sectionalCurvature_eq_of_orthonormal _ _ _ _ _ h, inner_curvatureTensor_prod hk hl]

/-- **Exercise 6.3.16** (p. 225): the sectional curvature of the plane of the orthonormal vectors
`X` and `Y` is `A₁² + A₂²` in the product of two unit spheres, `-A₂²` in the product of the
Euclidean and the hyperbolic plane and `A₁² - A₂²` in the product of the unit sphere and the
hyperbolic plane, where `A₁` and `A₂` are the areas of the projections of the square spanned by `X`
and `Y`. -/
theorem exercise_6_3_16_models (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2 + 1)] :
    (∀ (p : Metric.sphere (0 : V) 1 ×
          Metric.sphere (0 : V) 1)
        (X Y : TangentSpace ((𝓡 2).prod (𝓡 2)) p), Orthonormal ℝ ![X, Y] →
      (leviCivitaConnection ((𝓡 2).prod (𝓡 2)) (Metric.sphere (0 : V) 1 ×
          Metric.sphere (0 : V) 1)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection _) p X Y =
      (‖(tangentSpaceProdEquiv p X).1‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).1‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).1 (tangentSpaceProdEquiv p Y).1 ^ 2) +
      (‖(tangentSpaceProdEquiv p X).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).2‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).2 (tangentSpaceProdEquiv p Y).2 ^ 2)) ∧
    (∀ (p : EuclideanSpace ℝ (Fin 2) × ℍ)
        (X Y : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℂ)) p), Orthonormal ℝ ![X, Y] →
      (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, ℂ))
          (EuclideanSpace ℝ (Fin 2) × ℍ)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection _) p X Y =
      -(‖(tangentSpaceProdEquiv p X).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).2‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).2 (tangentSpaceProdEquiv p Y).2 ^ 2)) ∧
    (∀ (p : Metric.sphere (0 : V) 1 × ℍ)
        (X Y : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℂ)) p), Orthonormal ℝ ![X, Y] →
      (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, ℂ))
          (Metric.sphere (0 : V) 1 × ℍ)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection _) p X Y =
      (‖(tangentSpaceProdEquiv p X).1‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).1‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).1 (tangentSpaceProdEquiv p Y).1 ^ 2) -
      (‖(tangentSpaceProdEquiv p X).2‖ ^ 2 * ‖(tangentSpaceProdEquiv p Y).2‖ ^ 2 -
        inner ℝ (tangentSpaceProdEquiv p X).2 (tangentSpaceProdEquiv p Y).2 ^ 2)) := by
  have hS := hasConstantSectionalCurvature_sphere (E := V) (n := 2)
  have hH := UpperHalfPlane.hasConstantSectionalCurvature
  have hE (x : EuclideanSpace ℝ (Fin 2)) :
      (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x 0 :=
    hasSectionalCurvatureAt_of_curvatureTensor_eq_smul_inner_sub _ _ _ _ fun w u v ↦ by
      rw [curvatureTensor_leviCivitaConnection_model_space]
      simp
  refine ⟨fun p X Y h ↦ ?_, fun p X Y h ↦ ?_, fun p X Y h ↦ ?_⟩
  · rw [exercise_6_3_16 (hS.hasSectionalCurvatureAt p.1) (hS.hasSectionalCurvatureAt p.2) h,
      one_mul, one_mul]
  · rw [exercise_6_3_16 (hE p.1) (hH.hasSectionalCurvatureAt p.2) h, zero_mul,
      zero_add, neg_one_mul]
  · rw [exercise_6_3_16 (hS.hasSectionalCurvatureAt p.1) (hH.hasSectionalCurvatureAt p.2) h,
      one_mul, neg_one_mul, ← sub_eq_add_neg]

end Models

end MetricGeometry
