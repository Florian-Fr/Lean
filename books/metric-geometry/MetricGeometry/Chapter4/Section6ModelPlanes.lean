module

public import TopComb.ModelSpaces.Overview

/-!
# Chapter 4, Section 6: the `k`-plane and variable curvature bounds

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 127–130: 4.6.1, 4.6.5, 4.6.7.

The `k`-plane is `kPlane k`, the cone with curvature `k` over the unit circle. This is one
definition for all signs of `k`; `definition_4_6_1` shows that it is isometric to the three spaces
of the book. The diameter `R_k` is `π / √k` for `k > 0`. The condition `a + b + c < 2 R_k` is
written as `√k * (a + b + c) < 2 * π`; for `k ≤ 0` it always holds.
-/

@[expose] public section

open Real Set TauCeti TopComb TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.ModelSpaces TopComb.NormalBalls TopComb.Discontinuity TopComb.MetricConvergence
open scoped Topology

namespace MetricGeometry

universe u

/-- The **`k`-plane**. -/
abbrev kPlane (k : ℝ) : Type := KCone k (AngSphere (EuclideanSpace ℝ (Fin 2)))

private theorem rank_plane : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; rfl

private instance : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- **Definition 4.6.1** (p. 127): the `k`-plane is isometric to the Euclidean plane for `k = 0`, to
the sphere with its angular metric multiplied by `1 / √k` for `k > 0`, and to the hyperbolic plane
with the metric multiplied by `1 / √(-k)` for `k < 0`. Here the sphere is the unit sphere of
`ℝ × ℝ²`. -/
theorem definition_4_6_1 :
    Nonempty (kPlane 0 ≃ᵢ EuclideanSpace ℝ (Fin 2)) ∧
      (∀ k > 0, Nonempty (kPlane k ≃ᵢ
        ScaledSpace (1 / √k) (AngSphere (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))) ∧
      ∀ k < 0, Nonempty (kPlane k ≃ᵢ
        ScaledSpace (1 / √(-k)) (HyperbolicSpace (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨⟨KCone.euclideanEquiv _⟩, fun _ hk => ⟨KCone.scaledSphereEquiv _ hk⟩,
    fun _ hk => ⟨KCone.scaledHyperbolicEquiv _ hk⟩⟩

/-- **The diameter `R_k`** (p. 128): it is `π / √k` for `k > 0`, and the `k`-plane is not bounded
for `k ≤ 0`. -/
theorem diam_kPlane (k : ℝ) :
    (0 < k → Metric.diam (univ : Set (kPlane k)) = π / √k) ∧
      (k ≤ 0 → ¬Bornology.IsBounded (univ : Set (kPlane k))) := by
  obtain ⟨x, -⟩ := exists_dist_angSphere_eq (E := EuclideanSpace ℝ (Fin 2))
    (by rw [rank_plane]; norm_num) ⟨le_rfl, pi_pos.le⟩
  have : Nonempty (AngSphere (EuclideanSpace ℝ (Fin 2))) := ⟨x⟩
  exact ⟨fun hk => diam_kCone hk _, fun hk => not_isBounded_kCone hk _⟩

/-- **Triangles in the `k`-plane** (p. 128), existence: positive numbers `a`, `b`, `c` that satisfy
the triangle inequalities and `a + b + c < 2 R_k` are the sides of a triangle in the `k`-plane. -/
theorem exists_triangle_kPlane {k a b c : ℝ} (h₁ : c ≤ a + b) (h₂ : b ≤ a + c) (h₃ : a ≤ b + c)
    (h : √k * (a + b + c) < 2 * π) :
    ∃ x y z : kPlane k, dist x y = a ∧ dist x z = b ∧ dist y z = c := by
  refine hasModelTriangles_kCone k (by rw [rank_plane]; norm_num) a b c ?_
  constructor <;> assumption

/-- **Triangles in the `k`-plane** (p. 128), uniqueness: two triangles with the same sides are
congruent by an isometry of the `k`-plane. -/
theorem triangle_kPlane_unique {k : ℝ} {x y z x' y' z' : kPlane k} (hxy : dist x y = dist x' y')
    (hyz : dist y z = dist y' z') (hxz : dist x z = dist x' z') :
    ∃ F : kPlane k ≃ᵢ kPlane k, F x = x' ∧ F y = y' ∧ F z = z' :=
  exists_isometryEquiv_triangle (isFullyHomogeneous_kCone k) hxy hyz hxz

/-- **The `k`-plane has curvature at most `k` and at least `k` in the large** (pp. 127–129). -/
theorem kPlane_curvature (k : ℝ) : IsGeodesicSpace (kPlane k) ∧ IsCATSpace k (kPlane k) ∧
    IsCBBSpace k (kPlane k) :=
  ⟨isGeodesicSpace_kCone_angSphere k, inferInstance, inferInstance⟩

/-- **Definition 4.6.5** (p. 129): a length space has curvature bounded above (below) if every point
has a neighbourhood that is a space of curvature at most `k` (at least `k`) with its induced length
metric, for a number `k` that may depend on the point. These are the classes
`CurvatureBoundedAbove` and `CurvatureBoundedBelow`. -/
theorem definition_4_6_5 {X : Type u} [MetricSpace X] [IsLengthSpace X] :
    (CurvatureBoundedAbove X ↔ ∀ p : X, ∃ A ∈ 𝓝 p, ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ A)
      (k : ℝ), (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧ CurvatureLE k Y) ∧
    (CurvatureBoundedBelow X ↔ ∀ p : X, ∃ A ∈ 𝓝 p, ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ A)
      (k : ℝ), (∀ y y', edist y y' = intrinsicEDist (e y) (e y')) ∧ CurvatureGE k Y) :=
  ⟨curvatureBoundedAbove_iff, curvatureBoundedBelow_iff⟩

/-- **Exercise 4.6.7** (p. 130): let `k > 0`, and let the triangle condition for curvature at most
`k` (at least `k`) hold for all triangles of perimeter less than `2 R_k`. Then it holds for all
triangles that have a unique comparison triangle, that is, with sides less than `R_k` and perimeter
at most `2 R_k`. Here `x'y'z'` is a comparison triangle in the `k`-plane, and `m'` is the point of
the side `x'y'` that corresponds to `m`. -/
theorem exercise_4_6_7 {X : Type*} [MetricSpace X] {k : ℝ} (hk : 0 < k) {x y z m : X}
    (hm : dist x m + dist m y = dist x y) (hxy : dist x y < π / √k) (hyz : dist y z < π / √k)
    (hzx : dist z x < π / √k) (h : dist x y + dist y z + dist z x ≤ 2 * (π / √k))
    {x' y' z' m' : kPlane k} (exy : dist x' y' = dist x y) (eyz : dist y' z' = dist y z)
    (ezx : dist z' x' = dist z x) (exm : dist x' m' = dist x m) (emy : dist m' y' = dist m y) :
    (IsCATSpace k X → dist z m ≤ dist z' m') ∧ (IsCBBSpace k X → dist z' m' ≤ dist z m) := by
  have hs : 0 < √k := sqrt_pos.2 hk
  rw [lt_div_iff₀' hs] at hxy hyz hzx
  rw [← mul_div_assoc, le_div_iff₀' hs] at h
  have e : dist z' m' = cevianDist k (dist z x) (dist z y) (dist x m) (dist m y) := by
    have hm' : dist x' m' + dist m' y' = dist x' y' := by rw [exm, emy, exy, hm]
    rw [← exy] at hxy h
    rw [← eyz] at hyz h
    rw [← ezx] at hzx h
    rw [← ezx, dist_comm z y, ← eyz, dist_comm y', ← exm, ← emy]
    exact le_antisymm (IsCATSpace.dist_le_of_perimeter_le hk hm' hxy hyz hzx h)
      (IsCBBSpace.le_dist_of_perimeter_le hk hm' hxy hyz hzx h)
  rw [e]
  exact ⟨fun _ => IsCATSpace.dist_le_of_perimeter_le hk hm hxy hyz hzx h,
    fun _ => IsCBBSpace.le_dist_of_perimeter_le hk hm hxy hyz hzx h⟩

end MetricGeometry
