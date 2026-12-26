module

public import TopComb.HyperbolicPlane.SphericalTriangles
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The area of convex spherical polygons

Let `E` be a Euclidean space of dimension `3` and `ω` an alternating form on `E`, which fixes an
orientation. A convex polygon on the unit sphere `AngSphere E` has vertices `p 0, …, p (n - 1)`,
`n ≥ 3`, in counterclockwise order: every vertex except `p i` and `p (i + 1)` lies strictly to the
left of the great circle from `p i` to `p (i + 1)`. The polygon is the intersection of the closed
half spheres on the left of its sides.

## Main definitions and results

* `IsConvexSphericalPolygon ω p`, `sphericalPolygon ω p`.
* `IsConvexSphericalPolygon.gaussBonnet`: on the sphere of curvature `k = 1 / c²` the area `S` and
  the angles of a convex polygon with `n` vertices satisfy `k S = ∑ αᵢ - (n - 2) π`.
* `IsConvexSphericalPolygon.sphericalPolygon_eq_sphericalTriangle`: for `n = 3` the polygon is the
  spherical triangle.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Exercise 5.3.33.
-/

@[expose] public section

open Set MeasureTheory Measure Module InnerProductGeometry TopComb.Discontinuity
  TopComb.MetricConvergence TopComb.MetricVolume
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace TopComb.HyperbolicPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Alternating forms in dimension three -/

section Form

variable (hE : finrank ℝ E = 3) (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ)
include hE

private theorem exists_coordinates : ∃ (e : Basis (Fin 3) ℝ E) (c : ℝ), ∀ x y z : E,
    ω ![x, y, z] = c * (e.repr x 0 * (e.repr y 1 * e.repr z 2 - e.repr y 2 * e.repr z 1) -
      e.repr x 1 * (e.repr y 0 * e.repr z 2 - e.repr y 2 * e.repr z 0) +
      e.repr x 2 * (e.repr y 0 * e.repr z 1 - e.repr y 1 * e.repr z 0)) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let e := finBasisOfFinrankEq ℝ E hE
  refine ⟨e, ω e, fun x y z ↦ ?_⟩
  conv_lhs => rw [ω.eq_smul_basis_det e]
  rw [_root_.smul_apply, smul_eq_mul, Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem form_rotate (x y z : E) : ω ![y, z, x] = ω ![x, y, z] := by
  obtain ⟨e, c, h⟩ := exists_coordinates hE ω
  rw [h, h]; ring

private theorem form_swap (x y z : E) : ω ![y, x, z] = -ω ![x, y, z] := by
  obtain ⟨e, c, h⟩ := exists_coordinates hE ω
  rw [h, h]; ring

private theorem form_self (x y : E) : ω ![x, y, x] = 0 ∧ ω ![x, y, y] = 0 := by
  obtain ⟨e, c, h⟩ := exists_coordinates hE ω
  constructor <;> rw [h] <;> ring

private theorem form_combination (x y u v w : E) (a b c : ℝ) :
    ω ![x, y, a • u + b • v + c • w] =
      a * ω ![x, y, u] + b * ω ![x, y, v] + c * ω ![x, y, w] := by
  obtain ⟨e, d, h⟩ := exists_coordinates hE ω
  simp only [h, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Cramer's rule. -/
private theorem form_smul_eq (u v w x : E) : ω ![u, v, w] • x =
    ω ![v, w, x] • u + ω ![w, u, x] • v + ω ![u, v, x] • w := by
  obtain ⟨e, d, h⟩ := exists_coordinates hE ω
  refine e.ext_elem fun i ↦ ?_
  simp only [h, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem form_plucker (u a j k l : E) : ω ![u, a, k] * ω ![u, j, l] =
    ω ![u, a, j] * ω ![u, k, l] + ω ![u, a, l] * ω ![u, j, k] := by
  obtain ⟨e, d, h⟩ := exists_coordinates hE ω
  simp only [h]
  ring

/-- The angle at `z` is additive for a direction `u` between `a` and `b`. -/
private theorem sphericalAngle_add {z a b u : E} (hz : ‖z‖ = 1) (h1 : 0 < ω ![z, a, b])
    (h2 : 0 < ω ![z, a, u]) (h3 : 0 < ω ![z, u, b]) :
    sphericalAngle z a b = sphericalAngle z a u + sphericalAngle z u b := by
  have hadd (α β γ : ℝ) (x y : E) : orthogonalPart z (α • z + β • x + γ • y) =
      β • orthogonalPart z x + γ • orthogonalPart z y := by
    simp only [orthogonalPart, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hz]
    module
  have h0 : orthogonalPart z u ≠ 0 := by
    intro h
    have h4 : u = ⟪z, u⟫ • z + (0 : ℝ) • z + (0 : ℝ) • z := by
      rw [zero_smul, add_zero, add_zero]
      exact sub_eq_zero.1 h
    rw [h4, form_combination hE, (form_self hE ω z a).1] at h2
    simp at h2
  have h5 : u = (ω ![a, b, u] / ω ![z, a, b]) • z + (ω ![z, u, b] / ω ![z, a, b]) • a +
      (ω ![z, a, u] / ω ![z, a, b]) • b := by
    have h6 := form_smul_eq hE ω z a b u
    rw [show ω ![b, z, u] = ω ![z, u, b] from (form_rotate hE ω b z u).symm] at h6
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, ← smul_add,
      ← smul_add, ← h6, inv_smul_smul₀ h1.ne']
  refine angle_eq_angle_add_add_angle_add_of_mem_span h0 ?_
  rw [Submodule.mem_span_pair]
  refine ⟨⟨_, (div_pos h3 h1).le⟩, ⟨_, (div_pos h2 h1).le⟩, ?_⟩
  conv_rhs => rw [h5, hadd]
  rfl

end Form

/-! ### Convex polygons -/

/-- The points `p 0, …, p (n - 1)` of the unit sphere are the **vertices of a convex polygon** in
counterclockwise order with respect to the orientation given by the alternating form `ω`: `n ≥ 3`,
and every vertex except `p i` and `p (i + 1)` lies strictly to the left of the great circle from
`p i` to `p (i + 1)`. -/
structure IsConvexSphericalPolygon (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) {n : ℕ} [NeZero n]
    (p : Fin n → AngSphere E) : Prop where
  /-- A polygon has at least three vertices. -/
  three_le : 3 ≤ n
  /-- Every vertex off a side lies strictly to the left of it. -/
  pos : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < ω ![(p i : E), (p (i + 1) : E), (p j : E)]

/-- The **convex spherical polygon** with the vertices `p i`: the points of the sphere that lie on
the left of all sides, or on them. -/
def sphericalPolygon (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) {n : ℕ} [NeZero n] (p : Fin n → AngSphere E) :
    Set (AngSphere E) :=
  {x | ∀ i, 0 ≤ ω ![(p i : E), (p (i + 1) : E), (x : E)]}

/-! ### Induction on the number of vertices -/

section Induction

variable {ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ} {q : ℕ → AngSphere E}

/-- Every three of the points `q 0, …, q (m + 2)` are positively oriented. -/
private def Positive (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (q : ℕ → AngSphere E) (m : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k < m + 3 → 0 < ω ![(q i : E), (q j : E), (q k : E)]

private def region (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (q : ℕ → AngSphere E) (m : ℕ) : Set (AngSphere E) :=
  {x | (∀ i < m + 2, 0 ≤ ω ![(q i : E), (q (i + 1) : E), (x : E)]) ∧
    0 ≤ ω ![(q (m + 2) : E), (q 0 : E), (x : E)]}

private def angleSum (q : ℕ → AngSphere E) (m : ℕ) : ℝ :=
  sphericalAngle (q 0 : E) (q (m + 2)) (q 1) +
    ∑ i ∈ Finset.range (m + 1), sphericalAngle (q (i + 1) : E) (q i) (q (i + 2)) +
    sphericalAngle (q (m + 2) : E) (q (m + 1)) (q 0)

private theorem Positive.mono {m : ℕ} (h : Positive ω q (m + 1)) : Positive ω q m :=
  fun i j k hij hjk hk ↦ h i j k hij hjk (by omega)

private theorem mem_sphericalTriangle_of_form (hE : finrank ℝ E = 3) {u v w x : AngSphere E}
    (h : 0 < ω ![(u : E), (v : E), (w : E)]) (h1 : 0 ≤ ω ![(v : E), (w : E), (x : E)])
    (h2 : 0 ≤ ω ![(w : E), (u : E), (x : E)]) (h3 : 0 ≤ ω ![(u : E), (v : E), (x : E)]) :
    x ∈ sphericalTriangle u v w := by
  refine ⟨_, _, _, div_nonneg h1 h.le, div_nonneg h2 h.le, div_nonneg h3 h.le, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, ← smul_add,
    ← smul_add, ← form_smul_eq hE ω, inv_smul_smul₀ h.ne']

private theorem form_nonneg_of_mem_sphericalTriangle (hE : finrank ℝ E = 3)
    {u v w x : AngSphere E} (hx : x ∈ sphericalTriangle u v w) {y z : E}
    (h1 : 0 ≤ ω ![y, z, (u : E)]) (h2 : 0 ≤ ω ![y, z, (v : E)]) (h3 : 0 ≤ ω ![y, z, (w : E)]) :
    0 ≤ ω ![y, z, (x : E)] := by
  obtain ⟨a, b, c, ha, hb, hc, hx⟩ := hx
  rw [hx, form_combination hE]
  positivity

private theorem region_zero (hE : finrank ℝ E = 3) (h : Positive ω q 0) :
    region ω q 0 = sphericalTriangle (q 0) (q 1) (q 2) := by
  have h0 : 0 < ω ![(q 0 : E), (q 1 : E), (q 2 : E)] := h 0 1 2 (by omega) (by omega) (by omega)
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact mem_sphericalTriangle_of_form hE h0 (h1 1 (by omega)) h2 (h1 0 (by omega))
  · intro hx
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact form_nonneg_of_mem_sphericalTriangle hE hx (form_self hE ω _ _).1.ge
          (form_self hE ω _ _).2.ge h0.le
      · exact form_nonneg_of_mem_sphericalTriangle hE hx (by rw [form_rotate hE ω]; exact h0.le)
          (form_self hE ω _ _).1.ge (form_self hE ω _ _).2.ge
    · exact form_nonneg_of_mem_sphericalTriangle hE hx (form_self hE ω _ _).2.ge
        (by rw [← form_rotate hE ω]; exact h0.le) (form_self hE ω _ _).1.ge

private theorem form_last_pos {m : ℕ} (h : Positive ω q (m + 1)) :
    0 < ω ![(q 0 : E), (q (m + 2) : E), (q (m + 3) : E)] :=
  h 0 (m + 2) (m + 3) (by omega) (by omega) (by omega)

private theorem region_subset {m : ℕ} (hE : finrank ℝ E = 3)
    (h : Positive ω q (m + 1)) :
    region ω q m ⊆ region ω q (m + 1) := by
  rintro x ⟨h1, h2⟩
  have hT := form_last_pos h
  -- `x = a q₀ + b q_{m+2} + c q_{m+3}` up to the positive factor
  have hx := form_smul_eq hE ω (q 0 : E) (q (m + 2)) (q (m + 3)) x
  have hc : ω ![(q 0 : E), (q (m + 2) : E), (x : E)] ≤ 0 := by
    rw [form_swap hE ω]; linarith
  have key (y z : E) : ω ![(q 0 : E), (q (m + 2) : E), (q (m + 3) : E)] * ω ![y, z, (x : E)] =
      ω ![(q (m + 2) : E), (q (m + 3) : E), (x : E)] * ω ![y, z, (q 0 : E)] +
        ω ![(q (m + 3) : E), (q 0 : E), (x : E)] * ω ![y, z, (q (m + 2) : E)] +
        ω ![(q 0 : E), (q (m + 2) : E), (x : E)] * ω ![y, z, (q (m + 3) : E)] := by
    rw [← form_combination hE ω, ← hx]
    have := form_combination hE ω y z x x x (ω ![(q 0 : E), (q (m + 2) : E), (q (m + 3) : E)]) 0 0
    simpa using this.symm
  have ha : 0 ≤ ω ![(q (m + 2) : E), (q (m + 3) : E), (x : E)] := by
    have h3 := key (q (m + 1)) (q (m + 2))
    have h4 := h1 (m + 1) (by omega)
    have h5 : 0 < ω ![(q (m + 1) : E), (q (m + 2) : E), (q 0 : E)] := by
      rw [form_rotate hE ω]
      exact h 0 (m + 1) (m + 2) (by omega) (by omega) (by omega)
    have h6 := h (m + 1) (m + 2) (m + 3) (by omega) (by omega) (by omega)
    rw [(form_self hE ω _ _).2, mul_zero, add_zero] at h3
    by_contra hn
    nlinarith [mul_nonneg hT.le h4, mul_pos_of_neg_of_neg (not_le.1 hn) (neg_lt_zero.2 h5),
      mul_nonneg (neg_nonneg.2 hc) h6.le]
  have hb : 0 ≤ ω ![(q (m + 3) : E), (q 0 : E), (x : E)] := by
    have h3 := key (q 0) (q 1)
    have h4 := h1 0 (by omega)
    have h5 := h 0 1 (m + 2) (by omega) (by omega) (by omega)
    have h6 := h 0 1 (m + 3) (by omega) (by omega) (by omega)
    rw [(form_self hE ω _ _).1, mul_zero, zero_add] at h3
    by_contra hn
    nlinarith [mul_nonneg hT.le h4, mul_pos_of_neg_of_neg (not_le.1 hn) (neg_lt_zero.2 h5),
      mul_nonneg (neg_nonneg.2 hc) h6.le]
  refine ⟨fun i hi ↦ ?_, hb⟩
  rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with hi | rfl
  · exact h1 i hi
  · exact ha

private theorem form_side_nonneg {m : ℕ} (hE : finrank ℝ E = 3)
    (h : Positive ω q (m + 1)) {i k : ℕ} (hi : i < m + 3) (hk : k < m + 4) :
    0 ≤ ω ![(q i : E), (q (i + 1) : E), (q k : E)] := by
  rcases lt_trichotomy k i with hki | rfl | hki
  · rw [form_rotate hE ω]
    exact (h k i (i + 1) hki (by omega) (by omega)).le
  · exact (form_self hE ω _ _).1.ge
  · obtain rfl | hki : k = i + 1 ∨ i + 1 < k := by omega
    · exact (form_self hE ω _ _).2.ge
    · exact (h i (i + 1) k (by omega) hki (by omega)).le

private theorem region_succ {m : ℕ} (hE : finrank ℝ E = 3)
    (h : Positive ω q (m + 1)) : region ω q (m + 1) =
    region ω q m ∪ sphericalTriangle (q 0) (q (m + 2)) (q (m + 3)) := by
  have hT := form_last_pos h
  refine Subset.antisymm ?_ (union_subset (region_subset hE h) ?_)
  · rintro x ⟨h1, h2⟩
    rcases le_total 0 (ω ![(q (m + 2) : E), (q 0 : E), (x : E)]) with h3 | h3
    · exact .inl ⟨fun i hi ↦ h1 i (by omega), h3⟩
    · refine .inr (mem_sphericalTriangle_of_form hE hT (h1 (m + 2) (by omega)) h2 ?_)
      rw [form_swap hE ω]
      linarith
  · intro x hx
    refine ⟨fun i hi ↦ form_nonneg_of_mem_sphericalTriangle hE hx
      (form_side_nonneg hE h hi (by omega)) (form_side_nonneg hE h hi (by omega))
      (form_side_nonneg hE h hi (by omega)), ?_⟩
    exact form_nonneg_of_mem_sphericalTriangle hE hx (form_self hE ω _ _).2.ge
      (by rw [← form_rotate hE ω]; exact hT.le) (form_self hE ω _ _).1.ge

private theorem angleSum_succ {m : ℕ} (hE : finrank ℝ E = 3)
    (h : Positive ω q (m + 1)) : angleSum q (m + 1) = angleSum q m +
    (sphericalAngle (q 0 : E) (q (m + 2)) (q (m + 3)) +
      sphericalAngle (q (m + 2) : E) (q (m + 3)) (q 0) +
      sphericalAngle (q (m + 3) : E) (q 0) (q (m + 2))) := by
  have h1 : sphericalAngle (q 0 : E) (q 1) (q (m + 3)) =
      sphericalAngle (q 0 : E) (q 1) (q (m + 2)) +
        sphericalAngle (q 0 : E) (q (m + 2)) (q (m + 3)) :=
    sphericalAngle_add hE ω (q 0).coe_norm (h 0 1 (m + 3) (by omega) (by omega) (by omega))
      (h 0 1 (m + 2) (by omega) (by omega) (by omega)) (form_last_pos h)
  have h2 : sphericalAngle (q (m + 2) : E) (q (m + 3)) (q (m + 1)) =
      sphericalAngle (q (m + 2) : E) (q (m + 3)) (q 0) +
        sphericalAngle (q (m + 2) : E) (q 0) (q (m + 1)) := by
    refine sphericalAngle_add hE ω (q (m + 2)).coe_norm ?_ ?_ ?_
    · rw [form_rotate hE ω]
      exact h (m + 1) (m + 2) (m + 3) (by omega) (by omega) (by omega)
    · rw [form_rotate hE ω]
      exact form_last_pos h
    · rw [← form_rotate hE ω]
      exact h 0 (m + 1) (m + 2) (by omega) (by omega) (by omega)
  rw [angleSum, angleSum, Finset.sum_range_succ _ (m + 1), sphericalAngle_comm (q 0 : E) _ (q 1),
    sphericalAngle_comm (q (m + 2) : E) (q (m + 1)) (q 0),
    sphericalAngle_comm (q 0 : E) (q (m + 2)) (q 1), sphericalAngle_comm (q (m + 1 + 1) : E),
    sphericalAngle_comm (q (m + 1 + 2) : E)]
  change sphericalAngle (q 0 : E) (q 1) (q (m + 3)) + (_ +
    sphericalAngle (q (m + 2) : E) (q (m + 3)) (q (m + 1))) +
      sphericalAngle (q (m + 3) : E) (q 0) (q (m + 2)) = _
  rw [h1, h2]
  ring

/-! ### The area -/

private theorem measure_arc [FiniteDimensional ℝ E] {u v : AngSphere E}
    (h : LinearIndependent ℝ ![(u : E), (v : E)]) :
    μHE[2] {x : AngSphere E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (x : E) = a • (u : E) + b • (v : E)} =
      0 := by
  borelize E
  have h0 (t : ℝ) : (1 - t) • (u : E) + t • (v : E) ≠ 0 := by
    intro h1
    have h2 := LinearIndependent.pair_iff.1 h _ _ h1
    linarith [h2.1, h2.2]
  let f : ℝ → E := fun t ↦ ‖(1 - t) • (u : E) + t • (v : E)‖⁻¹ • ((1 - t) • (u : E) + t • (v : E))
  have hf : ContDiff ℝ 1 f := by
    have h1 : ContDiff ℝ 1 fun t : ℝ ↦ (1 - t) • (u : E) + t • (v : E) := by fun_prop
    exact ((h1.norm ℝ h0).inv fun t ↦ norm_ne_zero_iff.2 (h0 t)).smul h1
  rw [euclideanHausdorffMeasure_angSphere]
  refine measure_mono_null (t := range f) ?_ ?_
  · rintro _ ⟨x, ⟨a, b, ha, hb, hx⟩, rfl⟩
    have hx1 : ‖(x : E)‖ = 1 := x.coe_norm
    have hab : 0 < a + b := by
      refine (add_nonneg ha hb).lt_of_ne fun h1 ↦ ?_
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [hx, ha0, hb0, zero_smul, zero_smul, add_zero, norm_zero] at hx1
      exact zero_ne_one hx1
    have h1 : (1 - b / (a + b)) • (u : E) + (b / (a + b)) • (v : E) = (a + b)⁻¹ • (x : E) := by
      rw [hx, smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp
      ring
    refine ⟨b / (a + b), ?_⟩
    simp only [f]
    rw [h1, norm_smul, hx1, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hab, inv_inv,
      smul_inv_smul₀ hab.ne']
  · have h1 : dimH (range f) < ((2 : ℝ≥0) : ℝ≥0∞) := by
      refine (hf.differentiable one_ne_zero).dimH_range_le.trans_lt ?_
      rw [finrank_self]
      norm_num
    have h2 := hausdorffMeasure_of_dimH_lt h1
    rw [euclideanHausdorffMeasure_def, smul_apply]
    have h3 : μH[((2 : ℕ) : ℝ)] (range f) = 0 := by simpa using h2
    rw [h3, smul_zero]

private theorem linearIndependent_of_form {u v w : E} (h : 0 < ω ![u, v, w]) :
    LinearIndependent ℝ ![u, v, w] := by
  by_contra hn
  exact h.ne' (ω.map_linearDependent _ hn)

private theorem isClosed_region (hE : finrank ℝ E = 3) (m : ℕ) : IsClosed (region ω q m) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hc (y z : E) : Continuous fun x : AngSphere E ↦ ω ![y, z, (x : E)] := by
    obtain ⟨e, c, h⟩ := exists_coordinates hE ω
    have h1 (i : Fin 3) : Continuous fun x : AngSphere E ↦ e.repr (x : E) i :=
      ((Finsupp.lapply i ∘ₗ e.repr.toLinearMap).continuous_of_finiteDimensional).comp
        (continuous_subtype_val.comp AngSphere.homeomorph.continuous)
    simp only [h]
    fun_prop
  have h1 : region ω q m = (⋂ i, ⋂ (_ : i < m + 2),
      {x : AngSphere E | 0 ≤ ω ![(q i : E), (q (i + 1) : E), (x : E)]}) ∩
      {x | 0 ≤ ω ![(q (m + 2) : E), (q 0 : E), (x : E)]} := by
    ext x
    simp [region]
  rw [h1]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (hc _ _)).inter (isClosed_le continuous_const (hc _ _))

private theorem measure_region (hE : finrank ℝ E = 3) (m : ℕ) (h : Positive ω q m) :
    μHE[2] (region ω q m) = ENNReal.ofReal (angleSum q m - (m + 1) * Real.pi) ∧
      0 ≤ angleSum q m - (m + 1) * Real.pi := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  borelize E
  induction m with
  | zero =>
    have h1 := linearIndependent_of_form (h 0 1 2 (by omega) (by omega) (by omega))
    have h2 : angleSum q 0 - ((0 : ℕ) + 1) * Real.pi = sphericalAngle (q 0 : E) (q 1) (q 2) +
        sphericalAngle (q 1 : E) (q 2) (q 0) + sphericalAngle (q 2 : E) (q 0) (q 1) - Real.pi := by
      rw [angleSum, Finset.sum_range_one, sphericalAngle_comm (q 0 : E) (q 1),
        sphericalAngle_comm (q 1 : E) (q 2), sphericalAngle_comm (q 2 : E) (q 0)]
      simp only [zero_add, Nat.cast_zero, one_mul]
    rw [h2, region_zero hE h]
    exact ⟨euclideanHausdorffMeasure_sphericalTriangle hE h1,
      sub_nonneg.2 (pi_le_sphericalAngle_add_add hE h1)⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih h.mono
    have hT := form_last_pos h
    have h1 := linearIndependent_of_form hT
    have h2 := pi_le_sphericalAngle_add_add hE h1
    have h3 : angleSum q (m + 1) - ((m + 1 : ℕ) + 1) * Real.pi =
        (angleSum q m - (m + 1) * Real.pi) +
          (sphericalAngle (q 0 : E) (q (m + 2)) (q (m + 3)) +
            sphericalAngle (q (m + 2) : E) (q (m + 3)) (q 0) +
            sphericalAngle (q (m + 3) : E) (q 0) (q (m + 2)) - Real.pi) := by
      rw [angleSum_succ hE h]
      push_cast
      ring
    refine ⟨?_, by rw [h3]; exact add_nonneg ih2 (sub_nonneg.2 h2)⟩
    have h4 : AEDisjoint (μHE[2] : Measure (AngSphere E))
        (sphericalTriangle (q 0) (q (m + 2)) (q (m + 3))) (region ω q m) := by
      have h5 : LinearIndependent ℝ ![(q 0 : E), (q (m + 2) : E)] := by
        have h6 := h1.comp ![(0 : Fin 3), 1] (by decide)
        convert h6 using 1
        funext i
        fin_cases i <;> rfl
      refine measure_mono_null ?_ (measure_arc h5)
      rintro x ⟨⟨a, b, c, ha, hb, hc, hx⟩, -, h6⟩
      refine ⟨a, b, ha, hb, ?_⟩
      have h7 : ω ![(q (m + 2) : E), (q 0 : E), (q (m + 3) : E)] < 0 := by
        rw [form_swap hE ω]; linarith
      have h8 := form_combination hE ω (q (m + 2) : E) (q 0) (q 0) (q (m + 2)) (q (m + 3)) a b c
      rw [← hx, (form_self hE ω _ _).1, (form_self hE ω _ _).2, mul_zero, mul_zero, zero_add,
        zero_add] at h8
      have h9 : c = 0 := by
        by_contra hn
        have := mul_neg_of_pos_of_neg (lt_of_le_of_ne hc (Ne.symm hn)) h7
        linarith
      rw [hx, h9, zero_smul, add_zero]
    rw [region_succ hE h, union_comm,
      measure_union₀ (isClosed_region hE m).measurableSet.nullMeasurableSet h4, ih1,
      euclideanHausdorffMeasure_sphericalTriangle hE h1, h3, add_comm,
      ← ENNReal.ofReal_add ih2 (sub_nonneg.2 h2)]

end Induction

/-! ### The Gauss–Bonnet formula -/

namespace IsConvexSphericalPolygon

variable {ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ}

section Cyclic

variable {m : ℕ} {p : Fin (m + 3) → AngSphere E}

private def cyc (p : Fin (m + 3) → AngSphere E) (i : ℕ) : AngSphere E := p (Fin.ofNat (m + 3) i)

private theorem ofNat_succ (i : ℕ) :
    Fin.ofNat (m + 3) (i + 1) = Fin.ofNat (m + 3) i + 1 := by
  ext
  simp [Fin.val_add]

omit [InnerProductSpace ℝ E] in
private theorem cyc_add (p : Fin (m + 3) → AngSphere E) (i : ℕ) :
    cyc p (i + (m + 3)) = cyc p i := by
  simp [cyc, Fin.ofNat]

omit [InnerProductSpace ℝ E] in
private theorem cyc_val (p : Fin (m + 3) → AngSphere E) (i : Fin (m + 3)) :
    cyc p i = p i := by
  simp [cyc]

omit [InnerProductSpace ℝ E] in
private theorem cyc_val_succ (p : Fin (m + 3) → AngSphere E) (i : Fin (m + 3)) :
    cyc p (i + 1) = p (i + 1) := by
  rw [cyc, ofNat_succ]
  simp

omit [InnerProductSpace ℝ E] in
private theorem cyc_val_pred (p : Fin (m + 3) → AngSphere E) (i : Fin (m + 3)) :
    cyc p (i + (m + 2)) = p (i - 1) := by
  rw [cyc]
  congr 1
  rw [eq_sub_iff_add_eq, ← ofNat_succ]
  ext
  simp [add_assoc, Nat.mod_eq_of_lt i.isLt]

private theorem form_cyc_pos (h : IsConvexSphericalPolygon ω p) (i d : ℕ) (hd : 2 ≤ d)
    (hd' : d < m + 3) : 0 < ω ![(cyc p i : E), (cyc p (i + 1) : E), (cyc p (i + d) : E)] := by
  have key (e : ℕ) (he : 0 < e) (he' : e < m + 3) (j : ℕ) :
      Fin.ofNat (m + 3) (j + e) ≠ Fin.ofNat (m + 3) j := by
    intro h1
    have h2 : (j + e) ≡ j + 0 [MOD m + 3] := congrArg Fin.val h1
    have h3 := (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' j h2))
    exact absurd (Nat.le_of_dvd he h3) (by omega)
  have h1 := h.pos (Fin.ofNat (m + 3) i) (Fin.ofNat (m + 3) (i + d)) (key d (by omega) hd' i) (by
    rw [← ofNat_succ, show i + d = i + 1 + (d - 1) by omega]
    exact key (d - 1) (by omega) (by omega) (i + 1))
  rwa [← ofNat_succ] at h1

private theorem positive_cyc (hE : finrank ℝ E = 3) (h : IsConvexSphericalPolygon ω p) :
    Positive ω (cyc p) m := by
  have key (i d e : ℕ) (hd : 1 ≤ d) (hde : d + 1 ≤ e) :
      e < m + 3 → 0 < ω ![(cyc p i : E), (cyc p (i + d) : E), (cyc p (i + e) : E)] := by
    induction e, hde using Nat.le_induction with
    | base =>
      intro he
      have h1 := form_cyc_pos h (i + d) (m + 3 - d) (by omega) (by omega)
      rwa [show i + d + (m + 3 - d) = i + (m + 3) by omega, cyc_add, form_rotate hE ω] at h1
    | succ e hde ih =>
      intro he
      obtain rfl | hd1 := hd.eq_or_lt
      · exact form_cyc_pos h i (e + 1) (by omega) he
      have h1 := form_plucker hE ω (cyc p i : E) (cyc p (i + 1)) (cyc p (i + d)) (cyc p (i + e))
        (cyc p (i + (e + 1)))
      have h2 := form_cyc_pos h i e (by omega) (by omega)
      have h3 := form_cyc_pos h i d (by omega) (by omega)
      have h4 := form_cyc_pos h i (e + 1) (by omega) he
      have h5 : 0 < ω ![(cyc p i : E), (cyc p (i + e) : E), (cyc p (i + (e + 1)) : E)] := by
        have h6 := form_cyc_pos h (i + e) (m + 3 - e) (by omega) (by omega)
        rwa [show i + e + (m + 3 - e) = i + (m + 3) by omega, cyc_add, form_rotate hE ω] at h6
      exact pos_of_mul_pos_right (h1 ▸ add_pos (mul_pos h3 h5) (mul_pos h4 (ih (by omega)))) h2.le
  intro i j k hij hjk hk
  have h1 := key i (j - i) (k - i) (by omega) (by omega) (by omega)
  rwa [show i + (j - i) = j by omega, show i + (k - i) = k by omega] at h1

private theorem sphericalPolygon_eq_region : sphericalPolygon ω p = region ω (cyc p) m := by
  have h0 : cyc p (m + 2 + 1) = cyc p 0 := by
    rw [show m + 2 + 1 = 0 + (m + 3) by omega, cyc_add]
  ext x
  constructor
  · intro h
    have h1 (i : ℕ) (hi : i < m + 3) :
        0 ≤ ω ![(cyc p i : E), (cyc p (i + 1) : E), (x : E)] := by
      have h2 := h ⟨i, hi⟩
      rwa [← cyc_val p, ← cyc_val_succ p] at h2
    refine ⟨fun i hi ↦ h1 i (by omega), ?_⟩
    have h2 := h1 (m + 2) (by omega)
    rwa [h0] at h2
  · rintro ⟨h1, h2⟩ i
    rw [← cyc_val p, ← cyc_val_succ p]
    obtain hi | hi : (i : ℕ) < m + 2 ∨ (i : ℕ) = m + 2 := by omega
    · exact h1 i hi
    · rw [hi, h0]
      exact h2

private theorem sum_angle_eq_angleSum :
    ∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) = angleSum (cyc p) m := by
  have h1 (i : Fin (m + 3)) : sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) =
      (fun j : ℕ ↦ sphericalAngle (cyc p j : E) (cyc p (j + (m + 2))) (cyc p (j + 1))) i := by
    simp only [cyc_val, cyc_val_succ, cyc_val_pred]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ sphericalAngle (cyc p j : E) (cyc p (j + (m + 2))) (cyc p (j + 1))) (m + 3),
    Finset.sum_range_succ, Finset.sum_range_succ', angleSum]
  have h2 : cyc p (m + 2 + (m + 2)) = cyc p (m + 1) := by
    rw [show m + 2 + (m + 2) = m + 1 + (m + 3) by omega, cyc_add]
  have h3 : cyc p (m + 2 + 1) = cyc p 0 := by
    rw [show m + 2 + 1 = 0 + (m + 3) by omega, cyc_add]
  have h4 (i : ℕ) : cyc p (i + 1 + (m + 2)) = cyc p i := by
    rw [show i + 1 + (m + 2) = i + (m + 3) by omega, cyc_add]
  simp only [h2, h3, h4, zero_add]
  ring

end Cyclic

variable {n : ℕ} [NeZero n] {p : Fin n → AngSphere E}

/-- A convex spherical polygon with three vertices is the spherical triangle. -/
theorem sphericalPolygon_eq_sphericalTriangle {p : Fin 3 → AngSphere E} (hE : finrank ℝ E = 3)
    (h : IsConvexSphericalPolygon ω p) :
    sphericalPolygon ω p = sphericalTriangle (p 0) (p 1) (p 2) := by
  rw [sphericalPolygon_eq_region (m := 0), region_zero hE (positive_cyc hE h)]
  rfl

private theorem measure_aux (hE : finrank ℝ E = 3) (h : IsConvexSphericalPolygon ω p) :
    μHE[2] (sphericalPolygon ω p) = ENNReal.ofReal
      (∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) - (n - 2) * Real.pi) ∧
    0 ≤ ∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) - (n - 2) * Real.pi := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.three_le
  have h1 := measure_region hE m (positive_cyc hE h)
  rw [sphericalPolygon_eq_region, sum_angle_eq_angleSum,
    show ((m + 3 : ℕ) : ℝ) - 2 = m + 1 by push_cast; ring]
  exact h1

/-- **The angle sum of a convex spherical polygon** with `n` vertices is at least `(n - 2) π`. -/
theorem le_sum_sphericalAngle (hE : finrank ℝ E = 3) (h : IsConvexSphericalPolygon ω p) :
    (n - 2) * Real.pi ≤ ∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) :=
  sub_nonneg.1 (measure_aux hE h).2

/-- **The area of a convex spherical polygon** with `n` vertices on the unit sphere is the sum of
the angles minus `(n - 2) π`. -/
theorem euclideanHausdorffMeasure_sphericalPolygon (hE : finrank ℝ E = 3)
    (h : IsConvexSphericalPolygon ω p) :
    μHE[2] (sphericalPolygon ω p) = ENNReal.ofReal
      (∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) - (n - 2) * Real.pi) :=
  (measure_aux hE h).1

/-- **The Gauss–Bonnet formula for convex spherical polygons.** The area `S` and the angles of a
convex polygon with `n` vertices on the sphere of curvature `k = 1 / c²` satisfy
`k S = ∑ αᵢ - (n - 2) π`. -/
theorem gaussBonnet {c : ℝ} [NeZero c] (hE : finrank ℝ E = 3)
    (h : IsConvexSphericalPolygon ω p) :
    1 / c ^ 2 * (μHE[2] (toScaled c '' sphericalPolygon ω p)).toReal =
      ∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) - (n - 2) * Real.pi := by
  have hc : c ≠ 0 := NeZero.ne c
  rw [euclideanHausdorffMeasure_image_toScaled, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (abs_nonneg c), sq_abs, (measure_aux hE h).1,
    ENNReal.toReal_ofReal (measure_aux hE h).2]
  field_simp

end IsConvexSphericalPolygon

end TopComb.HyperbolicPlane
