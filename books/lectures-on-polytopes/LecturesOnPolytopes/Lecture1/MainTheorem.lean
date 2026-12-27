module

public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
public import TauCeti.Geometry.Convex.Cone.Slice
public import TopComb.Polytope.HalfspaceDescription
public import TopComb.Polytope.Image

/-!
# Lecture 1: the main theorems for polytopes and for cones

G. M. Ziegler, *Lectures on Polytopes*, Section 1.1, pp. 28–31.

A polytope is the convex hull of a finite set (`Convex.IsPolytope`); the empty set is a polytope.
A row of a matrix is a linear functional on the space. The conical hull of a set `Y` is
`PointedCone.hull ℝ Y`.
-/

public section

open Set Convex TopComb.Polytope
open scoped Pointwise

namespace LecturesOnPolytopes

section Cones

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The conical hull** (p. 28): the set of the combinations of finitely many vectors of `Y` with
nonnegative coefficients. -/
theorem page_28_cone (Y : Set E) :
    (PointedCone.hull ℝ Y : Set E) = {x | ∃ (k : ℕ) (y : Fin k → E) (c : Fin k → ℝ),
      (∀ i, y i ∈ Y) ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i • y i = x} := by
  ext x
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, fun _ => x, fun _ => 1, fun _ => hx, fun _ => zero_le_one, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | add x x' _ _ h h' =>
      obtain ⟨k, y, c, hy, hc, rfl⟩ := h
      obtain ⟨k', y', c', hy', hc', rfl⟩ := h'
      refine ⟨k + k', Fin.append y y', Fin.append c c', fun i => ?_, fun i => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hy, hy']
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
      · simp [Fin.sum_univ_add]
    | smul a x _ h =>
      obtain ⟨k, y, c, hy, hc, rfl⟩ := h
      refine ⟨k, y, fun i => a * c i, hy, fun i => mul_nonneg a.2 (hc i), ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  · rintro ⟨k, y, c, hy, hc, rfl⟩
    exact sum_mem fun i _ => (PointedCone.hull ℝ Y).smul_mem (hc i)
      (Submodule.subset_span (hy i))

/-- **The conical hull of the empty set** (p. 28) is `{0}`. -/
theorem page_28_cone_empty : (PointedCone.hull ℝ (∅ : Set E) : Set E) = {0} := by
  simp [PointedCone.hull]

/-- **The conical hull of a finite set** (p. 28): the nonnegative combinations of all its vectors.
-/
theorem page_28_cone_finite {n : ℕ} (y : Fin n → E) :
    (PointedCone.hull ℝ (range y) : Set E) = {x | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧
      ∑ i, t i • y i = x} := by
  ext x
  rw [SetLike.mem_coe, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun i => ⟨t i, ht i⟩, rfl⟩

/-- **Theorem 1.3** (p. 30), the main theorem for cones. A set is the conical hull of finitely many
vectors if and only if it is the intersection of finitely many closed linear half-spaces. -/
theorem theorem_1_3 [Module.Finite ℝ E] {C : Set E} :
    (∃ Y : Finset E, C = PointedCone.hull ℝ (Y : Set E)) ↔
      ∃ (m : ℕ) (a : Fin m → Module.Dual ℝ E), C = {x | ∀ i, a i x ≤ 0} := by
  classical
  constructor
  · rintro ⟨Y, rfl⟩
    obtain ⟨s, hs⟩ := PointedCone.fg_iff_dualFG.1 (⟨Y, rfl⟩ : (PointedCone.hull ℝ (Y : Set E)).FG)
    refine ⟨s.card, fun i => -(s.equivFin.symm i : Module.Dual ℝ E), ?_⟩
    ext x
    rw [← hs]
    simp only [SetLike.mem_coe, PointedCone.mem_dual, mem_ofPred_eq, LinearMap.neg_apply,
      neg_nonpos, LinearMap.id_apply]
    exact ⟨fun h i => h (s.equivFin.symm i).2, fun h f hf => by simpa using h (s.equivFin ⟨f, hf⟩)⟩
  · rintro ⟨m, a, rfl⟩
    obtain ⟨Y, hY⟩ := (PointedCone.fg_iff_dualFG (K := ℝ) (V := E)).2
      ⟨Finset.univ.image fun i => -a i, rfl⟩
    refine ⟨Y, Eq.trans ?_ (congrArg _ hY.symm)⟩
    ext x
    simp [PointedCone.mem_dual]

end Cones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Theorem 1.1** (p. 29), the main theorem for polytopes. A set is the convex hull of finitely
many points if and only if it is a bounded intersection of finitely many closed half-spaces. -/
theorem theorem_1_1 {P : Set E} :
    IsPolytope P ↔ Bornology.IsBounded P ∧
      ∃ (m : ℕ) (a : Fin m → StrongDual ℝ E) (z : Fin m → ℝ), P = {x | ∀ i, a i x ≤ z i} :=
  isPolytope_iff_isBounded_and_exists_halfspaces

omit [FiniteDimensional ℝ E] in
/-- **Sums and projections** (p. 29). The Minkowski sum of two polytopes is a polytope, and every
projection of a polytope is a polytope. -/
theorem page_29_sum_projection :
    (∀ P Q : Set E, IsPolytope P → IsPolytope Q → IsPolytope (P + Q)) ∧
      ∀ (P : Set E) (π : E →ᵃ[ℝ] F), IsPolytope P → IsPolytope (π '' P) :=
  ⟨fun _ _ hP hQ => hP.add hQ, fun _ π hP => isPolytope_image_affineMap hP π⟩

omit [FiniteDimensional ℝ E] in
/-- **Slices of polyhedra** (p. 31). If a set in `ℝ × E` is an intersection of finitely many closed
half-spaces, then so is the set of the points `x` such that `(1, x)` belongs to it. -/
theorem page_31_slice_halfspaces {m : ℕ} (a : Fin m → StrongDual ℝ (ℝ × E)) (z : Fin m → ℝ) :
    ∃ (b : Fin m → StrongDual ℝ E) (w : Fin m → ℝ),
      {x : E | ((1 : ℝ), x) ∈ {p | ∀ i, a i p ≤ z i}} = {x | ∀ i, b i x ≤ w i} := by
  refine ⟨fun i => (a i).comp (ContinuousLinearMap.inr ℝ ℝ E), fun i => z i - a i (1, 0), ?_⟩
  ext x
  refine forall_congr' fun i => ?_
  have h : a i (1, x) = a i (1, 0) + a i (0, x) := by rw [← map_add]; simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [h]
  constructor <;> intro h' <;> linarith

omit [FiniteDimensional ℝ E] in
/-- **Slices of finitely generated cones** (p. 31). If a cone in `E × ℝ` is generated by finitely
many vectors with nonnegative last coordinate, then the set of the points `x` such that `(x, 1)`
belongs to the cone is the sum of the convex hull of a finite set and of the conical hull of a
finite set. -/
theorem page_31_slice_generators (W : Finset (E × ℝ)) (hW : ∀ w ∈ W, 0 ≤ w.2) :
    ∃ V Y : Finset E, {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (W : Set (E × ℝ))} =
      convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (Y : Set E) : Set E) := by
  classical
  exact ⟨_, _, Finset.setOf_prod_one_mem_hull_eq_convexHull_add W hW⟩

end LecturesOnPolytopes
