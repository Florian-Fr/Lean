module

public import TauCeti.Analysis.Convex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weak separation of disjoint convex sets in finite dimension

In a real vector space of finite dimension at least one, any two disjoint convex sets lie on
different sides of a hyperplane. No topological condition on the sets is needed, and they may meet
the hyperplane.

* `TopComb.exists_ne_zero_forall_inner_sub_nonpos`: a hyperplane through a point `x` that does not
  belong to the convex set `C` such that `C` lies on one side.
* `TopComb.exists_norm_eq_one_forall_le_inner`: **weak separation of disjoint convex sets** in a
  Euclidean space by a hyperplane with a unit normal vector.
* `TopComb.exists_linearMap_ne_zero_forall_le`: the form for finite-dimensional vector spaces and
  linear functionals.

The proof considers the convex set `D - C`, which does not contain `0`: if `0` does not belong to
its closure, the point is separated strictly, and otherwise `0` is a frontier point and there is a
supporting hyperplane (`Convex.exists_ne_zero_forall_closure_inner_sub_nonpos`), also if the set has
no interior points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 1.2.4.
-/

public section

open Set Module
open scoped RealInnerProductSpace Pointwise

namespace TopComb

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point that does not belong to a convex set lies on a hyperplane that has the set on one side.
The set need not be closed. -/
theorem exists_ne_zero_forall_inner_sub_nonpos [Nontrivial E] {C : Set E} (hC : Convex ℝ C) {x : E}
    (hx : x ∉ C) : ∃ y : E, y ≠ 0 ∧ ∀ z ∈ C, ⟪z - x, y⟫ ≤ 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨y, hy⟩ := exists_ne (0 : E)
    exact ⟨y, hy, by simp⟩
  by_cases hcl : x ∈ closure C
  · obtain ⟨y, hy, h⟩ := hC.exists_ne_zero_forall_closure_inner_sub_nonpos
      (x := x) ⟨hcl, fun h => hx (interior_subset h)⟩
    exact ⟨y, hy, fun z hz => h z (subset_closure hz)⟩
  · obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hC.closure isClosed_closure hcl
    have hf : ∀ z, ⟪z, (InnerProductSpace.toDual ℝ E).symm f⟫ = f z := fun z => by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_, fun z hz => ?_⟩
    · obtain ⟨z, hz⟩ := hne
      rintro h0
      have h3 := h1 z (subset_closure hz)
      rw [← hf, h0, inner_zero_right] at h2 h3
      exact (h3.trans h2).false
    · rw [inner_sub_left, hf, hf, sub_nonpos]
      exact ((h1 z (subset_closure hz)).trans h2).le

/-- **Weak separation of convex sets.** Two disjoint convex sets `C` and `D` in a Euclidean space of
dimension at least one lie on different sides of a hyperplane `⟪a, x⟫ = b` with a unit vector `a`:
one has `⟪a, x⟫ ≥ b` on `C` and `⟪a, x⟫ ≤ b` on `D`. Neither of the sets may be the whole space;
this holds by itself if both sets are nonempty. -/
theorem exists_norm_eq_one_forall_le_inner [Nontrivial E] {C D : Set E} (hC : Convex ℝ C)
    (hD : Convex ℝ D) (hCD : Disjoint C D) (hC' : C ≠ univ) (hD' : D ≠ univ) :
    ∃ (a : E) (b : ℝ), ‖a‖ = 1 ∧ (∀ x ∈ C, b ≤ ⟪a, x⟫) ∧ ∀ x ∈ D, ⟪a, x⟫ ≤ b := by
  suffices h : ∃ (a : E) (b : ℝ), a ≠ 0 ∧ (∀ x ∈ C, b ≤ ⟪a, x⟫) ∧ ∀ x ∈ D, ⟪a, x⟫ ≤ b by
    obtain ⟨a, b, ha, h1, h2⟩ := h
    refine ⟨‖a‖⁻¹ • a, ‖a‖⁻¹ * b, norm_smul_inv_norm (𝕜 := ℝ) ha, fun x hx => ?_, fun x hx => ?_⟩
    · rw [real_inner_smul_left]
      gcongr
      exact h1 x hx
    · rw [real_inner_smul_left]
      gcongr
      exact h2 x hx
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem D).1 hD'
    obtain ⟨y, hy, h⟩ := exists_ne_zero_forall_inner_sub_nonpos hD hp
    refine ⟨y, ⟪y, p⟫, hy, by simp, fun x hx => ?_⟩
    have := h x hx
    rwa [real_inner_comm, inner_sub_right, sub_nonpos] at this
  rcases D.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem C).1 hC'
    obtain ⟨y, hy, h⟩ := exists_ne_zero_forall_inner_sub_nonpos hC hp
    refine ⟨-y, ⟪-y, p⟫, neg_ne_zero.2 hy, fun x hx => ?_, by simp⟩
    have := h x hx
    rw [real_inner_comm, inner_sub_right, sub_nonpos] at this
    simpa using this
  have h0 : (0 : E) ∉ D - C := by
    rintro ⟨x, hx, y, hy, h⟩
    exact Set.disjoint_left.1 hCD hy (sub_eq_zero.1 h ▸ hx)
  obtain ⟨y, hy, h⟩ := exists_ne_zero_forall_inner_sub_nonpos (hD.sub hC) h0
  have hle : ∀ x ∈ C, ∀ z ∈ D, ⟪y, z⟫ ≤ ⟪y, x⟫ := fun x hx z hz => by
    have := h (z - x) ⟨z, hz, x, hx, rfl⟩
    rwa [sub_zero, real_inner_comm, inner_sub_right, sub_nonpos] at this
  have hbdd : BddAbove ((fun x => ⟪y, x⟫) '' D) :=
    ⟨⟪y, c⟫, by rintro _ ⟨z, hz, rfl⟩; exact hle c hc z hz⟩
  refine ⟨y, sSup ((fun x => ⟪y, x⟫) '' D), hy, fun x hx => ?_, fun z hz => ?_⟩
  · exact csSup_le ⟨_, ⟨e, he, rfl⟩⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hle x hx z hz)
  · exact le_csSup hbdd ⟨z, hz, rfl⟩

end Inner

/-- **Weak separation of convex sets**, in terms of linear functionals: two disjoint nonempty convex
sets in a finite-dimensional real vector space lie on different sides of a hyperplane. -/
theorem exists_linearMap_ne_zero_forall_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : Disjoint C D)
    (hCn : C.Nonempty) (hDn : D.Nonempty) :
    ∃ (φ : E →ₗ[ℝ] ℝ) (b : ℝ), φ ≠ 0 ∧ (∀ x ∈ C, b ≤ φ x) ∧ ∀ x ∈ D, φ x ≤ b := by
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  let f : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := e
  have hdisj : Disjoint (f '' C) (f '' D) := (Set.disjoint_image_iff e.injective).2 hCD
  obtain ⟨c, hc⟩ := hCn
  obtain ⟨z, hz⟩ := hDn
  have hne : e c ≠ e z := fun h => Set.disjoint_left.1 hCD hc (e.injective h ▸ hz)
  have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨_, _, hne⟩
  obtain ⟨a, b, ha, h1, h2⟩ := exists_norm_eq_one_forall_le_inner
    (hC.linear_image f) (hD.linear_image f) hdisj
    (fun h => Set.disjoint_left.1 hdisj (h ▸ mem_univ (f z)) (mem_image_of_mem f hz))
    (fun h => Set.disjoint_left.1 hdisj (mem_image_of_mem f hc) (h ▸ mem_univ (f c)))
  refine ⟨(innerₗ _ a) ∘ₗ f, b, fun h => ?_, fun x hx => h1 _ ⟨x, hx, rfl⟩,
    fun x hx => h2 _ ⟨x, hx, rfl⟩⟩
  have h3 := LinearMap.congr_fun h (e.symm a)
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    innerₗ_apply_apply, LinearMap.zero_apply, real_inner_self_eq_norm_sq, ha] at h3
  norm_num at h3

end TopComb
