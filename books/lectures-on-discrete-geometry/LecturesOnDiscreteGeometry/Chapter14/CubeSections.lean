module

public import TopComb.AlmostSphericalSections.CubeSections
public import TopComb.Polytopes.FaceDictionary

/-!
# Chapter 14: Almost spherical sections of the cube

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4, pp. 343–344.

The section of a set `K ⊆ ℝ^n` by a linear subspace `L` is the subset `(↑) ⁻¹' K` of `L`. The facets
of a polytope `P` are the sets `H` with `Convex.IsFacet P H`.
-/

public section

open Convex Metric Module Set TopComb TopComb.Polytopes
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

/-- **Sections of the cube** (p. 343). The section of the cube `[-1, 1]^n` by a linear subspace of
`ℝ^n` is a convex polytope with at most `2 n` facets. -/
theorem page_343_cube_sections {n : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsPolytope ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) ∧
      {H | IsFacet ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) H}.ncard ≤
        2 * n := by
  refine ⟨isPolytope_cube_section L, ?_⟩
  rw [← polytopeFacets_eq (isPolytope_cube_section L)]
  simpa using ncard_polytopeFacets_cube_section_le L

/-- **Lemma 14.4.2** (p. 343). A `2`-almost spherical convex polytope in `ℝ^k`, `k ≥ 1`, has at
least `e^(k/8)` facets. The same holds for `2`-almost ellipsoidal polytopes. -/
theorem lemma_14_4_2 {k : ℕ} (hk : 1 ≤ k) {P : Set (EuclideanSpace ℝ (Fin k))} (hP : IsPolytope P)
    (h : IsAlmostSpherical 2 P ∨ IsAlmostEllipsoidal 2 P) :
    Real.exp (k / 8) ≤ {H | IsFacet P H}.ncard := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := finrank_pos_iff.1 (by rwa [hE])
  have h1 := finrank_div_le_log_ncard_polytopeFacets hP two_pos
    (h.elim (fun h ↦ h.isAlmostEllipsoidal two_pos) id)
  rw [hE, polytopeFacets_eq hP, show (2 : ℝ) * 2 ^ 2 = 8 by norm_num] at h1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine (Real.le_log_iff_exp_le ?_).1 h1
  by_contra! h2
  have h3 : ({H | IsFacet P H}.ncard : ℝ) = 0 := le_antisymm h2 (Nat.cast_nonneg _)
  rw [h3, Real.log_zero] at h1
  linarith

/-- **The dimension of almost spherical sections of the cube** (p. 343). If the section of the cube
`[-1, 1]^n` by a `k`-dimensional linear subspace is `2`-almost spherical, then `k ≤ 8 log (2 n)`. -/
theorem page_343_upper_bound {n : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (h : IsAlmostSpherical 2 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L)) :
    (finrank ℝ L : ℝ) ≤ 8 * Real.log (2 * n) := by
  have h1 := finrank_le_of_isAlmostEllipsoidal_cube_section two_pos L
    (h.isAlmostEllipsoidal two_pos)
  rw [Fintype.card_fin] at h1
  norm_num at h1
  exact h1

/-- **Almost spherical polytopes with few facets** (p. 343). For every `k` there is a polytope `P`
in `ℝ^k` with `B^k ⊆ P ⊆ 2 B^k` that has at most `4^k` facets. -/
theorem page_343_few_facets (k : ℕ) : ∃ P : Set (EuclideanSpace ℝ (Fin k)), IsPolytope P ∧
    closedBall 0 1 ⊆ P ∧ P ⊆ closedBall 0 2 ∧ {H | IsFacet P H}.ncard ≤ 4 ^ k := by
  obtain ⟨P, h1, h2, h3, h4⟩ :=
    exists_isPolytope_ncard_polytopeFacets_le (EuclideanSpace ℝ (Fin k))
  refine ⟨P, h1, h2, h3, ?_⟩
  rw [← polytopeFacets_eq h1]
  refine h4.trans ?_
  rw [finrank_euclideanSpace_fin]
  exact Nat.pow_le_pow_left (by norm_num) k

/-- **Symmetric polytopes are sections of cubes** (pp. 343–344). For a polytope `P` in `ℝ^k` that is
symmetric about the origin, has interior points and has at most `2 n` facets, there is an injective
linear map `f` from `ℝ^k` to `ℝ^n` that takes `P` to the section of the cube `[-1, 1]^n` by the
image of `f`. -/
theorem page_343_symmetric_polytopes {k n : ℕ} {P : Set (EuclideanSpace ℝ (Fin k))}
    (hP : IsPolytope P) (hsymm : ∀ x ∈ P, -x ∈ P) (hi : (interior P).Nonempty)
    (hn : {H | IsFacet P H}.ncard ≤ 2 * n) :
    ∃ f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n), Function.Injective f ∧
      f '' P = {x | ∀ i, |x i| ≤ 1} ∩ (LinearMap.range f : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← polytopeFacets_eq hP] at hn
  exact exists_linearMap_image_eq_cube_section hP ⟨hP.convex, hP.isCompact, hsymm, hi⟩ hn

/-- **Almost ellipsoidal sections of the cube** (p. 344). For `4^k ≤ n` the section of the cube
`[-1, 1]^n` by a suitable `k`-dimensional linear subspace is `2`-almost ellipsoidal. -/
theorem page_344_ellipsoidal_sections {k n : ℕ} (hk : 4 ^ k ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L = k ∧ IsAlmostEllipsoidal 2
      ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) :=
  exists_isAlmostEllipsoidal_cube_section ((Nat.pow_le_pow_left (by norm_num) k).trans hk)

/-- **Almost spherical sections of the cube** (p. 344). For every `n ≥ 1` the cube `[-1, 1]^n` has a
`2`-almost spherical section by a linear subspace of dimension at least `log n / 5`. -/
theorem page_344_spherical_sections {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Real.log n / 5 ≤ finrank ℝ L ∧
      IsAlmostSpherical 2 ((↑) ⁻¹' {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} : Set L) :=
  exists_isAlmostSpherical_cube_section_log hn

end LecturesOnDiscreteGeometry
