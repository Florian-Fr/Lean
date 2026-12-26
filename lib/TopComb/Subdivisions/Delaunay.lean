module

public import TopComb.Subdivisions.Regular

/-!
# The Delaunay subdivision

The Delaunay subdivision of a finite point configuration in a Euclidean space is the regular
subdivision for the heights `‖a i‖ ^ 2`. Its cells are the sets of the points on a sphere that has
no point of the configuration inside: `mem_delaunaySubdivision_iff`.

If no cell is affinely dependent, for instance if no `d + 2` points lie on an empty sphere and the
configuration is in general position, the Delaunay subdivision is a triangulation. In general every
triangulation that refines it is a Delaunay triangulation, and by
`exists_isTriangulation_le_regularSubdivision` there is a regular one.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {a : ι → E} {C : Finset ι}

/-- The Delaunay subdivision of a point configuration: the heights are the squares of the norms. -/
noncomputable def delaunaySubdivision (a : ι → E) : Subdivision a :=
  regularSubdivision a fun i => ‖a i‖ ^ 2

/-- **The cells of the Delaunay subdivision are the sets of the points on an empty sphere**: a
sphere with no point of the configuration inside. -/
theorem mem_delaunaySubdivision_iff : C ∈ (delaunaySubdivision a).cells ↔
    C.Nonempty ∧ ∃ (c : E) (r : ℝ), (∀ i, r ≤ dist (a i) c) ∧ ∀ i, i ∈ C ↔ dist (a i) c = r := by
  rw [delaunaySubdivision, mem_regularSubdivision_iff]
  refine and_congr_right fun hne => ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, hC⟩
    set c : E := (InnerProductSpace.toDual ℝ E).symm
      ((2⁻¹ : ℝ) • LinearMap.toContinuousLinearMap ℓ.linear) with hc
    have hinner (x : E) : 2 * ⟪c, x⟫ = ℓ.linear x := by
      rw [hc, InnerProductSpace.toDual_symm_apply]
      simp
    have hlin (x : E) : ℓ x = ℓ.linear x + ℓ 0 := by
      have := ℓ.map_vadd 0 x
      simpa using this
    have hdist (i : ι) : dist (a i) c ^ 2 = (‖a i‖ ^ 2 - ℓ (a i)) + (‖c‖ ^ 2 + ℓ 0) := by
      rw [dist_eq_norm, norm_sub_sq_real, hlin, ← hinner, real_inner_comm]
      ring
    obtain ⟨j, hj⟩ := hne
    have hj' := hdist j
    rw [(hC j).1 hj, sub_self, zero_add] at hj'
    refine ⟨c, dist (a j) c, fun i => ?_, fun i => ?_⟩
    · refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
      rw [hj', hdist]; linarith [hℓ i]
    · rw [hC, ← sq_eq_sq₀ dist_nonneg dist_nonneg, hj', hdist]
      constructor <;> intro h <;> linarith
  · rintro ⟨c, r, hr, hC⟩
    obtain ⟨j, hj⟩ := hne
    have hr0 : 0 ≤ r := ((hC j).1 hj).symm ▸ dist_nonneg
    let ℓ : E →ᵃ[ℝ] ℝ := ((2 : ℝ) • (innerₛₗ ℝ c)).toAffineMap + AffineMap.const ℝ E (r ^ 2 - ‖c‖ ^ 2)
    have hℓ (i : ι) : ℓ (a i) = ‖a i‖ ^ 2 + (r ^ 2 - dist (a i) c ^ 2) := by
      have : ℓ (a i) = 2 * ⟪c, a i⟫ + (r ^ 2 - ‖c‖ ^ 2) := rfl
      rw [this, dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    refine ⟨ℓ, fun i => ?_, fun i => ?_⟩
    · rw [hℓ]
      have := (sq_le_sq₀ hr0 dist_nonneg).2 (hr i)
      linarith
    · rw [hC, hℓ, ← sq_eq_sq₀ dist_nonneg hr0]
      constructor <;> intro h <;> linarith

end TopComb.Subdivisions
