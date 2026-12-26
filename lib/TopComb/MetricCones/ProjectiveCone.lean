module

public import TopComb.AlexandrovSpaces.AntipodalQuotient
public import TopComb.MetricCones.Spheres

/-!
# The cone over the projective space

`KCone.projectiveEquiv`: the quotient of a real inner product space `E` by the symmetry `x ↦ -x` is
the Euclidean cone over the projective space, the quotient of the unit sphere with its angular
metric by the same symmetry. For `E = ℝ³` this is the space of Exercise 10.2.5 of D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Real Set MulAction TopComb.AlexandrovSpaces TopComb.Discontinuity TopComb.LengthSpaces

noncomputable section

namespace TopComb.MetricCones.KCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isPolarMap_projective :
    letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := E))
    IsPolarMap 0 (coneMap (E := E)) (⟦0⟧ : orbitRel.Quotient ℤˣ E) ⟦0⟧ := by
  let _ := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := E))
  have h0 (r : ℝ) (hr : 0 ≤ r) (p : orbitRel.Quotient ℤˣ (AngSphere E)) :
      dist (⟦0⟧ : orbitRel.Quotient ℤˣ E) (coneMap r p) = r := by
    induction p using Quotient.inductionOn with | _ x
    rw [coneMap_mk, dist_antipodalQuotient]
    simp [norm_smul, abs_of_nonneg hr]
  exact
    { dist_eq := fun r p s q hr _ hs _ => by
        rw [← sq_eq_sq₀ dist_nonneg (sideDist_nonneg _ _ _ _), sideDist_zero_curvature_sq hr hs,
          angDist_eq_dist ((dist_projective_le p q).trans (by linarith [pi_pos]))]
        exact dist_coneMap_sq hr hs p q
      dist_apex := fun r p hr _ => h0 r hr p
      dist_coapex := fun r p hr _ => by rw [h0 r hr p]; simp [abs_of_nonneg hr]
      dist_poles := by simp }

/-- **The quotient of `E` by `x ↦ -x` is the Euclidean cone over the projective space**, the
quotient of the unit sphere of `E` by the same symmetry. -/
def projectiveEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    KCone 0 (orbitRel.Quotient ℤˣ (AngSphere E)) ≃ᵢ orbitRel.Quotient ℤˣ E :=
  letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := E))
  equivOfPolar isPolarMap_projective fun q => by
    induction q using Quotient.inductionOn with | _ z
    rcases eq_zero_or_exists_smul z with h | ⟨r, x, hr, -, h⟩
    · exact .inl (by rw [h])
    · exact .inr (.inr ⟨r, ⟦x⟧, hr.le, by simp [pi_pos.le], by rw [coneMap_mk, h]⟩)

theorem projectiveEquiv_mk {r : ℝ} (hr : 0 ≤ r) (p : orbitRel.Quotient ℤˣ (AngSphere E)) :
    projectiveEquiv E (mk 0 r p) = coneMap r p :=
  letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := E))
  equivOfPolar_mk _ _ hr (by simp [pi_pos.le]) p

@[simp] theorem projectiveEquiv_apex : projectiveEquiv E apex = ⟦0⟧ :=
  letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := E))
  equivOfPolar_apex _ _

end TopComb.MetricCones.KCone
