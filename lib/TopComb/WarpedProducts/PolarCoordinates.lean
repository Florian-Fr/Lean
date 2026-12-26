module

public import TopComb.WarpedProducts.Cones
public import TopComb.MetricCones.SpaceForms
public import TopComb.AlexandrovSpaces.Spheres

/-!
# Polar coordinates in the space forms

Let `S` be the unit sphere of a Euclidean space `E` of dimension at least two, with the angular
metric. The space forms are warped products over an interval with the fibre `S`:

* `E = [0, ∞) ×_f S` with `f t = t` (`euclideanPolarEquiv`);
* the unit sphere of `ℝ × E` is `[0, π] ×_f S` with `f t = sin t` (`spherePolarEquiv`);
* the hyperbolic space over `E` is `[0, ∞) ×_f S` with `f t = sinh t` (`hyperbolicPolarEquiv`).

The dimension is at least two, because the unit sphere of a line is a pair of points at finite
distance, which is not a length space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.6.
-/

@[expose] public section

open Set Real TauCeti TopComb.LengthStructures TopComb.MetricCones TopComb.LengthSpaces
  TopComb.Discontinuity

noncomputable section

namespace TopComb.WarpedProducts

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem nonempty_angSphere (h : 1 < Module.rank ℝ E) : Nonempty (AngSphere E) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans h)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩⟩

/-- **Polar coordinates in Euclidean space**: `E` is the warped product of `[0, ∞)` and the unit
sphere, with the function `f t = t`. -/
def euclideanPolarEquiv (h : 1 < Module.rank ℝ E) :
    WarpedProduct coneFunction (AngSphere E) ≃ᵢ E :=
  have := AlexandrovSpaces.isGeodesicSpace_angSphere h
  have := nonempty_angSphere E h
  (euclideanConeEquiv (AngSphere E)).trans (KCone.euclideanEquiv E)

theorem euclideanPolarEquiv_mk (h : 1 < Module.rank ℝ E) (t : Ici (0 : ℝ)) (x : AngSphere E) :
    euclideanPolarEquiv E h (WarpedProduct.mk coneFunction t x) = (t : ℝ) • (x : E) :=
  KCone.euclideanEquiv_mk t.2 x

/-- **Polar coordinates on the sphere**: the unit sphere of `ℝ × E` is the warped product of
`[0, π]` and the unit sphere of `E`, with the function `f t = sin t`. -/
def spherePolarEquiv (h : 1 < Module.rank ℝ E) :
    WarpedProduct suspensionFunction (AngSphere E) ≃ᵢ AngSphere (WithLp 2 (ℝ × E)) :=
  have := AlexandrovSpaces.isGeodesicSpace_angSphere h
  have := nonempty_angSphere E h
  (suspensionEquiv (AngSphere E)).trans (KCone.sphereEquiv E)

/-- The function `f t = sinh t` on `[0, ∞)`. -/
def hyperbolicFunction : C(Ici (0 : ℝ), ℝ) :=
  ⟨fun t => sinh t, continuous_sinh.comp continuous_subtype_val⟩

/-- The interval `[0, ∞)` as the interval of the radii for `κ = -1`. -/
def radiiNegOneEquiv : Ici (0 : ℝ) ≃ᵢ Radii (-1) where
  toEquiv := Equiv.subtypeEquivRight fun r => by
    simp [Real.sqrt_eq_zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), pi_pos.le]
  isometry_toFun := fun _ _ => rfl

/-- **Polar coordinates in hyperbolic space**: the hyperbolic space over `E` is the warped product
of `[0, ∞)` and the unit sphere of `E`, with the function `f t = sinh t`. -/
def hyperbolicPolarEquiv (h : 1 < Module.rank ℝ E) :
    WarpedProduct hyperbolicFunction (AngSphere E) ≃ᵢ HyperbolicSpace E :=
  have := AlexandrovSpaces.isGeodesicSpace_angSphere h
  have := nonempty_angSphere E h
  ((WarpedProduct.congr radiiNegOneEquiv (IsometryEquiv.refl _) fun r => by
    change ‖curvatureSine (-1) r‖ₑ = ‖sinh r‖ₑ
    simp [curvatureSine_of_neg (show (-1 : ℝ) < 0 by norm_num)]).trans
      (coneEquiv (-1) (AngSphere E))).trans (KCone.hyperbolicEquiv E)

end TopComb.WarpedProducts
