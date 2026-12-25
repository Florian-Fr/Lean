module

public import TopComb.EquivariantHopf.ExtensionClasses.SphereExamples

/-!
# Chapter 5, §5.3. Two actions of the group of order two on spheres

These examples explain the form of Corollary 5.2 (p. 105) and of the condition (5.25) in Theorem 5.4
(p. 106) of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
that the formalization uses. The group `G = {1, τ}` acts on a sphere `Sⁿ` and trivially on an
`(n - 1)`-connected space `Y` with `πₙ(Y) ≅ ℤ`, for example on `Y = Sⁿ`. The equivariant maps are
the maps `f : Sⁿ → Y` with `f ∘ τ = f`, and `ω · u = u + τ^* u`.

* `example_antipodal`: the antipodal action for even `n ≥ 2`. Here `X = Sⁿ` is a free `G`-complex,
  `X^{>H}` is empty for `H = 1`, and `ω · Hⁿ(Sⁿ; ℤ) = 0`. So the printed condition (5.25) holds, and
  all equivariant maps have the same class in `Hⁿ(Sⁿ; ℤ)`. There are exactly two equivariant
  homotopy classes. They correspond to the elements of `𝔥ⁿ_G(Sⁿ; ℤ) = Hⁿ(ℝPⁿ; ℤ) ≅ ℤ/2`.
* `example_reflection`: a reflection `r` of `Sⁿ`, `n ≥ 2`, with the fixed point set
  `X^{>H} = Sⁿ⁻¹` for `H = 1`. All equivariant maps are equivariantly homotopic, so that the
  classification in Theorem 5.4(d) holds. The kernel of `j^*` contains an element
  `ω · u ≠ 0` with `u ∈ Hⁿ(Sⁿ, Sⁿ⁻¹; ℤ)`. This explains why the converse in Theorem 5.4(d) is
  stated for homotopies relative to `X^{>H}`.
-/

@[expose] public section

open Set Module Metric TopComb

namespace KushkuleyBalanov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- **The antipodal action.** Let `n = k + 2 ≥ 2` be even, let `Sⁿ` be the unit sphere of a
Euclidean space of dimension `n + 1`, and let `Y` be `(n - 1)`-connected with `πₙ(Y) ≅ ℤ`. Then
`ω · u = u + (-1)^* u = 0` for all `u ∈ Hⁿ(Sⁿ; ℤ)`, all maps `f : Sⁿ → Y` with `f(-x) = f(x)` induce
zero on `Hⁿ`, and there are exactly two homotopy classes of such maps, through such maps. -/
theorem example_antipodal (hE : finrank ℝ E = k + 3) (hk : Even k) {Y : Type} [TopologicalSpace Y]
    [Nonempty Y] (hY : ∀ i < k + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (hπ : ∀ y : Y, Nonempty (HomotopyGroup (Fin (k + 2)) Y y ≃* Multiplicative ℤ)) :
    (∀ u : integralCohomology (sphere (0 : E) 1) (k + 2),
      u + integralPullback (ContinuousMap.sphereAntipodal E) (k + 2) u = 0) ∧
    (∀ f : C(sphere (0 : E) 1, Y), (∀ x, f (-x) = f x) → ∀ v, integralPullback f (k + 2) v = 0) ∧
    Nat.card (InvariantMapClasses (fun x : sphere (0 : E) 1 ↦ -x) Y) = 2 := by
  have T := CyclicTarget.of_homotopy (m := k + 1) hY hπ
  obtain ⟨O⟩ := T.nonempty_cohomologyOrientation
  exact ⟨add_integralPullback_antipodal hE hk,
    fun _ hf v ↦ integralPullback_eq_zero_of_antipodal_invariant hE hk hf v,
    card_antipodal_invariantMapClasses hE hk T O⟩

/-- **The action of a reflection.** Let `n = k + 2 ≥ 2`, let `r` be the reflection of the unit
sphere `Sⁿ` in the hyperplane orthogonal to a unit vector `e`, and let `B` be its fixed point set.
Any two maps `f : Sⁿ → Y` with `f ∘ r = f` into a path connected space are homotopic through such
maps. There is `u ∈ Hⁿ(Sⁿ, B; ℤ)` with `ω · u = u + r^* u ≠ 0` and `j^*(ω · u) = 0`. -/
theorem example_reflection (hE : finrank ℝ E = k + 3) {e : E} (he : ‖e‖ = 1)
    {B : Set (sphere (0 : E) 1)} (hB : B = {x | sphereReflectionMap e x = x})
    (hr : MapsTo (sphereReflectionMap e) B B) :
    (∀ (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y],
      Subsingleton (InvariantMapClasses (sphereReflectionMap e) Y)) ∧
    ∃ u : integralPairCohomology B (k + 2),
      u + pairPullback (sphereReflectionMap e) hr (k + 2) u ≠ 0 ∧
        pairToSpace B (k + 2) (u + pairPullback (sphereReflectionMap e) hr (k + 2) u) = 0 :=
  ⟨fun Y _ _ ↦ subsingleton_reflection_invariantMapClasses he Y,
    exists_add_pairPullback_reflection_ne_zero hE he hB hr⟩

end KushkuleyBalanov
