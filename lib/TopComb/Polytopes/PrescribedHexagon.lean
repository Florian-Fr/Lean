module

public import TopComb.Polytopes.PascalRealizations
public import TopComb.Polytopes.PolygonTypes
public import TopComb.Polytopes.ProjectiveEquivalence

/-!
# A hexagon that cannot be prescribed as a face

The convex hexagon `skewHexagon` has its vertices not on a conic. Since the hexagon of every
polytope that is combinatorially equivalent to `pascalPolytope` has its vertices on a conic, no such
polytope has a hexagon that is projectively equivalent to `skewHexagon`. So for polytopes of
dimension five the shape of a face of dimension two cannot be prescribed.

## Main results

* `not_liesOnConic_skewHexagon`: the vertices of the hexagon do not lie on a conic;
  `affineDim_skewHexagon`, `ncard_extremePoints_skewHexagon`: it is a hexagon.
* `image_projectiveMap_skewHexagon_ne`, `image_affineMap_skewHexagon_ne`: **the shape of the hexagon
  of `pascalPolytope` cannot be prescribed**, up to projective and up to affine equivalence.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 6.23.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.VectorConfiguration TopComb.OrientedMatroid Module Submodule

namespace TopComb.Polytopes

/-- The integer coordinates of the vertices of the hexagon. -/
def skewCoord : Fin 6 → Fin 2 → ℤ :=
  ![![1, 0], ![1, 1], ![0, 1], ![-1, 0], ![-1, -1], ![0, -2]]

/-- The vertices of the hexagon in the Euclidean plane. -/
def skewPoints (a : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => (skewCoord a i : ℝ)

/-- **A hexagon whose vertices are not on a conic**, with the vertices `(1, 0)`, `(1, 1)`, `(0, 1)`,
`(-1, 0)`, `(-1, -1)` and `(0, -2)`. -/
def skewHexagon : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (range skewPoints)

/-- For every vertex a functional that has its strict maximum there. -/
private def skewNormal : Fin 6 → Fin 2 → ℤ :=
  ![![3, -1], ![1, 1], ![-1, 2], ![-2, 1], ![-2, -1], ![1, -2]]

private theorem skew_check : ∀ a b,
    0 ≤ ∑ i, skewNormal a i * skewCoord a i - ∑ i, skewNormal a i * skewCoord b i ∧
      (∑ i, skewNormal a i * skewCoord a i - ∑ i, skewNormal a i * skewCoord b i = 0 ↔ b = a) := by
  decide +kernel

theorem convexIndependent_skewPoints : ConvexIndependent ℝ skewPoints := by
  refine convexIndependent_iff_isFaceSet_singleton.2 fun a => ?_
  let φ : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    ((∑ i, skewNormal a i * skewCoord a i : ℤ) : ℝ) • LinearMap.fst ℝ ℝ _ -
      (∑ i, (skewNormal a i : ℝ) • (EuclideanSpace.proj i : _ →L[ℝ] ℝ).toLinearMap) ∘ₗ
        LinearMap.snd ℝ ℝ _
  have hφ : ∀ b, φ (1, skewPoints b) =
      ((∑ i, skewNormal a i * skewCoord a i - ∑ i, skewNormal a i * skewCoord b i : ℤ) : ℝ) := by
    intro b
    simp [φ, skewPoints]
  refine ⟨fun b => SignType.sign (φ (1, skewPoints b)), mem_covectors_ofVectors.2 ⟨φ, fun _ => rfl⟩,
    fun b => ?_, Set.ext fun b => ?_⟩
  · rw [sign_nonneg_iff, hφ]
    exact_mod_cast (skew_check a b).1
  · rw [SignVector.mem_zeros, sign_eq_zero_iff, hφ, Int.cast_eq_zero, (skew_check a b).2]
    rfl

theorem isPolytope_skewHexagon : IsPolytope skewHexagon := isPolytope_convexHull_range _

theorem extremePoints_skewHexagon : skewHexagon.extremePoints ℝ = range skewPoints :=
  (convexIndependent_iff_extremePoints.1 convexIndependent_skewPoints).2

/-- The hexagon has six vertices. -/
theorem ncard_extremePoints_skewHexagon : (skewHexagon.extremePoints ℝ).ncard = 6 := by
  rw [extremePoints_skewHexagon, ← image_univ, ncard_image_of_injective _
    (convexIndependent_iff_extremePoints.1 convexIndependent_skewPoints).1, ncard_univ,
    Nat.card_fin]

/-- The hexagon has dimension two. -/
theorem affineDim_skewHexagon : affineDim skewHexagon = 2 := by
  have h1 := finrank_span_image_one_prod (univ_nonempty (α := Fin 6)) skewPoints
  rw [image_univ, image_univ] at h1
  have h2 := (span ℝ (range fun i => ((1 : ℝ), skewPoints i))).finrank_le
  rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin] at h2
  have h3 := finrank_span_eq_card (linearIndependent_one_prod_of_convexIndependent
    convexIndependent_skewPoints (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
  have h4 : finrank ℝ (span ℝ (range ![((1 : ℝ), skewPoints 0), (1, skewPoints 1),
      (1, skewPoints 2)])) ≤ finrank ℝ (span ℝ (range fun i => ((1 : ℝ), skewPoints i))) := by
    refine finrank_mono (span_mono ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [h3, Fintype.card_fin] at h4
  unfold skewHexagon
  omega

/-- **The vertices of the hexagon do not lie on a conic.** -/
theorem not_liesOnConic_skewHexagon : ¬ LiesOnConic (skewHexagon.extremePoints ℝ) := by
  rw [extremePoints_skewHexagon]
  rintro ⟨q, h0, w, -, hw⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[1, 0], 0)
  let e₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[0, 1], 0)
  let e₃ : EuclideanSpace ℝ (Fin 2) × ℝ := (0, 1)
  have key : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, v = v.1 0 • e₁ + v.1 1 • e₂ + v.2 • e₃ := by
    intro v
    refine Prod.ext (PiLp.ext fun i => ?_) ?_
    · fin_cases i <;> simp [e₁, e₂, e₃]
    · simp [e₁, e₂, e₃]
  have h : ∀ a, (skewCoord a 0 : ℝ) ^ 2 * q e₁ + (skewCoord a 1 : ℝ) ^ 2 * q e₂ + 1 ^ 2 * q e₃ +
      skewCoord a 0 * skewCoord a 1 * QuadraticMap.polar q e₁ e₂ +
      skewCoord a 0 * 1 * QuadraticMap.polar q e₁ e₃ +
        skewCoord a 1 * 1 * QuadraticMap.polar q e₂ e₃ = 0 := by
    intro a
    rw [← quadraticForm_combination, ← h0 _ ⟨a, rfl⟩]
    exact congrArg q (key (skewPoints a, 1)).symm
  have k0 := h 0
  have k1 := h 1
  have k2 := h 2
  have k3 := h 3
  have k4 := h 4
  have k5 := h 5
  simp [skewCoord] at k0 k1 k2 k3 k4 k5
  apply hw
  rw [key w, quadraticForm_combination]
  have r1 : q e₃ = 0 := by linarith
  have r2 : q e₁ = 0 := by linarith
  have r3 : q e₂ = 0 := by linarith
  have r4 : QuadraticMap.polar q e₁ e₃ = 0 := by linarith
  have r5 : QuadraticMap.polar q e₂ e₃ = 0 := by linarith
  have r6 : QuadraticMap.polar q e₁ e₂ = 0 := by linarith
  rw [r1, r2, r3, r4, r5, r6]
  ring

/-- The hexagon is combinatorially equivalent to the hexagon of `pascalPolytope`. -/
theorem nonempty_orderIso_skewHexagon :
    Nonempty (FaceLattice pascalHexagon.1 ≃o FaceLattice skewHexagon) :=
  (nonempty_orderIso_iff_of_affineDim_eq_two (isPolytope_pascalPolytope.of_isFace pascalHexagon.2)
    affineDim_pascalHexagon isPolytope_skewHexagon affineDim_skewHexagon).2
      (ncard_extremePoints_pascalHexagon.trans ncard_extremePoints_skewHexagon.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The shape of a face of dimension two cannot be prescribed** (G. M. Ziegler, *Lectures on
Polytopes*, Example 6.23): in no polytope `P'` that is combinatorially equivalent to
`pascalPolytope` the face that corresponds to the hexagon is the image of `skewHexagon` under an
admissible projective map that is injective on `skewHexagon`. -/
theorem image_projectiveMap_skewHexagon_ne {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice pascalPolytope ≃o FaceLattice P')
    {T : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E × ℝ} (hT : skewHexagon ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) skewHexagon) :
    projectiveMap T '' skewHexagon ≠ (e pascalHexagon).1 := by
  intro h
  have h1 := liesOnConic_of_orderIso hP' e
  rw [← h, ← image_extremePoints_projectiveMap isPolytope_skewHexagon hT hinj] at h1
  exact not_liesOnConic_skewHexagon (h1.of_projectiveMap (extremePoints_subset.trans hT))

/-- The hexagon of a polytope that is combinatorially equivalent to `pascalPolytope` is not affinely
isomorphic to `skewHexagon`. -/
theorem image_affineMap_skewHexagon_ne {P' : Set E} (hP' : IsPolytope P')
    (e : FaceLattice pascalPolytope ≃o FaceLattice P') {f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E}
    (hinj : InjOn f skewHexagon) : f '' skewHexagon ≠ (e pascalHexagon).1 := by
  let T := projectiveBlock f.linear (f 0) 0 1
  have h1 : projectiveMap T = f := funext fun x => by
    rw [projectiveMap_projectiveBlock]
    simpa using (f.map_vadd 0 x).symm
  have h2 : skewHexagon ⊆ projectiveDomain T := fun x _ => by
    rw [mem_projectiveDomain, projectiveDenom_projectiveBlock]
    simp
  have h3 := image_projectiveMap_skewHexagon_ne hP' e h2 (by rwa [h1])
  rwa [h1] at h3

end TopComb.Polytopes
