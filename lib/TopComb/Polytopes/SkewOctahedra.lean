module

public import TopComb.Polytopes.PrescribedCube
public import TopComb.Simplicial.Geometric

/-!
# An octahedron without four vertices in a plane

* `TopComb.Polytopes.regularOctahedron`, `TopComb.Polytopes.skewOctahedron`: the octahedron with
  the vertices `±e₁, ±e₂, ±e₃`, and an octahedron with other integral vertices.
* `TopComb.Polytopes.nonempty_orderIso_regularOctahedron_skewOctahedron`: they have isomorphic face
  lattices.
* `TopComb.Polytopes.affineIndependent_skewOctahedron`: **no four vertices of the skew octahedron
  lie in a plane.**
* `TopComb.Polytopes.affineIndependent_projectiveMap`: projective maps that are induced by
  injective linear maps preserve affine independence.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Examples 6.18 and 6.22.
-/

@[expose] public section

open Set Convex TopComb.Polytope Module

namespace TopComb.Polytopes

/-! ### Projective maps and affine independence -/

/-- **Projective maps preserve affine independence.** -/
theorem affineIndependent_projectiveMap {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E × ℝ →ₗ[ℝ] F × ℝ}
    (hT : Function.Injective T) {w : ι → E} (hw : AffineIndependent ℝ w)
    (hd : ∀ i, w i ∈ projectiveDomain T) : AffineIndependent ℝ fun i => projectiveMap T (w i) := by
  rw [Simplicial.affineIndependent_iff_linearIndependent_prod_one] at hw ⊢
  let S : ℝ × E →ₗ[ℝ] ℝ × F := (LinearEquiv.prodComm ℝ F ℝ).toLinearMap ∘ₗ T ∘ₗ
    (LinearEquiv.prodComm ℝ ℝ E).toLinearMap
  have hS : Function.Injective S := fun p q h =>
    Prod.swap_injective (hT (Prod.swap_injective h))
  have h1 := (hw.map' S (LinearMap.ker_eq_bot.2 hS)).units_smul
    fun i => (Units.mk0 _ (hd i).ne')⁻¹
  convert h1 using 1
  funext i
  have h2 := map_prod_one (hd i).ne'
  have h3 : S (1, w i) = projectiveDenom T (w i) • ((1 : ℝ), projectiveMap T (w i)) := by
    change (T (w i, 1)).swap = _
    rw [h2]
    rfl
  change _ = (projectiveDenom T (w i))⁻¹ • S (1, w i)
  rw [h3, smul_smul, inv_mul_cancel₀ (hd i).ne', one_smul]

/-! ### The two octahedra -/

/-- The vertices of the regular octahedron: four vertices of a square in cyclic order, and the
vertices above and below its center. -/
def regularOctahedronCoords : Fin 6 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- The vertices of the skew octahedron. -/
def skewOctahedronCoords : Fin 6 → ℤ × ℤ × ℤ :=
  ![(2, -1, -1), (-1, 2, 0), (-2, 0, 0), (0, -2, 0), (-1, 1, 2), (0, 0, -2)]

/-- The facets of an octahedron as sets of indices. -/
def octahedronFacets : Finset (Finset (Fin 6)) :=
  {{0, 1, 4}, {1, 2, 4}, {2, 3, 4}, {3, 0, 4}, {0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 0, 5}}

/-- **The regular octahedron** with the vertices `±e₁, ±e₂, ±e₃`. -/
noncomputable def regularOctahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull regularOctahedronCoords Finset.univ

/-- **The skew octahedron**, an octahedron without four vertices in a plane. -/
noncomputable def skewOctahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  latticeHull skewOctahedronCoords Finset.univ

theorem isPolytope_regularOctahedron : IsPolytope regularOctahedron := isPolytope_latticeHull _

theorem isPolytope_skewOctahedron : IsPolytope skewOctahedron := isPolytope_latticeHull _

theorem isFacetList_regularOctahedron :
    IsFacetList regularOctahedronCoords Finset.univ octahedronFacets := by
  decide +kernel

theorem isFacetList_skewOctahedron :
    IsFacetList skewOctahedronCoords Finset.univ octahedronFacets := by
  decide +kernel

theorem affineDim_skewOctahedron : affineDim skewOctahedron = 3 :=
  isFacetList_skewOctahedron.affineDim_eq

/-- Supporting functions of the vertices of the regular octahedron; with the constant `2` they are
supporting functions of the vertices of the skew octahedron. -/
def octahedronSupport (d : ℤ) : Fin 6 → ℤ × ℤ × ℤ × ℤ :=
  ![(-1, 0, 0, d), (0, -1, 0, d), (1, 0, 0, d), (0, 1, 0, d), (0, 0, -1, d), (0, 0, 1, d)]

theorem extremePoints_regularOctahedron :
    regularOctahedron.extremePoints ℝ = range (latticePoint regularOctahedronCoords) := by
  rw [regularOctahedron, extremePoints_latticeHull (octahedronSupport 1) (by decide +kernel)
    (by decide +kernel), Finset.coe_univ, image_univ]

theorem extremePoints_skewOctahedron :
    skewOctahedron.extremePoints ℝ = range (latticePoint skewOctahedronCoords) := by
  rw [skewOctahedron, extremePoints_latticeHull (octahedronSupport 2) (by decide +kernel)
    (by decide +kernel), Finset.coe_univ, image_univ]

/-- **The two octahedra are combinatorially equivalent.** -/
theorem nonempty_orderIso_regularOctahedron_skewOctahedron :
    Nonempty (FaceLattice regularOctahedron ≃o FaceLattice skewOctahedron) :=
  (exists_orderIso_latticeHull isFacetList_regularOctahedron isFacetList_skewOctahedron
    (by decide +kernel) (by decide +kernel) extremePoints_regularOctahedron
      extremePoints_skewOctahedron).nonempty

private theorem planeDet_skewOctahedron : ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k →
    j ≠ l → k ≠ l →
      let c := skewOctahedronCoords
      planeDet ((c i).1, (c j).1, (c k).1, (c l).1) ((c i).2.1, (c j).2.1, (c k).2.1, (c l).2.1)
        ((c i).2.2, (c j).2.2, (c k).2.2, (c l).2.2) (1, 1, 1, 1) ≠ 0 := by
  decide +kernel

/-- **No four vertices of the skew octahedron lie in a plane.** -/
theorem affineIndependent_skewOctahedron {σ : Fin 4 → Fin 6} (hσ : Function.Injective σ) :
    AffineIndependent ℝ fun a => latticePoint skewOctahedronCoords (σ a) := by
  rw [Simplicial.affineIndependent_iff_linearIndependent_prod_one, Fintype.linearIndependent_iff]
  intro k hk
  let c := skewOctahedronCoords
  have h0 : ∑ a, k a = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hk
  have h1 : ∑ a, k a • latticePoint skewOctahedronCoords (σ a) = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hk
  have h2 := fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h1
  have k0 := h2 0
  have k1 := h2 1
  have k2 := h2 2
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    latticePoint_zero, latticePoint_one, latticePoint_two] at h0 k0 k1 k2
  have hne : ∀ {a b : Fin 4}, a ≠ b → σ a ≠ σ b := fun h h' => h (hσ h')
  refine congrFun (eq_zero_of_planeDet_ne_zero (σ := ![
    ((c (σ 0)).1, (c (σ 1)).1, (c (σ 2)).1, (c (σ 3)).1),
    ((c (σ 0)).2.1, (c (σ 1)).2.1, (c (σ 2)).2.1, (c (σ 3)).2.1),
    ((c (σ 0)).2.2, (c (σ 1)).2.2, (c (σ 2)).2.2, (c (σ 3)).2.2), (1, 1, 1, 1)])
    (planeDet_skewOctahedron _ _ _ _ (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))) fun r => ?_)
  fin_cases r
  · exact (by simp only [coeffValue]; linear_combination k0 :
      coeffValue ((c (σ 0)).1, (c (σ 1)).1, (c (σ 2)).1, (c (σ 3)).1) k = 0)
  · exact (by simp only [coeffValue]; linear_combination k1 :
      coeffValue ((c (σ 0)).2.1, (c (σ 1)).2.1, (c (σ 2)).2.1, (c (σ 3)).2.1) k = 0)
  · exact (by simp only [coeffValue]; linear_combination k2 :
      coeffValue ((c (σ 0)).2.2, (c (σ 1)).2.2, (c (σ 2)).2.2, (c (σ 3)).2.2) k = 0)
  · exact (by simp only [coeffValue]; push_cast; linear_combination h0 :
      coeffValue (1, 1, 1, 1) k = 0)

theorem interior_skewOctahedron_nonempty : (interior skewOctahedron).Nonempty := by
  have hne : skewOctahedron.Nonempty := latticeHull_nonempty Finset.univ_nonempty
  refine isPolytope_skewOctahedron.convex.interior_nonempty_iff_affineSpan_eq_top.2 ?_
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hne)]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← affineDim_eq_finrank_direction_affineSpan, affineDim_skewOctahedron,
    finrank_euclideanSpace_fin]

end TopComb.Polytopes
