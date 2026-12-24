module

public import TopComb.TransformationGroups.ExercisesIOrbitTypesSigma
public import TopComb.TransformationGroups.ExercisesIEquivariantApproximation
public import TopComb.TransformationGroups.ExercisesIDegreeZeroSymmetric

/-!
# Exercises for Chapter I: orbit types, simplicial approximation, a map of degree zero

Statements of Exercises 3, 6 and 7 of Chapter I of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 68–69.

* Exercise I.3 (p. 68): `exercise_I_3`. `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, as in Section
  I.7; `S^{n-1}` and `V_{n,2}` with their `O(n)`-actions are `TopComb.orthogonalUnitSphere n` and
  `TopComb.orthogonalFramePairs n` (the orthonormal pairs of vectors of `ℝⁿ`), and `O(n - r)` is
  `TopComb.orthogonalStabilizer n r`, the subgroup fixing the first `r` basis vectors.
* Exercise I.6 (p. 68): `exercise_I_6`, the Equivariant Simplicial Approximation Theorem. The
  condition `(*)` is `TopComb.FixesInvariantFaces`; `|K|` has the weak topology, and `K⁽ʳ⁾` is
  `TopComb.iteratedSubdivision r K`, with the homeomorphism
  `TopComb.iteratedSubdivisionHomeomorph r K` of `|K⁽ʳ⁾|` with `|K|`. The complex `K` has finitely
  many vertices in the second part, so that one `r` serves for all simplices; `L` is arbitrary.
* Exercise I.7 (p. 69): `exercise_I_7`. The space `ℝ⁵` is `TopComb.symmetricTraceless 3`, the
  symmetric real `3 × 3` matrices of trace `0`, with the action `x ↦ g x g⁻¹` of `SO(3)`
  (`TopComb.symmetricTracelessRepresentation 3`). The degree of a proper map is
  `TauCeti.HomologicalOrientation.degree`, defined by local homology. The map is given by the
  formula `f(x) = x² - (tr(x²)/3) I`; the hint in the book describes another construction, by an
  extension from a cross section.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TopComb

namespace CompactTransformationGroups

universe u w

/-- **Exercise I.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 68), `n ≥ 2`. In
the examples of Section I.7, for any homeomorphism `h` of `Σ_k^{2n-1}/O(n)` with `D²`, the orbits
corresponding to boundary points of `D²` have the orbit type of `S^{n-1} = O(n)/O(n - 1)`, and
those corresponding to interior points have the orbit type of `V_{n,2} = O(n)/O(n - 2)`: the
isotropy groups are conjugate to `O(n - 1)`, respectively `O(n - 2)`, and the orbits are equivalent
to `S^{n-1}`, respectively `V_{n,2}`. -/
theorem exercise_I_3 {n : ℕ} (hn : 2 ≤ n) (k : ℤ)
    (h : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) ≃ₜ closedBall (0 : ℂ) 1)
    (z : SigmaSpace n k) :
    (‖(h (Quotient.mk _ z) : ℂ)‖ = 1 →
      orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = OrbitType.mk (orthogonalStabilizer n 1) ∧
        Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
          (orbit (orthogonalGroup (Fin n) ℝ) z) (orthogonalUnitSphere n))) ∧
    (‖(h (Quotient.mk _ z) : ℂ)‖ < 1 →
      orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = OrbitType.mk (orthogonalStabilizer n 2) ∧
        Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
          (orbit (orthogonalGroup (Fin n) ℝ) z) (orthogonalFramePairs n))) :=
  ⟨SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_boundary hn h,
    SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_interior hn h⟩

section ExerciseI6

attribute [local instance] AbstractSimplicialComplex.faceMulAction
  AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.IsSimplicialAction.barycentricSubdivision
  iteratedVertexMulAction isSimplicialAction_iteratedSubdivision

/-- **Exercise I.6** (Bredon, *Introduction to Compact Transformation Groups*, p. 68), the
**Equivariant Simplicial Approximation Theorem**. Let the discrete group `G` act simplicially on
simplicial complexes. The condition `(*)` on `K` is: if `g(σ) = σ` for a simplex `σ`, then `g`
leaves `σ` pointwise fixed.

1. The first barycentric subdivision `K'` satisfies `(*)`.
2. Let `K` have finitely many vertices, let `L` satisfy `(*)`, and let `f : |K| → |L|` be an
  equivariant map. For suitable `r` there is an equivariant simplicial map `φ : K⁽ʳ⁾ → L` that is a
  simplicial approximation of `f` (`|φ|(x)` lies in the carrier of `f(x)`, for `x` in
  `|K⁽ʳ⁾| = |K|`), and `|φ|` is equivariantly homotopic to `f`. -/
theorem exercise_I_6 {G : Type w} [Group G] :
    (∀ {V : Type u} (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G],
      FixesInvariantFaces K.barycentricSubdivision G) ∧
    ∀ {V W : Type u} [Finite V] [DecidableEq W] {K : AbstractSimplicialComplex V}
      {L : AbstractSimplicialComplex W} [MulAction G V] [MulAction G W] [K.IsSimplicialAction G]
      [L.IsSimplicialAction G], FixesInvariantFaces L G →
      ∀ f : C(K.Realization, L.Realization), (∀ (g : G) x, f (g • x) = g • f x) →
      ∃ (r : ℕ) (φ : PreAbstractSimplicialComplex.SimplicialMap
          (iteratedSubdivision r K).toPreAbstractSimplicialComplex
          L.toPreAbstractSimplicialComplex),
        (∀ (g : G) v, φ (g • v) = g • φ v) ∧
        (∀ x : K.Realization,
          (φ.realizationMap ((iteratedSubdivisionHomeomorph r K).symm x)).1.support ⊆
            (f x).1.support) ∧
        ∃ H : (φ.realizationMap.comp ⟨(iteratedSubdivisionHomeomorph r K).symm,
            (iteratedSubdivisionHomeomorph r K).symm.continuous⟩).Homotopy f,
          ∀ (g : G) t x, H (t, g • x) = g • H (t, x) :=
  ⟨fun K => fixesInvariantFaces_barycentricSubdivision K,
    fun hL f hf => exists_equivariant_simplicial_approximation_iteratedSubdivision hL f hf⟩

end ExerciseI6

/-- **Exercise I.7** (Bredon, *Introduction to Compact Transformation Groups*, p. 69). For the
`5`-dimensional representation of `SO(3)` on the symmetric `3 × 3` matrices of trace `0` by
`x ↦ g x g⁻¹` there is an equivariant proper map `f` of this space to itself with `f⁻¹(0) = {0}`
and of degree `0`: in linear coordinates `e` identifying the space with `ℝ⁵`, and for any
orientations of `ℝ⁵`, the degree is `0`. -/
theorem exercise_I_7 :
    Module.finrank ℝ (symmetricTraceless 3) = 5 ∧
    (∀ (g : specialOrthogonalGroup (Fin 3) ℝ) (x : symmetricTraceless 3),
      (symmetricTracelessRepresentation 3 g x : Matrix (Fin 3) (Fin 3) ℝ) =
        g * x * (g⁻¹ : specialOrthogonalGroup (Fin 3) ℝ)) ∧
    ∃ f : C(symmetricTraceless 3, symmetricTraceless 3),
      (∀ g x, f (symmetricTracelessRepresentation 3 g x) =
        symmetricTracelessRepresentation 3 g (f x)) ∧
      IsProperMap f ∧ f ⁻¹' {0} = {0} ∧
      ∀ (e : symmetricTraceless 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
        (o o' : TauCeti.HomologicalOrientation (EuclideanSpace ℝ (Fin 5))
          (EuclideanSpace ℝ (Fin 5)) 5),
        o.degree o' finrank_euclideanSpace_fin
          ((⟨e, e.continuous⟩ : C(symmetricTraceless 3, EuclideanSpace ℝ (Fin 5))).comp
            (f.comp (⟨e.symm, e.symm.continuous⟩ :
              C(EuclideanSpace ℝ (Fin 5), symmetricTraceless 3)))) = 0 :=
  ⟨finrank_symmetricTraceless_three, symmetricTracelessRepresentation_apply 3, tracelessSquare,
    tracelessSquare_equivariant, isProperMap_tracelessSquare,
    Set.ext fun _ => tracelessSquare_eq_zero_iff, degree_tracelessSquare⟩

end CompactTransformationGroups
