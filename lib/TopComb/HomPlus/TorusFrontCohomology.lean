module

public import TopComb.HomPlus.TorusFrontCircle
public import TopComb.HomPlus.TorusFrontCircular
public import TopComb.Cohomology.PathConnectedDegreeZero
public import TopComb.Cohomology.Singular
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import Mathlib.Analysis.Complex.Circle

/-!
# The cohomology of the complex of torus fronts

Let `m, n ≥ 1` and `m + n > m g`. The complex of torus fronts, the complex of the thin flips and the
complex of selections of `m` points of a circular `(m + n)`-set at distances at least `g` are
homotopy equivalent to the circle. Hence their cohomology with coefficients in a module `M` is `M`
in the degrees `0` and `1`, and `0` in the other degrees.

* `cohomology_frontComplex`, `cohomology_thinComplex`, `cohomology_circularCell`.
* `nonempty_homotopyEquiv_circularCell`: the homotopy type of the complex of selections.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.5, p. 366.
-/

@[expose] public section

open CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.TorusFront

/-- **The cohomology of a space that is homotopy equivalent to the circle**, with coefficients in a
module `M`: it is `M` in the degrees `0` and `1`, and `0` in the other degrees. -/
theorem cohomology_of_homotopyEquiv_circle {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    {X : Type} [TopologicalSpace X] (e : X ≃ₕ Circle) :
    Nonempty (Postnikov.H X M 0 ≃ₗ[R] M) ∧ Nonempty (Postnikov.H X M 1 ≃ₗ[R] M) ∧
      ∀ q, 2 ≤ q → IsZero (Postnikov.H X M q) := by
  let f : X ≃ₕ TopCat.sphere.{0} 1 := e.trans
    (Homeomorph.ulift.trans TauCeti.EuclideanSpace.sphereHomeomorphCircle).symm.toHomotopyEquiv
  let i (q : ℕ) := (f.singularCohomologyIso (ModuleCat.of R R) R M q).toLinearEquiv
  have : PathConnectedSpace (TopCat.sphere.{0} 1) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by omega)
  refine ⟨⟨(i 0).symm.trans (cohomologyZeroEquiv _ M)⟩,
    ⟨(i 1).symm.trans (TauCeti.singularCohomologyTopCatSphereEquiv R M 0)⟩,
    fun q hq => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact (TauCeti.isZero_singularCohomology_topCatSphere_of_ne R M 1 q
    (by omega)).of_iso (f.singularCohomologyIso (ModuleCat.of R R) R M (q + 1)).symm

variable {m n g : ℕ} [NeZero (m + n)]

/-- **The cohomology of the complex of torus fronts** for `n > m (g - 1)`. -/
theorem cohomology_frontComplex {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hm : 0 < m)
    (hn : 0 < n) (hg : m * g < m + n) :
    let X := Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (frontComplex m n g))
    Nonempty (Postnikov.H X M 0 ≃ₗ[R] M) ∧ Nonempty (Postnikov.H X M 1 ≃ₗ[R] M) ∧
      ∀ q, 2 ≤ q → IsZero (Postnikov.H X M q) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_frontComplex hm hn hg
  exact cohomology_of_homotopyEquiv_circle M e

/-- **The cohomology of the complex of the thin flips** for `n > m (g - 1)`. -/
theorem cohomology_thinComplex {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hm : 0 < m)
    (hn : 0 < n) (hg : m * g < m + n) :
    let X := Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex
      (thinComplex m n g))
    Nonempty (Postnikov.H X M 0 ≃ₗ[R] M) ∧ Nonempty (Postnikov.H X M 1 ≃ₗ[R] M) ∧
      ∀ q, 2 ≤ q → IsZero (Postnikov.H X M q) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_thinComplex hm hn hg
  exact cohomology_of_homotopyEquiv_circle M e

omit [NeZero (m + n)] in
/-- **The complex of selections of `m` points of the circular `(m + n)`-set is homotopy equivalent
to the circle** for `n > m (g - 1)`. The space is the realization of the order complex of the cells,
that is, the barycentric subdivision. -/
theorem nonempty_homotopyEquiv_circularCell (hN : 3 ≤ m + n) (hm : 0 < m) (hn : 0 < n)
    (hg : 1 ≤ g) (h : m * g < m + n) :
    Nonempty (Realization (orderComplex (CircularCell m (m + n) g)) ≃ₕ Circle) := by
  classical
  have : NeZero (m + n) := ⟨by omega⟩
  have h' : 2 ≤ m ∨ g ≤ m + n := Or.inr ((Nat.le_mul_of_pos_left g hm).trans h.le)
  let e : CircularCell m (m + n) g ↪o Flip m n :=
    (circularIso hN hg h').symm.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have he : Set.range e = frontComplex m n g := by
    ext F
    constructor
    · rintro ⟨c, rfl⟩
      exact ((circularIso hN hg h').symm c).2
    · exact fun hF => ⟨circularIso hN hg h' ⟨F, hF⟩,
        congrArg Subtype.val ((circularIso hN hg h').symm_apply_apply ⟨F, hF⟩)⟩
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_frontComplex hm hn h
  exact ⟨((orderComplexHomeomorph e).trans (congrHomeomorph (by rw [he]))).toHomotopyEquiv.trans e'⟩

omit [NeZero (m + n)] in
/-- **The cohomology of the complex of selections of `m` points of the circular `(m + n)`-set** for
`n > m (g - 1)`. -/
theorem cohomology_circularCell {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hN : 3 ≤ m + n)
    (hm : 0 < m) (hn : 0 < n) (hg : 1 ≤ g) (h : m * g < m + n) :
    let X := Realization (orderComplex (CircularCell m (m + n) g))
    Nonempty (Postnikov.H X M 0 ≃ₗ[R] M) ∧ Nonempty (Postnikov.H X M 1 ≃ₗ[R] M) ∧
      ∀ q, 2 ≤ q → IsZero (Postnikov.H X M q) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_circularCell hN hm hn hg h
  exact cohomology_of_homotopyEquiv_circle M e

end TopComb.TorusFront
