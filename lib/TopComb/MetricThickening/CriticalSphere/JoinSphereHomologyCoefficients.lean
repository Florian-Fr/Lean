module

public import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology

import all TopComb.MetricThickening.CriticalSphere.JoinSphereHomology  -- reuse the join chart and retraction

public section

/-!
# The critical join homology shift with abelian coefficients

The neighborhood chart in the join identifies the relative groups with those
of a trivial vector bundle. The Thom isomorphism gives the shift with any
abelian coefficient group.

With integral coefficients this is the homology shift of Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open CategoryTheory Limits Set Real TauCeti TopComb TopComb.Discontinuity
open TopologicalSpace
open scoped Classical ContinuousMap unitInterval

namespace TopComb.CriticalSphere

open RegularFrame

section Shift

open QuotientJoin

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- Joining a nonempty compact Hausdorff space with the `n`-sphere shifts each positive
homology degree with abelian coefficients by `n + 1`. -/
def sphereJoinHomologySuccIsoCoefficients (n k : ℕ) (m : M) (R : ModuleCat.{0} ℤ) :
    ((TopCat.toSSet.obj (TopCat.of (QuotientJoin (Examples.Sphere n) M))).homology R
        ((k + (n + 1)) + 1)) ≅ (TopCat.toSSet.obj (TopCat.of M)).homology R (k + 1) := by
  letI : Nonempty (AngSphere (SphereAmbient n)) := ⟨referenceSimplexVertex n 0⟩
  let J := TopCat.of (QuotientJoin (AngSphere (SphereAmbient n)) M)
  let U : Set J := nearY
  let V : Set J := nearX
  let P := TopPair.ofSubset V
  let d := k + (n + 1)
  let e₀ := (QuotientJoin.congr (AngSphere.homeomorph (E := SphereAmbient n)).symm
    (Homeomorph.refl M)).toHomotopyEquiv
  let e₁ := (nearXHomotopyEquiv (X := AngSphere (SphereAmbient n)) m).trans
    (AngSphere.homeomorph (E := SphereAmbient n)).toHomotopyEquiv
  have hzero (j : ℕ) (hj : j ≠ n) :
      IsZero ((reducedSingularHomologyFunctor R j).obj P.snd) :=
    (isZero_reducedSingularHomologyFunctor_sphere_of_ne R
      (E := SphereAmbient n) (by simp [SphereAmbient]) hj).of_iso
        (e₁.reducedSingularHomologyIso R j)
  have hπ : IsIso (P.singularHomologyπ R (d + 1)) :=
    TopPair.isIso_singularHomologyπ (P := P) (R := R)
      (hzero (d + 1) (by dsimp [d]; omega)) (hzero d (by dsimp [d]; omega))
  have hcover : interior U ∪ interior V = univ := by
    dsimp [U, V]
    rw [isOpen_nearY.interior_eq, isOpen_nearX.interior_eq]
    exact nearY_union_nearX
  have hexc := TopPair.isIso_singularHomologyMap_excisionMap R U V hcover (d + 1)
  let exc := TopPair.singularHomologyMap (TopPair.excisionMap U V) R (d + 1)
  let e : prodThomPair M (SphereAmbient n) ≅ TopPair.interPair U V :=
    TopPair.ofSubsetIso nearYChart nearYChart_mem_nearX
  exact e₀.singularHomologyIso R (d + 1) ≪≫
    @asIso _ _ _ _ (P.singularHomologyπ R (d + 1)) hπ ≪≫
    (@asIso _ _ _ _ exc hexc).symm ≪≫
    TopPair.singularHomologyMapIso R e.symm (d + 1) ≪≫
    prodThomPairSingularHomologyIso R M (SphereAmbient n) (k + 1) (d + 1)
      (by simp [d, SphereAmbient]; omega)

end Shift

private def simplexRotationJoinHomologySuccIsoCoefficients (n k : ℕ) (R : ModuleCat.{0} ℤ) :
    (TopCat.toSSet.obj (TopCat.of (QuotientJoin (Examples.Sphere n)
      (SimplexRotationQuotient n)))).homology R ((k + (n + 1)) + 1) ≅
      (TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient n))).homology R (k + 1) := by
  letI := compactSpace_rotation n
  letI : CompactSpace (SimplexRotationQuotient n) :=
    inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))
  letI := (simplexModuliHomeomorph n).symm.t2Space
  exact sphereJoinHomologySuccIsoCoefficients n k (QuotientGroup.mk (1 : Rotation n)) R

/-- The homology shift with arbitrary abelian coefficients in positive degrees, for the
geodesic critical thickening. -/
def criticalGeodesicSphereHomologySuccIsoCoefficients (n k : ℕ) (R : ModuleCat.{0} ℤ) :
    (TopCat.toSSet.obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology R ((k + (n + 1)) + 1) ≅
      (TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient n))).homology R (k + 1) :=
  (theorem_5_4_geodesic n).singularHomologyIso R ((k + (n + 1)) + 1) ≪≫
    simplexRotationJoinHomologySuccIsoCoefficients n k R

/-- The homology shift with arbitrary abelian coefficients in positive degrees, for the
chordal critical thickening. -/
def criticalChordalSphereHomologySuccIsoCoefficients (n k : ℕ) (R : ModuleCat.{0} ℤ) :
    (TopCat.toSSet.obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology R ((k + (n + 1)) + 1) ≅
      (TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient n))).homology R (k + 1) :=
  (theorem_5_4_chordal n).singularHomologyIso R ((k + (n + 1)) + 1) ≪≫
    simplexRotationJoinHomologySuccIsoCoefficients n k R

end TopComb.CriticalSphere
