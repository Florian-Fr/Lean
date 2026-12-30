module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientHomology
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientFirstHomology
public import TopComb.MetricThickening.CriticalSphere.TetrahedralHomology
public import TopComb.MetricThickening.CriticalSphere.Theorem54
public import TauCeti.AlgebraicTopology.Singular.Sphere

public section

/-!
# Top integral homology of simplex rotation quotients

In dimension `n ≥ 3` the first integral homology of the rotation quotient
vanishes. Hence its fundamental group acts trivially on the two local
orientations, since their permutation group is abelian. The orientation
gives an integral fundamental class. The circle and tetrahedral computations
give the low-dimensional cases, and the shift in Remark 5.6 gives the top
integral homology of the critical sphere thickenings.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module TauCeti TopComb TopComb.Discontinuity
open scoped ContinuousMap

namespace TopComb.CriticalSphere

open RegularFrame

private abbrev RotationModel (n : ℕ) := EuclideanSpace ℝ (Fin ((n + 1).choose 2))

local instance (n : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin ((n + 1).choose 2)))
    (SimplexRotationQuotient n) := rotationQuotientChartedSpace n

local instance (n : ℕ) : T2Space (SimplexRotationQuotient n) :=
  (simplexModuliHomeomorph n).symm.t2Space

local instance (n : ℕ) : PathConnectedSpace (SimplexRotationQuotient n) :=
  inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))

local instance (n : ℕ) : CompactSpace (SimplexRotationQuotient n) := by
  let := compactSpace_rotation n
  exact inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))

/-- For `n ≥ 3`, the integral orientation obtained by extending one local orientation by
transport. The first homology vanishes, so transport around any loop is trivial. -/
def rotationQuotientOrientation (n : ℕ) (hn : 3 ≤ n) :
    HomologicalOrientation (SimplexRotationQuotient n) (EuclideanSpace ℝ (Fin ((n + 1).choose 2)))
      ((n + 1).choose 2) := by
  let X := SimplexRotationQuotient n
  let E := RotationModel n
  let d := (n + 1).choose 2
  let x : X := QuotientGroup.mk (1 : Rotation n)
  let L := LocalOrientation X x d
  let e := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ))
    (chartAt E x) (mem_chart_source E x)
  have hL : Nat.card L = 2 := nat_card_localOrientation (by simpa [E, RotationModel, d] using e)
  have hLpos : 0 < Nat.card L := by rw [hL]; decide
  let z : L := (Nat.card_pos_iff.mp hLpos).1.some
  letI : Finite L := (Nat.card_pos_iff.mp hLpos).2
  have hperm : Nat.card (Equiv.Perm L) = 2 := by rw [Nat.card_perm, hL]; rfl
  letI : IsCyclic (Equiv.Perm L) := isCyclic_of_prime_card hperm
  letI : CommGroup (Equiv.Perm L) := IsCyclic.commGroup
  let ρ : FundamentalGroup X x →* Equiv.Perm L :=
    { toFun := fun p => localOrientationTransport X E d p.toArrow
      map_one' := localOrientationTransport_id X E d _
      map_mul' := fun p q => localOrientationTransport_comp X E d q.toArrow p.toArrow }
  haveI : Subsingleton (((singularChains ℤ).obj (TopCat.of X)).homology 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_rotationQuotientFirstHomology n hn)
  haveI : Subsingleton (Group.Abelianization (FundamentalGroup X x)) :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of X) x).injective.subsingleton
  have hρ (p : FundamentalGroup X x) : ρ p = 1 := by
    have h : Group.Abelianization.of p = 1 := Subsingleton.elim _ _
    simpa only [Group.Abelianization.lift_apply_of, map_one] using
      congrArg (Group.Abelianization.lift ρ) h
  let γ (y : X) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  refine ⟨fun y => localOrientationTransport X E d (γ y) z, ?_⟩
  intro a b f
  change localOrientationTransport X E d f (localOrientationTransport X E d (γ a.as) z) =
    localOrientationTransport X E d (γ b.as) z
  let p : FundamentalGroup X x := End.of (γ a.as ≫ f ≫ inv (γ b.as))
  have hp : p.toArrow ≫ γ b.as = γ a.as ≫ f := by
    change (γ a.as ≫ f ≫ inv (γ b.as)) ≫ γ b.as = γ a.as ≫ f
    simp
  rw [← Equiv.trans_apply, ← localOrientationTransport_comp, ← hp,
    localOrientationTransport_comp, Equiv.trans_apply]
  change localOrientationTransport X E d (γ b.as) (ρ p z) = _
  rw [hρ]
  rfl

private def integralHomologySphereTopIso (k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (Examples.Sphere (k + 1)))).homology (k + 1) ≅
      ModuleCat.of ℤ ℤ :=
  ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app _).symm ≪≫
    reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
      (EuclideanSpace.basisFun (Fin (k + 2)) ℝ)

private def rotationQuotientCircleTopIso :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 1))).homology 1 ≅
      ModuleCat.of ℤ ℤ := by
  let e := (theorem_5_4_circle_chordal (E := SphereAmbient 1) (by simp [SphereAmbient])).some
  have eq : Real.sqrt (2 + 2 / (((1 : ℕ) : ℝ) + 1)) = Real.sqrt 3 := by norm_num
  let Y (r : ℝ) := TopCat.of (ComplexThickening (vietorisRipsLe (Examples.Sphere 1) r))
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)
  exact (criticalChordalSphereHomologySuccIso 1 0).symm ≪≫
    H.mapIso (eqToIso (congrArg Y eq)) ≪≫ e.singularHomologyIso (ModuleCat.of ℤ ℤ) 3 ≪≫
    integralHomologySphereTopIso 2

/-- The top integral homology of `SO(n+1)/A_{n+2}` is infinite cyclic. -/
def rotationQuotientTopHomologyLinearEquiv (n : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2) ≃ₗ[ℤ] ℤ := by
  match n with
  | 0 =>
    exact (asIso ((TopCat.of (SimplexRotationQuotient 0)).singularHomology₀ε
      (ModuleCat.of ℤ ℤ))).toLinearEquiv
  | 1 => exact rotationQuotientCircleTopIso.toLinearEquiv
  | 2 =>
    exact (tetrahedralSpaceHomeomorph.symm.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of ℤ ℤ) 3).toLinearEquiv.trans binaryTetrahedralThirdHomologyLinearEquiv
  | n + 3 =>
    let X := TopCat.of (SimplexRotationQuotient (n + 3))
    let d := (n + 3 + 1).choose 2
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) d) ⋙ (evaluation _ _).obj X
    let e := (H.mapIso (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).toLinearEquiv
    let o := rotationQuotientOrientation (n + 3) (by omega)
    exact e.trans (o.fundamentalClassEquiv (by simp)).symm

/-- The top integral homology of the critical geodesic thickening is infinite cyclic
for every `n ≥ 1`. -/
def criticalGeodesicSphereTopHomologyLinearEquiv (n : ℕ) (hn : 1 ≤ n) :
    ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology
      ((n + 1).choose 2 + (n + 1)) ≃ₗ[ℤ] ℤ := by
  let k := (n + 1).choose 2 - 1
  have hk : (n + 1).choose 2 = k + 1 := by
    have h : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
    dsimp [k]
    omega
  have h := (criticalGeodesicSphereHomologySuccIso n k).toLinearEquiv
  have t := rotationQuotientTopHomologyLinearEquiv n
  rw [hk] at t
  rw [hk, Nat.add_right_comm k 1 (n + 1)]
  exact h.trans t

/-- The top integral homology of the critical chordal thickening is infinite cyclic
for every `n ≥ 1`. -/
def criticalChordalSphereTopHomologyLinearEquiv (n : ℕ) (hn : 1 ≤ n) :
    ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n) (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology
      ((n + 1).choose 2 + (n + 1)) ≃ₗ[ℤ] ℤ := by
  let k := (n + 1).choose 2 - 1
  have hk : (n + 1).choose 2 = k + 1 := by
    have h : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
    dsimp [k]
    omega
  have h := (criticalChordalSphereHomologySuccIso n k).toLinearEquiv
  have t := rotationQuotientTopHomologyLinearEquiv n
  rw [hk] at t
  rw [hk, Nat.add_right_comm k 1 (n + 1)]
  exact h.trans t

end TopComb.CriticalSphere
