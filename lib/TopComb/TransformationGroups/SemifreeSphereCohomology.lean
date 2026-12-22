module

public import TopComb.TransformationGroups.SemifreeSphereDimension
public import TopComb.Cech.UnitSpheres
public import TopComb.Cech.Homotopy
public import TopComb.Cech.FiniteDisjointUnion
public import TauCeti.AlgebraicTopology.Sphere.Zero

/-!
# Cohomology and the fixed inclusion in the semifree example

The Čech sphere assertion holds in every nonnegative dimension, including
dimension zero. The inclusion of the fixed set is itself a homotopy
equivalence, and in particular induces an isomorphism on Čech cohomology.
-/

@[expose] public section

noncomputable section

namespace TopComb.SemifreeSphere

open Cech MulAction CategoryTheory TauCeti
open scoped Classical unitInterval

attribute [local instance] sphere_T2 sphere_compact

variable (p : ℕ) [Fact p.Prime]

private theorem sphere_two_points (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [Fintype Y] (h : Fintype.card Y = 2) : IsModCohomologySphere p Y 0 := by
  let M := Smith.fieldCoeff.{0, 0} (ZMod p)
  have hpt (i : ℕ) (y : Y) :
      rankENat (ZMod p) (cohomology PUnit.{1} ↥({y} : Set Y) ∅ M i) =
      if i = 0 then 1 else 0 := by
    cases i with
    | zero => exact rankENat_cohomology_singleton_zero p y
    | succ i =>
      have := subsingleton_cohomology_singleton M y i
      exact rankENat_eq_zero
  intro i
  rw [rankENat_cohomology_eq_sum Finset.univ M (fun y : Y => {y}) isClosed_empty
    (fun _ _ => isClosed_singleton) ?_ ?_ i]
  · simp only [Set.preimage_empty, hpt, Finset.sum_const, Finset.card_univ, h]
    split <;> simp
  · intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  · ext
    simp

theorem sphere_cech (n : ℕ) : IsModCohomologySphere p (TopCat.sphere.{0} n) n := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  change IsModCohomologySphere p (ULift.{0} (Metric.sphere (0 : E) 1)) n
  apply IsModCohomologySphere.of_homeomorph Homeomorph.ulift.symm
  by_cases hn : n = 0
  · subst n
    obtain ⟨x, hx⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
    have hmem : x ∈ Metric.sphere (0 : E) 1 := by simpa using hx
    have hne : x ≠ -x := by
      intro h
      have he : (2 : ℝ) • x = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact h
      have hz := (smul_eq_zero.mp he).resolve_left two_ne_zero
      simp [hz] at hx
    rw [TauCeti.sphere_eq_pair_of_finrank_eq_one (by simp [E]) hmem]
    exact sphere_two_points p _ (by simp [hne])
  exact isModCohomologySphere_sphere p (by simp [E]) hn

variable (G : Type) [Group G]

/-- The fixed inclusion is a homotopy equivalence for every choice of base. -/
def fixedEquiv [Nontrivial G] (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv (fixedPoints G (Space G Y)) (Space G Y) :=
  (fixedHomeomorph G Y).toHomotopyEquiv.trans (projection G Y).symm

theorem fixedEquiv_apply [Nontrivial G] (Y : Type) [TopologicalSpace Y]
    (x : fixedPoints G (Space G Y)) : fixedEquiv G Y x = x.val := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact Prod.ext ((smul_eq_iff G Y g hg x.val).mp (x.property g)).symm rfl

/-- The equivariant homotopy from the central retraction to the identity is
stationary on the entire fixed locus. -/
theorem deformation [Nontrivial G] (Y : Type) [TopologicalSpace Y] :
    Continuous (fun q : I × Space G Y => scale G Y q.1 q.2) ∧
      (∀ x : Space G Y, scale G Y 0 x ∈ fixedPoints G (Space G Y)) ∧
      (∀ x : Space G Y, scale G Y 1 x = x) ∧
      (∀ (t : I) (g : G) (x : Space G Y), scale G Y t (g • x) = g • scale G Y t x) ∧
      ∀ (t : I) (x : Space G Y), x ∈ fixedPoints G (Space G Y) → scale G Y t x = x := by
  refine ⟨continuous_scale G Y, ?_, ?_, scale_smul G Y, ?_⟩
  · intro x
    have h : scale G Y 0 x = (origin G, x.2) :=
      Prod.ext (Subtype.ext (funext fun i => zero_mul (x.1.val i))) rfl
    rw [h]
    exact fun _ => rfl
  · intro x
    exact Prod.ext (Subtype.ext (funext fun i => one_mul (x.1.val i))) rfl
  · intro t x hx
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have he : x = (origin G, x.2) := Prod.ext ((smul_eq_iff G Y g hg x).mp (hx g)) rfl
    exact (congrArg (scale G Y t) he).trans ((scale_origin G Y t x.2).trans he.symm)

omit [Group G] in
/-- The example is also an integral singular homology sphere in every dimension,
including zero. -/
theorem reduced_homology (n : ℕ) :
    let R := ModuleCat.of ℤ ℤ
    let X := TopCat.of (Space G (TopCat.sphere.{0} n))
    Nonempty ((reducedSingularHomologyFunctor R n).obj X ≅ R) ∧
      ∀ j, j ≠ n → Limits.IsZero ((reducedSingularHomologyFunctor R j).obj X) := by
  let R := ModuleCat.of ℤ ℤ
  let e := projection G (TopCat.sphere.{0} n)
  refine ⟨⟨e.reducedSingularHomologyIso R n ≪≫ reducedSingularHomologyTopCatSphereIso R n⟩,
    fun j hj => ?_⟩
  exact (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R hj).of_iso
    (e.reducedSingularHomologyIso R j)

omit [Group G] in
/-- The whole space is a mod-`p` Čech cohomology sphere. -/
theorem space_cech (n : ℕ) :
    IsModCohomologySphere p (Space G (TopCat.sphere.{0} n)) n := by
  intro i
  rw [← sphere_cech p n i]
  exact (rankENat_congr (cohomologyIsoOfHomotopyEquiv .rel (Smith.fieldCoeff.{0, 0} (ZMod p))
    i (projection G (TopCat.sphere.{0} n))).toLinearEquiv).symm

/-- The fixed set is a mod-`p` Čech cohomology sphere of the same dimension. -/
theorem fixed_cech [Nontrivial G] (n : ℕ) :
    IsModCohomologySphere p (fixedPoints G (Space G (TopCat.sphere.{0} n))) n :=
  (sphere_cech p n).of_homeomorph (fixedHomeomorph G _).symm

/-- The action is nontrivial and semifree, the space is compact and of
finite covering dimension, and the fixed inclusion has degree one. -/
theorem example_semifree [Finite G] [Nontrivial G] (n : ℕ) :
    let X := Space G (TopCat.sphere.{0} n)
    CompactSpace X ∧ T2Space X ∧ HasCoveringDimLE X (n + 1) ∧
      (∃ x : X, stabilizer G x = ⊥) ∧
      (∀ (g : G) (x : X), g ≠ 1 → g • x = x → x ∈ fixedPoints G X) ∧
      IsModCohomologySphere p X n ∧ IsModCohomologySphere p (fixedPoints G X) n ∧
      (sphereInclusion G n).sphereDegree = 1 ∧ ((sphereInclusion G n).sphereDegree : ZMod p) ≠ 0 :=
  ⟨inferInstance, inferInstance, sphere_dimension G n,
    free_orbit G _ (nonempty_of_isModCohomologySphere (sphere_cech p n)).some,
    semifree G _, space_cech p G n, fixed_cech p G n, degree_one G n, degree_nonzero G n p⟩

end TopComb.SemifreeSphere
