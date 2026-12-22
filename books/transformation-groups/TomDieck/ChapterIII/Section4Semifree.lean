module

public import TopComb.TransformationGroups.SemifreeSphereCohomology

/-!
# Chapter III, Section 4. A semifree action with fixed inclusion of degree one

Take the product of an ordinary sphere with a union of coordinate intervals
indexed by the group. The common origin times the sphere is the fixed set.
We orient both homotopy spheres using the projection to the sphere factor.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.SemifreeSphere MulAction
open scoped unitInterval

/-- **Remark (4.42)** (p. 207). In every dimension including zero, the group
`ℤ/p × ℤ/p` admits a nontrivial semifree action on a compact finite-dimensional
mod-`p` Čech cohomology sphere whose fixed sphere has the same dimension.
The fixed inclusion has integral degree one and therefore nonzero degree mod `p`. -/
theorem remark_III_4_42 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let H := Multiplicative (ZMod p × ZMod p)
    let X := Space H (TopCat.sphere.{0} n)
    CompactSpace X ∧ T2Space X ∧ HasCoveringDimLE X (n + 1) ∧
      (∃ x : X, stabilizer H x = ⊥) ∧
      (∀ (g : H) (x : X), g ≠ 1 → g • x = x → x ∈ fixedPoints H X) ∧
      Cech.IsModCohomologySphere p X n ∧ Cech.IsModCohomologySphere p (fixedPoints H X) n ∧
      (sphereInclusion H n).sphereDegree = 1 ∧ ((sphereInclusion H n).sphereDegree : ZMod p) ≠ 0 :=
  example_semifree p (Multiplicative (ZMod p × ZMod p)) n

/-- **Remark (4.42)**, geometric construction. For every nontrivial group and
every base space, the fixed subspace is an equivariant deformation retract up
to reversing the homotopy parameter. -/
theorem deformation_III_4_42 (G : Type) [Group G] [Nontrivial G] (Y : Type)
    [TopologicalSpace Y] :
    Continuous (fun q : I × Space G Y => scale G Y q.1 q.2) ∧
      (∀ x : Space G Y, scale G Y 0 x ∈ fixedPoints G (Space G Y)) ∧
      (∀ x : Space G Y, scale G Y 1 x = x) ∧
      (∀ (t : I) (g : G) (x : Space G Y), scale G Y t (g • x) = g • scale G Y t x) ∧
      ∀ (t : I) (x : Space G Y), x ∈ fixedPoints G (Space G Y) → scale G Y t x = x :=
  deformation G Y

/-- In particular the actual fixed inclusion, for any base, is a homotopy
equivalence. -/
theorem inclusion_III_4_42 (G : Type) [Group G] [Nontrivial G] (Y : Type)
    [TopologicalSpace Y] :
    ∃ e : ContinuousMap.HomotopyEquiv (fixedPoints G (Space G Y)) (Space G Y),
      ∀ x, e x = x.val :=
  ⟨fixedEquiv G Y, fixedEquiv_apply G Y⟩

end TomDieck
