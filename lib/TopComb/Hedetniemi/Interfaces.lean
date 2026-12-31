module

public import TopComb.Hedetniemi.Height.PathComparison
public import TopComb.Index.Height
public import TopComb.Index.JoinAction
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Parametric inputs of the counterexamples to the topological Hedetniemi conjecture

Statements, for all parameters, that connect the steps of the construction. The space `P_r` of the
based nullhomotopies of the map of degree `2 ^ r` from the circle to the fixed circle of the sphere
`S^{1+kσ}` is `Pj circlePt circleSquare k r`, and the sphere is `ModelSphere k` with the involution
`reflect`.

* `SquaringVanishes k`: the squaring map of `Ω² S^{k+1}` is zero in mod-two cohomology of positive
  degree;
* `TrivialSignBundle k b`: the `k`-fold sum of the tautological line bundle over `ℝP^{b-1}` is
  trivial;
* `HeightInput k b r`: a finite free simplicial complex over `P_r` with a nonzero power
  `w ^ (k - 1 + r * b)` of its characteristic class;
* `NullFamilyObstruction r a`: no sphere of dimension `K + a - 1` with the antipodal involution maps
  equivariantly to `P_r` in sign dimension `K`;
* `LandweberDivisibility a ν`: the degrees on the fixed circles of the equivariant maps
  `S^{1+(q+a)σ} → S^{1+qσ}` are divisible by `2 ^ ν`.
-/

@[expose] public section

noncomputable section
open Set Topology Metric
open scoped unitInterval
open TopComb.Hedetniemi.Height
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

namespace TopComb.Hedetniemi

/-- The squaring map of the double loop space `Ω² S^{k+1}` is zero in mod-two cohomology of positive
degree. This is the statement of Lemma 6 of *Counterexamples to the topological Hedetniemi
conjecture*. -/
def SquaringVanishes (k : ℕ) : Prop :=
  ∀ i, 0 < i → ∀ a : TopComb.Height.H (DoubleLoop k) i,
    TopComb.Postnikov.pull (doubleLoopSquare k) TopComb.Height.R i a = 0

/-- The `k`-fold sum of the tautological line bundle over `ℝP^{b-1}` is trivial: there is a
continuous map `F` from the unit sphere of `ℝᵇ` to the orthogonal group `O(k)` with
`F (-z) = -F z`. -/
def TrivialSignBundle (k b : ℕ) : Prop :=
  ∃ F : C(Metric.sphere (0 : Height.W b) 1, Matrix (Fin k) (Fin k) ℝ),
    (∀ z, F z ∈ Matrix.orthogonalGroup (Fin k) ℝ) ∧ ∀ z, F (-z) = -F z

/-- There is a finite free simplicial `ℤ/2`-complex with an equivariant map to the space
`P_r = Pj circlePt circleSquare k r` of nullhomotopies and of height at least `k - 1 + r * b`. This
is the conclusion of Proposition 5 of *Counterexamples to the topological Hedetniemi conjecture*. -/
def HeightInput (k b r : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
    (K : AbstractSimplicialComplex T) (_ : K.IsSimplicialAction ℤˣ),
    IsCancelSMul ℤˣ K.Realization ∧ Z2.HeightGE K.Realization (k - 1 + r * b) ∧
    ∃ f : C(K.Realization, Pj circlePt circleSquare k r), ∀ x, f ((-1 : ℤˣ) • x) = Height.flip (f x)

/-- For every `K` there is no equivariant map from the unit sphere of `ℝ^{K+a}` with the antipodal
involution to the space `P_r = Pj circlePt circleSquare K r` of nullhomotopies in sign
dimension `K`. -/
def NullFamilyObstruction (r a : ℕ) : Prop :=
  ∀ K, ¬∃ f : C(Metric.sphere (0 : Height.W (K + a)) 1, Pj circlePt circleSquare K r),
    ∀ z, f (-z) = Height.flip (f z)

/-- The degree of a self-map of the fixed circle. -/
def fixedCircleDegree (g : C(FixedCircle, FixedCircle)) : ℤ :=
  ContinuousMap.circleDegree
    ((TauCeti.EuclideanSpace.sphereHomeomorphCircle : C(FixedCircle, Circle)).comp
      (g.comp (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm : C(Circle, FixedCircle))))

/-- For all `q`, every equivariant map `S^{1+(q+a)σ} → S^{1+qσ}` of model spheres has a degree on
the fixed circles that is divisible by `2 ^ ν`. With the exponent `ν = ν(a)` of the
theorem of Landweber (*On equivariant maps between spheres with involutions*, Theorem 2.2) this is
the unstable form of Theorem 10 of *Counterexamples to the topological Hedetniemi conjecture*. -/
def LandweberDivisibility (a ν : ℕ) : Prop :=
  ∀ (q : ℕ) (f : C(ModelSphere (q + a), ModelSphere q)), (∀ x, f (reflect x) = reflect (f x)) →
    ∀ g : C(FixedCircle, FixedCircle), (∀ x, f (inclusion x) = inclusion (g x)) →
      (2 : ℤ) ^ ν ∣ fixedCircleDegree g

end TopComb.Hedetniemi
