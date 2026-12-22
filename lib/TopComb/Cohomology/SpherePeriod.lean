module

public import TopComb.Cohomology.SpherePeriodIntegral
public import TopComb.Cohomology.SpherePeriodOrientation
public import TopComb.Cohomology.SpherePeriodOrder
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

/-!
# Periodic cohomology from free actions on spheres

T. tom Dieck, *Transformation Groups*, III (4.44), p. 208.

For an oriented positive-dimensional integral homology sphere with a
finite-dimensional free equivariant CW structure, the transgression of
the unit along cellular chains is a periodicity generator in integral Tate
cohomology. It also gives additive isomorphisms on ordinary group cohomology
and on singular cohomology of the classifying space in every positive degree.

The integral cohomology sphere version uses finite generation of the homology
groups, deduced here for finite equivariant CW complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set


namespace TopComb.SpherePeriod

variable {G : Type} [Group G] [Fintype G]



/-- Comparison with integral singular cohomology of the classifying space. -/
def toBase (G : Type) [Group G] [Fintype G] (d : ℕ) [NeZero d] :
    tateCohomology (𝟙_ (Rep ℤ G)) d ≃+ Coh (TopCat.of (TauCeti.classifyingSpace G)) d :=
  ((TateCohomology.isoGroupCohomology d).app (Rep.trivial ℤ G ℤ)).toLinearEquiv.toAddEquiv.trans
    (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ d).symm.toLinearEquiv.toAddEquiv

namespace IsPeriod

variable {d : ℕ} [NeZero d] {e : tateCohomology (𝟙_ (Rep ℤ G)) (↑d : ℤ)} (he : IsPeriod e)

/-- Periodicity in positive degrees of the integral cohomology of `BG`. -/
def baseEquiv (i : ℕ) [NeZero i] :
    Coh (TopCat.of (TauCeti.classifyingSpace G)) i ≃+
      Coh (TopCat.of (TauCeti.classifyingSpace G)) (i + d) :=
  let a := he.tateEquiv (𝟙_ (Rep ℤ G)) i (i + d : ℕ)
    (Int.natCast_add i d).symm
  let b := toBase G (i + d)
  let c := a.trans b
  let f := (toBase G i).symm.trans c
  f

/-- The period group of `BG` is cyclic of order `|G|`. -/
def baseCyclic : ZMod (Nat.card G) ≃+ Coh (TopCat.of (TauCeti.classifyingSpace G)) d :=
  let a := he.cyclic
  let b := toBase G d
  let f := a.trans b
  f

@[simp] theorem baseCyclic_one : he.baseCyclic 1 = toBase G d e :=
  congrArg (toBase G d) he.cyclic_one

end IsPeriod

variable {X : Type} [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X))
  (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hb : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i))
  {n : ℕ} (h : Sphere G X n)

/-- The integral Euler class in ordinary cohomology of the classifying space. -/
def baseEuler : Coh (TopCat.of (TauCeti.classifyingSpace G)) (n + 1) :=
  toBase G (n + 1) (euler K hfree hb h)

/-- The generator corresponds to the residue class of `1`. -/
theorem baseEuler_generator :
    ∃ u : ZMod (Nat.card G) ≃+ Coh (TopCat.of (TauCeti.classifyingSpace G)) (n + 1),
      u 1 = baseEuler K hfree hb h :=
  let he : IsPeriod (euler K hfree hb h) := periodicity K hfree hb h
  ⟨he.baseCyclic (d := n + 1), he.baseCyclic_one (d := n + 1)⟩

theorem baseEuler_order : addOrderOf (baseEuler K hfree hb h) = Nat.card G := by
  obtain ⟨u, hu⟩ := baseEuler_generator K hfree hb h
  rw [← hu, u.addOrderOf_eq, ZMod.addOrderOf_one]

/-- Periodicity from the cohomological orientation of a finite free complex. -/
theorem periodicity_cohomology (hf : ∀ i, Finite (K.cell i)) (s : CohSphere G X n) :
    IsPeriod (euler K hfree hb (s.sphere (finite_homology K hf))) :=
  periodicity _ _ _ _

/-- For finite complexes with `|G| ≠ 2` or odd sphere dimension, orientation
preservation follows from the trace formula. -/
def sphereOfFree [PathConnectedSpace X] (hf : ∀ i, Finite (K.cell i)) (hn : 0 < n)
    (e : (homologyRep G ℤ X n).V ≃ₗ[ℤ] ℤ)
    (hv : ∀ i, i ≠ 0 → i ≠ n → IsZero (homologyRep G ℤ X i))
    (hc : Nat.card G ≠ 2 ∨ Odd n) : Sphere G X n where
  positive := hn
  connected := inferInstance
  generator := e
  preserves := preserves_of_free K hfree hf hb hn e hv hc
  vanish := hv

end TopComb.SpherePeriod
