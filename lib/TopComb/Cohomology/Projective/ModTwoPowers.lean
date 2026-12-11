module

public import TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.Projective.ProductClasses
public import TopComb.Cohomology.Grassmann.DegreeTwo
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
import all TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.EulerPeriodicity
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Integral.CoefficientChange
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.Generators
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# Mod-2 reduction of hyperplane powers

The reduction modulo two of an integral cohomology generator is nonzero.
On complex projective space this detects every power of the hyperplane class
through the complex dimension.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveModTwoPowers.lean`.
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory MonoidalCategory Postnikov IntegralCup TauCeti ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear

private abbrev two : integers ⟶ integers := 𝟙 integers + 𝟙 integers

private def modTwoSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk two (integralCastCoeff (ZMod 2)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((x+x : ℤ) : ZMod 2) = 0
    rw [Int.cast_add,CharTwo.add_self_eq_zero])

private theorem modTwoSequence_exact : modTwoSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr ?_)
  · change ∀ x : ℤ, (x : ZMod 2) = 0 → ∃ y : ℤ, y+y=x
    intro x hx
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
    exact ⟨y,show y+y=x by omega⟩
  · change Function.Injective (fun x : ℤ => x+x)
    intro x y h
    change x+x=y+y at h
    omega
  · change Function.Surjective ((↑) : ℤ → ZMod 2)
    exact ZMod.intCast_surjective

/-- The kernel of reduction modulo two consists exactly of the doubles. -/
theorem reduce_mod_two_zero_iff {X : Type} [TopologicalSpace X] {m : ℕ} (x : IH X m) :
    changeCoeff (integralCastCoeff (ZMod 2)) m x = 0 ↔ ∃ y : IH X m, y+y=x := by
  let T := ((chains X).linearYonedaObjFunctor ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ m
  have ht (y : IH X m) : changeCoeff two m y = y+y := by
    change T.map (𝟙 integers + 𝟙 integers) y = _
    rw [T.map_add,T.map_id]
    rfl
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      ((_root_.TopCat.of X).singularCohomology_exact_coefficient₂ integers ℤ modTwoSequence_exact m) x hx
    exact ⟨y,(ht y).symm.trans hy⟩
  · rintro ⟨y,rfl⟩
    rw [←ht]
    exact ((modTwoSequence.map T).zero_apply y)

/-- A generator of an infinite cyclic integral cohomology group has nonzero
mod-two reduction. -/
theorem reduction_of_generator {X : Type} [TopologicalSpace X] {m : ℕ} (x : IH X m)
    (h : Function.Bijective (fun c : ℤ => c • x)) : changeCoeff (integralCastCoeff (ZMod 2)) m x ≠ 0 := by
  intro hz
  obtain ⟨y,hy⟩ := (reduce_mod_two_zero_iff x).mp hz
  obtain ⟨c,rfl⟩ := h.surjective y
  have he : c+c = (1:ℤ) := h.injective (show (c+c) • x = (1:ℤ) • x by rw [add_zsmul,one_zsmul]; exact hy)
  omega

/-- In Euclidean projective coordinates one integral class has all its
positive powers primitive, up to the complex dimension. -/
theorem euclidean_line_generators (d : ℕ) : IntegralPowerGenerators (ComplexLines (d+1)) 2 d := by
  let e := (ComplexProjectiveSpace.homeomorphProjectivization d).trans
    ((EuclideanSpace.equiv (Fin (d+1)) ℂ).symm.mapProjectivization)
  let f := e.toHomotopyEquiv.toFun
  have iso (m : ℕ) : IsIso (pull f integers m) := e.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ integers m
  obtain ⟨u,hu⟩ := complex_power_generators d
  obtain ⟨a,ha⟩ := (asIso (pull f integers 2)).toLinearEquiv.surjective u
  change pull f integers 2 a = u at ha
  refine ⟨a,fun j hj => ?_⟩
  let g := (asIso (pull f integers (2*(j+1)))).toLinearEquiv
  apply (Function.Bijective.of_comp_iff' g.bijective _).mp
  have h (c : ℤ) : g (c • posPower a j) = c • posPower u j := by
    change pull f integers _ (c • posPower a j) = _
    rw [map_zsmul, power_map,ha]
  exact (show (g ∘ (fun c : ℤ => c • posPower a j)) = _ from funext h) ▸ hu j hj

/-- The mod-two hyperplane class is the unique nonzero class in degree two. -/
theorem projective_mod_two_unique {d : ℕ} (hd : 0<d) (x y : Class (ComplexLines (d+1)) (ZMod 2) 2)
    (hx : x ≠ 0) (hy : y ≠ 0) : x=y := by
  let f := (euclideanLinesHomeomorph (d+1)).symm.toHomotopyEquiv
  have hi : IsIso (pull f.toFun (co (ZMod 2)) 2) := f.isIso_singularCohomologyMap integers ℤ (co (ZMod 2)) 2
  let g := (asIso (pull f.toFun (co (ZMod 2)) 2)).toLinearEquiv.trans
    (complexGrassmannDegreeTwo (by decide : 0<1) (by omega : 1<d+1) (co (ZMod 2)))
  apply g.injective
  have hx' : g x ≠ 0 := (map_ne_zero_iff g g.injective).mpr hx
  have hy' : g y ≠ 0 := (map_ne_zero_iff g g.injective).mpr hy
  exact (show ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a=b by decide) _ _ hx' hy'

theorem projective_mod_two_powers {d : ℕ} (x : Class (ComplexLines (d+1)) (ZMod 2) 2) (hx : x ≠ 0)
    (j : ℕ) (hj : j<d) : posPower x j ≠ 0 := by
  obtain ⟨a,ha⟩ := euclidean_line_generators d
  have h0 := reduction_of_generator _ (ha 0 (by omega))
  have ht : posPower a 0 = a := rfl
  rw [ht] at h0
  rw [projective_mod_two_unique (by omega) x _ hx h0,←integralCastCoeff_power]
  exact reduction_of_generator _ (ha j hj)

end TopComb.Geometry
