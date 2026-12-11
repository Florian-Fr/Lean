module

public import TopComb.Cohomology.Projective.Real
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.FieldTheory.Finiteness
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.Powers
public import TopComb.Index.Antipodal

public section

/-!
# The mod-2 cohomology of real projective space

Each mod-2 cohomology group of `ℝPᵈ` through degree `d` has two elements, and the powers of the
generator are the nonzero classes (`real_projective_positive_classes`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealProjectiveGenerators.lean`.
-/

noncomputable section

namespace TopComb.Geometry

open CategoryTheory TauCeti Postnikov Examples
attribute [local instance 1500] ModuleCat.instLinear

/-- Changing from integral chains with mod-two coefficients to chains over the field
preserves the additive cohomology groups. -/
def modTwoCohomologyEquiv (X : TopCat.{0}) (n : ℕ) :
    Class X (ZMod 2) n ≃+ Height.H X n := by
  let F := ZMod 2
  let G := ModuleCat.restrictScalars (Int.castRingHom F)
  let K := X.singularCochainComplex Height.R F Height.R
  let L := X.singularCochainComplex Height.R ℤ Height.R
  let e : L ≅ (G.mapHomologicalComplex (.up ℕ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents (fun i ↦
      ((AddEquiv.refl _ : L.X i ≃+ ((G.mapHomologicalComplex (.up ℕ)).obj K).X i)).toIntLinearEquiv.toModuleIso)
      (fun _ _ _ ↦ by ext a; rfl)
  let iso : Class X F n ≅ G.obj (K.homology n) :=
    (singularCohomologyIntegralIso F Height.R X n).symm ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.up ℕ) n).mapIso e ≪≫ (K.sc n).mapHomologyIso G
  exact iso.toLinearEquiv.toAddEquiv

private theorem projective_finrank_one {d q : ℕ} (h : q ≤ d) :
    Module.finrank (ZMod 2) (Height.H (RP d) q) = 1 := by
  simpa only [ite_eq_left h] using
    RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero (N := d) (k := ZMod 2) (by decide) q

/-- Each group through degree `d`, including degree zero, has two elements.
Every group above degree `d` is trivial. -/
theorem real_projective_cohomology_card (d q : ℕ) :
    Nat.card (Class (RP d) (ZMod 2) q) = if q ≤ d then 2 else 1 := by
  rw [Nat.card_congr (modTwoCohomologyEquiv (TopCat.of (RP d)) q).toEquiv]
  by_cases h : q ≤ d
  · have hdim := projective_finrank_one h
    let : Module.Finite (ZMod 2) (Height.H (RP d) q) := Module.finite_of_finrank_eq_succ hdim
    rw [ite_eq_left h, Module.natCard_eq_pow_finrank (K := ZMod 2), hdim, Nat.card_zmod, pow_one]
  · have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := d) (k := ZMod 2)
      (.inl (by decide)) Height.R (Nat.lt_of_not_ge h)
    rw [ite_eq_right h, Nat.card_unique]

/-- In every positive degree up to the dimension, the indicated power of the antipodal
class is the unique nonzero class. -/
theorem real_projective_positive_classes (d j : ℕ) (hj : j < d)
    (x : Class (RP d) (ZMod 2) (1*(j+1))) :
    x = 0 ∨ x = posPower (realProjectiveGenerator d) j := by
  let q := 1*(j+1)
  let e := modTwoCohomologyEquiv (TopCat.of (RP d)) q
  let w := posPower (realProjectiveGenerator d) j
  have hw : e w ≠ 0 :=
    (map_ne_zero_iff e e.injective).2 ((real_projective_power_ne_zero_iff d j).2 hj)
  have hdim := projective_finrank_one (d := d) (q := q) (by dsimp [q]; omega)
  let : Module.Finite (ZMod 2) (Height.H (RP d) q) := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod 2) (e w) hw).1 hdim (e x)
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) c with rfl | rfl
  · exact Or.inl (e.injective (by simpa using hc.symm))
  · exact Or.inr (e.injective (by simpa using hc.symm))

end TopComb.Geometry
