module

public import TopComb.Cohomology.Flags.FullFlags
public import TopComb.Cohomology.Integral.CoefficientChange
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Powers

public section

/-!
# From integral to characteristic-zero coefficients

Change of coefficients from the integers to a characteristic-zero ring
is injective and carries integral cup powers to cup powers.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FlagCoefficientPowers.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory MonoidalCategory ContinuousMap Postnikov IntegralCup LineConfigurations
attribute [local instance 1500] ModuleCat.instLinear

/-- The coefficient homomorphism induced by the integer cast. -/
def integralCastCoeff (R : Type) [CommRing R] : integers ⟶ co R :=
  ModuleCat.ofHom (Int.castAddHom R).toIntLinearMap

/-- The canonical coefficient map into a characteristic-zero ring is injective. -/
theorem integralCastCoeff_injective (R : Type) [CommRing R] [CharZero R] :
    Function.Injective (integralCastCoeff R) := Int.cast_injective

/-- Change of coefficients carries integral cup powers to cup powers. -/
theorem integralCastCoeff_power {X R : Type} [TopologicalSpace X] [CommRing R] {p : ℕ}
    (a : Class X ℤ p) (j : ℕ) :
    changeCoeff (integralCastCoeff R) _ (posPower a j) = posPower (changeCoeff (integralCastCoeff R) p a) j := by
  have compat : multiplication ℤ ≫ integralCastCoeff R =
      integralCastCoeff R ▷ integers ≫ co R ◁ integralCastCoeff R ≫ multiplication R := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    exact Int.cast_mul x y
  induction j with
  | zero =>
    have hc {k l : ℕ} (e : k=l) (v : IH X k) :
        changeCoeff (integralCastCoeff R) l (cast (congrArg (fun d => IH X d) e) v) =
        cast (congrArg (fun d => ↥(Class X R d)) e) (changeCoeff (integralCastCoeff R) k v) := by subst l; rfl
    exact hc (mul_one p).symm a
  | succ j ih =>
    simp only [posPower,change_cup _ _ _ _ _ compat,ih]

end TopComb.Geometry
