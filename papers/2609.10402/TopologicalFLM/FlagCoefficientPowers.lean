module

public import TopologicalFLM.FlagManifoldBound
public import TopologicalFLM.CupCoefficientChange

/-! The infinite-order staircase survives extension to a characteristic-zero
coefficient ring. Integral polarization gives a single class of maximal
cup height and, in particular, the rational flag input used in the paper. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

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

private theorem power_of_word {X R ι : Type} [TopologicalSpace X] [CommRing R]
    (a : ι → IH X 2) (w : List ι)
    (h : ∀ c : ℤ, c ≠ 0 → changeCoeff (integralCastCoeff R) _ (c • word a w) ≠ 0) :
    HasPower X R 2 w.length := by
  intro j hj
  let ψ := (changeCoeff (X := X) (integralCastCoeff R) (2*w.length)).hom.toAddMonoidHom
  have hw (c : ℤ) (hc : c ≠ 0) : c • ψ (word a w) ≠ 0 := by simpa [ψ] using h c hc
  obtain ⟨b,hb⟩ := pure_power_of_detected_word a w ψ hw
  have hn : changeCoeff (integralCastCoeff R) _ (powerClass b w.length) ≠ 0 := fun hz =>
    hb (hz ▸ IsOfFinAddOrder.zero)
  rw [hj] at hn
  have eq : powerClass b (j+1) = posPower b j := act_injective _ ((act_powerClass ..).trans (act_power ..).symm)
  rw [eq,integralCastCoeff_power] at hn
  exact ⟨_,hn⟩

/-- The maximal power on an ordered orthogonal-line partial flag survives
over every characteristic-zero coefficient ring. -/
theorem orthogonal_flag_powers (R : Type) [CommRing R] [CharZero R] (D m : ℕ) (hm : m ≤ D+1) :
    HasPower (OrthogonalLines (D+1) m) R 2 (m*(2*(D+1)-m-1)/2) := by
  rw [←staircase_degree D m hm, Nat.mul_div_cancel_left _ (by decide : 0<2)]
  obtain ⟨x,hx⟩ := staircase_detected D m hm
  apply power_of_word (cls (fun i j : Fin m => i<j) x)
  exact hx (integralCastCoeff R) (integralCastCoeff_injective R)

/-- A single degree-two class has a nonzero top power on the full flag
manifold over every characteristic-zero coefficient ring. -/
theorem full_flag_powers (R : Type) [CommRing R] [CharZero R] (n : ℕ) :
    HasPower (Flags n) R 2 (n*(n-1)/2) := by
  intro j hj
  cases n with
  | zero => simp at hj
  | succ m =>
    let f := (orthogonalLinesFlags m).symm.toHomotopyEquiv
    have hw : m*(2*(m+1)-m-1)/2 = j+1 := by
      rw [show 2*(m+1)-m-1 = m+1 by omega, Nat.mul_comm m (m+1)]
      exact hj
    obtain ⟨b,hb⟩ := orthogonal_flag_powers R m m (Nat.le_succ m) j hw
    refine ⟨pull f.toFun (co R) 2 b,?_⟩
    rw [←power_map]
    exact pull_ne f hb

/-- The rational flag-manifold input of the original formalization. -/
theorem flag_input_verified : FlagInput := fun n => ⟨flags_nonempty n,full_flag_powers ℚ n⟩

end TopologicalFLM.Geometry
