module

public import TopComb.Cohomology.Projective.Real
public import TopComb.Cohomology.ModTwo.CupAction
public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.DoubleCover.Class
public import TopComb.Cohomology.DoubleCover.SheetCup
public import TopComb.Cohomology.DoubleCover.SheetPowers
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopComb.Cohomology.Powers

public section

/-!
# Sheet-class powers over the field with two elements

The sheet-class power calculation over integral chains gives the same
nonvanishing over the field of two elements. The two Alexander–Whitney
representatives and the two coboundaries agree on every singular simplex.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FieldSheetPowers.lean`.
-/

noncomputable section
namespace TopComb.Geometry.ModTwoCover

open CategoryTheory MonoidalCategory TauCeti Height.DoubleCover
open scoped Simplicial
attribute [local instance 1500] ModuleCat.instLinear
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ) (l : Label E)

private def integralPowers (j : ℕ) : (Complex B).cycles (j+1) := match j with
  | 0 => sheetCycle hp l
  | j+1 => productCycle hp l (integralPowers j)

private def fieldPowers (j : ℕ) : (Height.Cx (Height.Sing B)).cycles (j+1) := match j with
  | 0 => cocycle hp l
  | j+1 => TauCeti.ChainComplex.cupCycles Height.F ((TopCat.of B).alexanderWhitneyDiagonal (λ_ Height.R).inv)
    (λ_ Height.R).hom (j+1) 1 (j+2) rfl (fieldPowers j) (cocycle hp l)

private theorem fieldPowers_value (j : ℕ) (s : Simplex B (j+1)) :
    Height.DoubleCover.cycleValue (fieldPowers hp l j) s = cycleValue (integralPowers hp l j) s := by
  induction j with
  | zero =>
    change Height.edge (cocycle hp l) s = cycleValue (sheetCycle hp l) s
    rw [edge_cocycle, sheetCycle_value]
  | succ j ih =>
    simp only [fieldPowers, integralPowers, Height.DoubleCover.cycleValue, cycleValue,
      productCycle, TauCeti.ChainComplex.iCycles_cupCycles]
    refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of B) Height.F
      (j+1) 1 (j+2) rfl ((Height.Cx (Height.Sing B)).iCycles _ (fieldPowers hp l j))
      ((Height.Cx (Height.Sing B)).iCycles _ (cocycle hp l)) s).trans ?_
    refine Eq.trans ?_ (cup_value ((Complex B).iCycles _ (integralPowers hp l j))
      ((Complex B).iCycles _ (sheetCycle hp l)) s).symm
    change Height.DoubleCover.cycleValue (fieldPowers hp l j) _ * Height.edge (cocycle hp l) _ =
      cycleValue (integralPowers hp l j) _ * cycleValue (sheetCycle hp l) _
    rw [ih, edge_cocycle, sheetCycle_value]

private theorem fieldPowers_class (j : ℕ) :
    (Height.Cx (Height.Sing B)).homologyπ _ (fieldPowers hp l j) = Height.power (classOf hp l) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fieldPowers, ← TopCat.singularCup_homologyπ]
    change Height.cup rfl ((Height.Cx _).homologyπ _ (fieldPowers hp l j)) (classOf hp l) = _
    rw [ih]
    apply Height.cupAction_injective
    rw [Height.cupAction_product, Height.cupAction_power, Height.cupAction_power, pow_succ _ (j+1)]

private theorem integralPowers_ne_zero [PathConnectedSpace E] {d : ℕ}
    (van : ∀ i, 0 < i → i < d → Subsingleton (Geometry.Class E Bit i)) (j : ℕ) (hj : j < d) :
    (Complex B).homologyπ _ (integralPowers hp l j) ≠ 0 := by
  induction j with
  | zero => exact sheetClass_ne_zero hp l
  | succ j ih =>
    intro hz
    apply ih (by omega)
    exact eq_zero_of_cup_sheet_eq_zero hp l (van _ (by omega) (by omega)) _
      ((productClass hp l _).symm.trans hz)

/-- Nonzero powers of the double-cover class in singular cohomology over F₂. -/
theorem field_sheet_powers [PathConnectedSpace E] {d : ℕ}
    (van : ∀ i, 0 < i → i < d → Subsingleton (Geometry.Class E Bit i)) (j : ℕ) (hj : j < d) :
    Height.power (w₁ hp) j ≠ 0 := by
  let l := chosenLabel hp
  intro hz
  rw [← class_eq_w₁ hp l, ← fieldPowers_class] at hz
  obtain ⟨b,hb⟩ := ((Height.Cx (Height.Sing B)).moduleCat_homologyπ_eq_zero_iff (m := j) (n := j+1) (by simp) _).mp hz
  apply integralPowers_ne_zero hp l van j hj
  apply (exact_iff _).2
  refine ⟨Height.valC _ _ b, funext fun s => ?_⟩
  rw [← fieldPowers_value, Height.DoubleCover.cycleValue, ← hb,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply, TauCeti.ChainComplex.linearYonedaObj_d_apply]
  symm
  simpa only [delta, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    CharTwo.neg_eq (1 : Bit), one_pow, one_mul] using cochainValuesEquiv_d Height.F Height.R (Height.Sing B) j b s

end TopComb.Geometry.ModTwoCover
