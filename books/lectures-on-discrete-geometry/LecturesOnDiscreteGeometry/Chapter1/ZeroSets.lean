module

public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Chapter 1: Zero sets of polynomials

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.1, p. 4.
-/

public section

open MeasureTheory

namespace LecturesOnDiscreteGeometry

/-- **Zero sets of polynomials** (p. 4). The zero set of a nonzero real polynomial in `m` variables
has Lebesgue measure zero. -/
theorem page_4_zero_set {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p ≠ 0) :
    volume {t : Fin m → ℝ | MvPolynomial.eval t p = 0} = 0 :=
  MvPolynomial.volume_setOfPred_eval_eq_zero p hp

end LecturesOnDiscreteGeometry
