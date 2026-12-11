module

public import TopComb.PLMfd.RelApprox
public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# `RelPLApproxStmt` holds

The component statement C10 of the PL-B proof (`TopComb.MW.L4.RelPLApproxStmt`), relative PL
approximation, is `TopComb.exists_pl_approx_rel` (`lib/TopComb/PLMfd/RelApprox.lean`) for
`V = ℝ^d`. Its form relative to a polyhedron `A`, keeping the rest in the open cube, is
`TopComb.exists_pl_approx_rel_ball`, bridged by `relPLApprox_revised`.
-/

open Set Metric

namespace TopComb.MW.L4


/-- **C10 holds**, in the form relative to a polyhedron `A` (`RelPLApproxStmt` stated verbatim;
`relPLApproxStmt` follows). -/
theorem relPLApprox_revised :
    ∀ (n d : ℕ) (A : Set (Fin n → ℝ)), IsCompactPolyhedron A → A ⊆ Cube n →
    ∀ f : (Fin n → ℝ) → Fin d → ℝ, ContinuousOn f (Cube n) →
      TauCeti.IsPiecewiseAffineOn f A → MapsTo f (Cube n \ A) (ball 0 1) →
      ∀ ε > (0 : ℝ), ∃ g : (Fin n → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn g (Cube n) ∧
        EqOn g f A ∧ MapsTo g (Cube n \ A) (ball 0 1) ∧ ∀ x ∈ Cube n, ‖g x - f x‖ < ε :=
  fun _ _ _ hA hAB f hfc hfA hfB _ hε => TopComb.exists_pl_approx_rel_ball hA hAB f hfc hfA hfB hε

/-- **C10 holds** (`RelPLApproxStmt`, relative to a polyhedron `A`). -/
theorem relPLApproxStmt : RelPLApproxStmt := relPLApprox_revised

end TopComb.MW.L4
