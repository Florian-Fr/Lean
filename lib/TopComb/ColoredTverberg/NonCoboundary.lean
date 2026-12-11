module

public import TopComb.ColoredTverberg.Cycle
public import TopComb.ColoredTverberg.Evaluation
public import TopComb.ColoredTverberg.Arithmetic

@[expose] public section

/-! # The nonzero BMZ obstruction -/

namespace TopComb

/-- **BMZ, Proposition 3.3 (nonexistence), in deleted-product form.**
The reference intersection cocycle is not an equivariant coboundary for a prime multiplicity.
This is the obstruction on the full rainbow deleted product; it does not assert the separate
cyclic-group deleted-join statement. -/
theorem not_isEqCoboundary_bmz {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d) :
    ¬ IsEqCoboundary (bmzCx r d) (fun _ : Fin r => (r - 1) * (d + 1))
      d ((r - 1) * d - 1)
      (phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d)) := by
  rintro ⟨c, _, he, hc⟩
  have hdiv := dvd_bmzEval_cobdry hr.two_le hd he
  rw [← hc, bmzEval_phi hr.two_le hd] at hdiv
  exact not_dvd_bmz_count hr (bmzKappa_mul_self r d) hdiv

end TopComb
