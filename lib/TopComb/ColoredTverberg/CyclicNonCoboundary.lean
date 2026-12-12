module

public import TopComb.ColoredTverberg.CyclicCycle
public import TopComb.ColoredTverberg.CyclicArithmetic
public import TopComb.ColoredTverberg.Evaluation

@[expose] public section

/-!
# Nonvanishing of the cyclic BMZ obstruction

The reference cocycle evaluates to an integer divisible by `r` but not `r²`, whereas every
cyclic equivariant coboundary evaluates to a multiple of `r²`. This is the obstruction
used for Lemma 4.3 of arXiv:1806.02484.
-/

namespace TopComb

/-- The BMZ reference obstruction is not a cyclic equivariant coboundary for a prime
multiplicity, as used for Lemma 4.3 of arXiv:1806.02484. -/
theorem not_isEqCoboundary_bmz_cyclic {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d) :
    ¬ IsEqCoboundarySubgroup (Subgroup.zpowers (finRotate r))
      (bmzCx r d) (fun _ : Fin r => (r - 1) * (d + 1)) d ((r - 1) * d - 1)
      (phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d)) := by
  rintro ⟨c, _, he, hc⟩
  have hdiv := square_dvd_bmzEval_cobdry hr.two_le hd he
  rw [← hc, bmzEval_phi hr.two_le hd] at hdiv
  exact not_square_dvd_bmz_count hr (bmzKappa_mul_self r d) hdiv

end TopComb
