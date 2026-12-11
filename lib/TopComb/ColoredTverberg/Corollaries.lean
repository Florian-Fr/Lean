module

public import TopComb.ColoredTverberg.Main
public import TopComb.ColoredTverberg.SuccPrime

@[expose] public section

/-! # The prime-successor corollary of optimal colored Tverberg -/

noncomputable section

open Finset

namespace TopComb

/-- **BMZ, Corollary 2.3**, in its partition-existence form. If `r` is prime,
`(r-1)(d+1)` vertices with color classes of size at most `r-1` admit a rainbow
Tverberg `(r-1)`-partition. Continuity is required only on the rainbow complex. -/
theorem colored_tverberg_of_succ_prime {r d N : ℕ} (hr : r.Prime)
    (hN : N + 1 = (r - 1) * (d + 1)) {ι : Type*} [DecidableEq ι]
    (col : Fin (N + 1) → ι) (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin (r - 1) → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  colored_tverberg_of_succ_prime_of_core hr.two_le (fun _ hD => bmz_core hr hD)
    hN col hcol f hf

end TopComb
