module

public import TopComb.CoreLemma.Main
public import TopComb.PLApprox.StrongM
public import TopComb.DiffCochain.Final
public import TopComb.PLTop.Finger

@[expose] public section

/-!
# PL approximation in strong general position and the finger move, unconditionally

* `dense_transverseAt d : TransverseStatement d` is the Core Lemma (`CoreLemma.coreLemma_dense`).
* `exists_isGP_isStrongGP_approx r d : PLApproxStatement r d`: PL approximation in strong general
  position, from the Core Lemma by `plApprox_of_transverse` (`PLApprox/StrongM.lean`).
* `fingerMove_unconditional r d : FingerMove r d`: the `r`-fold finger move (Lemma 5.1 of
  arXiv:2612.02152), from `fingerMove_of_dc_pl` with the difference cochains
  (`exists_difference_cochain`) and PL approximation (`fingerMove_of_pl`,
  `fingerMove_of_transverse`).

These were proved for 2612.02152 (`Results/CoreLemma.lean`, `Results/Transverse.lean`,
`Results/DiffCochain.lean` of that formalization).
-/

open Finset

namespace TopComb

/-- **Lemma 5.1** [paper] (`FingerMove`) from PL general-position approximation alone. -/
theorem fingerMove_of_pl {r d : ℕ} (pl : PLApproxStatement r d) : FingerMove r d :=
  fingerMove_of_dc_pl (exists_difference_cochain r d) pl

/-- **Lemma 5.1** [paper] (`FingerMove`) from the Core Lemma `TransverseStatement d` alone. -/
theorem fingerMove_of_transverse {r d : ℕ} (hT : TransverseStatement d) : FingerMove r d :=
  fingerMove_of_pl (plApprox_of_transverse hT)

/-- **The Core Lemma** (`TransverseStatement d`). -/
theorem dense_transverseAt (d : ℕ) : TransverseStatement d :=
  CoreLemma.coreLemma_dense d

/-- The former name of `dense_transverseAt`. Not deprecated yet: `TopComb.MW` uses it. -/
alias transverseInput := dense_transverseAt

/-- **PL approximation in strong general position** (`PLApproxStatement r d`). -/
theorem exists_isGP_isStrongGP_approx (r d : ℕ) : PLApproxStatement r d :=
  plApprox_of_transverse (dense_transverseAt d)

@[deprecated (since := "2026-12-13")] alias plApproxInput := exists_isGP_isStrongGP_approx

/-- **Lemma 5.1** [paper] (`FingerMove`), unconditional.

Superseded by `Final.lemma_5_1` (`Results/Final.lean`), the final form. -/
theorem fingerMove_unconditional (r d : ℕ) : FingerMove r d :=
  fingerMove_of_transverse (dense_transverseAt d)

end TopComb

end
