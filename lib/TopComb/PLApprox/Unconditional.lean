module

public import TopComb.CoreLemma.Main
public import TopComb.PLApprox.StrongM
public import TopComb.DiffCochain.Final
public import TopComb.PLTop.Finger

@[expose] public section

/-!
# PL approximation in strong general position and the finger move, unconditionally

* `transverseInput d : TransverseInput d` is the Core Lemma (`CoreLemma.coreLemma_dense`).
* `plApproxInput r d : PLApproxInput r d`: PL approximation in strong general position, from the
  Core Lemma by `plApprox_of_transverse` (`PLApprox/StrongM.lean`).
* `fingerMove_unconditional r d : FingerMove r d`: the `r`-fold finger move (Lemma 5.1 of
  arXiv:2612.02152), from `fingerMove_of_dc_pl` with the difference cochains
  (`differenceCochainInput`) and PL approximation (`fingerMove_of_pl`, `fingerMove_of_transverse`).

These were proved for 2612.02152 (`Results/CoreLemma.lean`, `Results/Transverse.lean`,
`Results/DiffCochain.lean` of that formalization).
-/

open Finset

namespace TopComb

/-- **Lemma 5.1** [paper] (`FingerMove`) from PL general-position approximation alone. -/
theorem fingerMove_of_pl {r d : ℕ} (pl : PLApproxInput r d) : FingerMove r d :=
  fingerMove_of_dc_pl (differenceCochainInput r d) pl

/-- **Lemma 5.1** [paper] (`FingerMove`) from the Core Lemma `TransverseInput d` alone. -/
theorem fingerMove_of_transverse {r d : ℕ} (hT : TransverseInput d) : FingerMove r d :=
  fingerMove_of_pl (plApprox_of_transverse hT)

/-- **The Core Lemma** (`TransverseInput d`). -/
theorem transverseInput (d : ℕ) : TransverseInput d :=
  CoreLemma.coreLemma_dense d

/-- **PL approximation in strong general position** (`PLApproxInput r d`). -/
theorem plApproxInput (r d : ℕ) : PLApproxInput r d :=
  plApprox_of_transverse (transverseInput d)

/-- **Lemma 5.1** [paper] (`FingerMove`), unconditional.

Superseded by `Final.lemma_5_1` (`Results/Final.lean`), the final form. -/
theorem fingerMove_unconditional (r d : ℕ) : FingerMove r d :=
  fingerMove_of_transverse (transverseInput d)

end TopComb

end
