module

public import RamosCounterexamples.UpperThreshold
public import RamosCounterexamples.Transfer

/-!
# The exact Gaussian equipartition threshold

This identifies the universal Gaussian equipartition dimensions with the upper
interval starting at `m + rho m`: Theorem 3.3 of arXiv:2609.26723 and its consequences (4)
and (5).
-/

@[expose] public section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval


variable {m d d' : ℕ}

/-- A dimension admits all Gaussian equipartitions exactly when it is at least
`m + rho m`. -/
theorem gaussEquipartProp_iff_threshold_le (hm : 1 ≤ m) :
    GaussEquipartProp m d ↔ m + rho m ≤ d := by
  constructor
  · intro hG
    by_contra h
    have hd : d ≤ m + rho m - 1 := by omega
    exact (not_gaussEquipartProp_of_prpsd (prpsd_rho hm) hm hd) hG
  · exact gaussEquipartProp_of_threshold_le hm

/-- Theorem 3.3: the least universal Gaussian equipartition dimension is
`m + rho m`, for every positive family size. -/
theorem gaussEquipartProp_isLeast (hm : 1 ≤ m) :
    IsLeast {d | GaussEquipartProp m d} (m + rho m) :=
  ⟨gaussEquipartProp_of_threshold_le hm le_rfl,
    fun _ hd => (gaussEquipartProp_iff_threshold_le hm).mp hd⟩

/-- Dimension monotonicity follows from the exact threshold. -/
theorem gaussEquipartProp_mono (hm : 1 ≤ m) (h : GaussEquipartProp m d)
    (hd : d ≤ d') : GaussEquipartProp m d' :=
  gaussEquipartProp_of_threshold_le hm
    (((gaussEquipartProp_iff_threshold_le hm).mp h).trans hd)

end RamosCounterexamples

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval


variable {m r d : ℕ}

/-- Equation (4), stated directly with the minimum number of measurements. -/
theorem not_equipartProp_of_pPlus_le (hm : 1 ≤ m) (h : pPlus r ≤ m)
    (hd : d ≤ m + r - 1) : ¬ EquipartProp m d :=
  not_equipartProp_of_prpsd (pPlus_le_iff.mp h) hm hd

/-- Equation (5): an equipartition theorem below `m+r` gives the lower bound
`m+1` on the number of positive phase retrieval measurements. -/
theorem pPlus_lower_of_equipartProp (hm : 1 ≤ m)
    (h : ∃ d ≤ m + r - 1, EquipartProp m d) : m + 1 ≤ pPlus r := by
  apply Nat.succ_le_of_lt
  exact lt_of_not_ge (fun hle =>
    not_prpsd_of_equipartProp hm h (pPlus_le_iff.mp hle))

end RamosCounterexamples
