module

public import TopComb.Cyclic.Map
public import AdmissiblePrescribable.Results.OrbitCollapse

@[expose] public section

/-!
# Theorem 9.8 without hypotheses

`OzaydinCyclicInput` is proved for all `r` and `d` (`ozaydinCyclicInput`, `TopComb/Cyclic/Map.lean`)
by an explicit `ℤ/r`-map. This file records the resulting unconditional form of Theorem 9.8.
-/

namespace AdmissiblePrescribable
open TopComb

/-- **Theorem 9.8**, unconditional: for composite `r ≥ 4`, `d ≥ 3` and `n ≤ (r-1)d`, some
continuous map `[r]^{*(n+1)} → ℝ^d` collapses no `ℤ/r`-orbit.

Superseded by `Final.theorem_9_8` (`Results/Final.lean`), the final form. -/
theorem theorem_9_8' {r d n : ℕ} (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 3 ≤ d)
    (hn : n ≤ (r - 1) * d) :
    ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
      ∀ z ∈ J r n, ¬ CollapsesOrbit f z :=
  theorem_9_8 hr hnp hd hn (ozaydinCyclicInput r d)

end AdmissiblePrescribable
