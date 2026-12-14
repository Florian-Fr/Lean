module

public import TopComb.Tverberg.Constraints.BMZMixed
public import TopComb.ColoredTverberg.Main

@[expose] public section

/-!
# Section 9: mixed color classes

Theorem 9.2 applies the proved optimal colored Tverberg theorem (Theorem 9.1)
in the enlarged target dimension.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

/-- Theorem 9.2, with the paper's integer inequality. The first `ℓ` classes
are small; the final `k` are large. -/
theorem theorem_9_2 {r d N ℓ k : ℕ} (hprime : Nat.Prime r)
    (col : Fin (N + 1) → Fin (ℓ + k))
    (hsmall : ∀ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card ≤ r - 1)
    (hlarge : ∀ t : Fin k, 2 * r - 1 ≤ (univ.filter fun v => col v = Fin.natAdd ℓ t).card)
    (hmass : ((r : ℤ) - 1) * ((d : ℤ) - k + 1) - k <
      (∑ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card : ℕ))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1))) :=
  (exists_colored_tverberg_partition hprime (d + k)).mixed hprime.two_le col hsmall hlarge
    ((mixed_mass_condition_iff hprime.two_le _).mp hmass) f hf

end TverbergConstraints
