module

public import FairDivisionKKM.Necklace.Rounding
public import TopComb.Necklace.Alon

/-!
# Alon's necklace splitting theorem (Theorem 2.1)

**Theorem 2.1** of arXiv:1701.04955 (N. Alon, *Splitting necklaces*, Adv. Math. 63 (1987),
247–253): a necklace with `q` types of beads and `k a_i` beads of type `i` has a `k`-splitting of
size `(k - 1) q`. The continuous splitting of the bead measures is the library's
`TopComb.Necklace.splits`; Lemma 2.3 (`lemma_2_3`) moves its cuts off the beads.
-/

@[expose] public section

noncomputable section

open TopComb.Necklace

namespace FairDivisionKKM

variable {N q k : ℕ}

/-- **Theorem 2.1** of arXiv:1701.04955 (Alon). Every necklace with `q` types of beads whose
number of beads of each type is divisible by `k ≥ 1` has a `k`-splitting with `(k - 1) q` cuts
(repeated cuts allowed, so of size at most `(k - 1) q`). -/
theorem theorem_2_1 (hk : 1 ≤ k) (b : Fin N → Fin q) (hb : ∀ i, k ∣ beadCount b i) :
    ∃ c : Fin ((k - 1) * q + 2) → ℕ, ∃ T : Fin ((k - 1) * q + 1) → Fin k, IsSplitting b c T := by
  obtain ⟨t, ht, T, hT⟩ :=
    splits hk q (fun i ↦ beadCDF b i) (fun i ↦ (continuous_beadCDF b i).continuousOn)
  obtain ⟨c, hc, _⟩ := lemma_2_3 hk b hb t ht T hT
  exact ⟨c, T, hc⟩

end FairDivisionKKM
