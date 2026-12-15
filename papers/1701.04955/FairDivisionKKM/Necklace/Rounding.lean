module

public import FairDivisionKKM.Necklace.Defs
public import TopComb.Necklace.BeadRounding
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Moving cuts off the beads (Lemma 2.3)

**Lemma 2.3** of arXiv:1701.04955 (`lemma_2_3`): a continuous splitting of the beads (cuts
anywhere in `[0, 1]`, beads as intervals `[m/N, (m+1)/N]`) gives a discrete splitting with the
same number of cuts and the same distribution order. In addition, every piece that is empty in
the continuous splitting stays empty, so that adjacency constraints (cyclic and binary splittings)
carry over.

The proof assigns each bead to one of the thieves that receive a positive part of it. Such an
assignment in which every thief receives `1/k` of the beads of each type exists by Hall's marriage
theorem: a set `S` of beads of type `i` meets the parts of at least `|S| / a_i` thieves, where
`a_i = #(beads of type i) / k` is each thief's share, since each of these thieves receives at
most `a_i` of type `i` in total. Each bead is then placed in a piece of its thief that meets it in
positive length; this piece index is monotone in the bead, and cutting the necklace accordingly
gives the discrete splitting.

The proof is in the library (`TopComb.Necklace.exists_isSplitting_of_classIncr` in
`TopComb/Necklace/BeadRounding.lean`); its auxiliary facts on `unitRamp` and `beadCDF` are exported
here under the same names in `FairDivisionKKM`.
-/

@[expose] public section

noncomputable section

open TopComb.Necklace

namespace FairDivisionKKM

variable {N q k s : ℕ}

/-! ### The ramp function and the bead measures (from the library) -/

export TopComb.Necklace (unitRamp_mono unitRamp_nonneg unitRamp_le_one unitRamp_of_nonpos
  unitRamp_of_one_le continuous_unitRamp continuous_beadCDF beadCDF_zero beadCDF_one
  classIncr_sum_div lt_card_filter_iff)

/-! ### Lemma 2.3 -/

/-- **Lemma 2.3** of arXiv:1701.04955. Let `b` be a necklace whose number of beads of each type is
divisible by `k`, and let `μ_i` be the measures of the beads of type `i`, bead `m` occupying
`[m/N, (m+1)/N]` (cumulative functions `beadCDF b i`). If a cut sequence `t` of `[0, 1]` and a
distribution `T` of its pieces to `k` thieves give every thief the same `μ_i`-measure for every
`i`, then the necklace has a `k`-splitting with the same number of cuts and the same distribution
order `T`. Moreover, every piece that is empty for `t` is empty in this splitting. -/
theorem lemma_2_3 (hk : 1 ≤ k) (b : Fin N → Fin q) (hb : ∀ i, k ∣ beadCount b i)
    (t : Fin (s + 2) → ℝ) (ht : IsCutSeq t) (T : Fin (s + 1) → Fin k)
    (hT : ∀ i j j', classIncr (beadCDF b i) t T j = classIncr (beadCDF b i) t T j') :
    ∃ c : Fin (s + 2) → ℕ, IsSplitting b c T ∧ ∀ p, PieceNonempty c p → PieceNonempty t p :=
  exists_isSplitting_of_classIncr hk b hb t ht T hT

end FairDivisionKKM
