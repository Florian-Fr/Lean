module

public import TopComb.Necklace.Beads
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Nat.Log

/-!
# Necklaces and their splittings

The objects of Section 2 of arXiv:1701.04955.

* A **necklace** with `N` beads of `q` types is a map `b : Fin N → Fin q`; bead `m` (counted from
  `0`) has type `b m`. `beadCount b i` is the number of beads of type `i`, and `beadsBelow b i x`
  the number of beads of type `i` among the first `x` beads.
* A **discrete cut sequence** with `s` cuts is a monotone `c : Fin (s + 2) → ℕ` from `0` to `N`
  (`IsBeadCutSeq`). Cuts lie between beads: piece `p` consists of the beads `m` with
  `c p.castSucc ≤ m < c p.succ` (`InPiece`). Repeated cuts give empty pieces, so a splitting with
  at most `s` cuts is one with exactly `s` cuts.
* A **`k`-splitting** (`IsSplitting`) is a discrete cut sequence together with an assignment
  `T : Fin (s + 1) → Fin k` of the pieces to the `k` thieves, such that all thieves receive the
  same number of beads of each type (`beadShare`). The number `s` of cuts is its size, and `T` is
  its distribution order.
* The **continuous model** of the necklace places bead `m` on the interval `[m/N, (m+1)/N]`. The
  measure `μ_i` of the beads of type `i` has the cumulative function `beadCDF b i`, with
  `μ_i([0, x]) = beadCDF b i x`. Continuous splittings are the library's cut sequences
  `TopComb.Necklace.IsCutSeq` with equal class increments `TopComb.Necklace.classIncr`.
* **Adjacency.** Two pieces are adjacent if they are consecutive and both nonempty
  (`PieceNonempty`); pieces with an empty piece between them are not adjacent. A `4`-splitting is
  **cyclic** (`IsCyclic`) if no adjacent pieces go to the thieves `1, 3` or to the thieves `2, 4`
  (in Lean `0, 2` and `1, 3`). A `k`-splitting is **binary** (`IsBinary`, Definition 2.6) if the
  thieves can be assigned distinct binary strings of length `t = ⌈log₂ k⌉` (the `t` with
  `2^(t-1) < k ≤ 2^t`) such that any two distinct thieves receiving adjacent pieces have strings
  that differ in one bit. These notions are stated for cut sequences in any preorder, so that they
  apply to discrete and to continuous splittings.

Necklaces, splittings and pieces and their basic facts are defined in the library
(`TopComb/Necklace/Beads.lean`, namespace `TopComb.Necklace`) and exported here under the same
names in `FairDivisionKKM`; cyclic and binary splittings are defined here.
-/

@[expose] public section

noncomputable section

namespace FairDivisionKKM

variable {k s : ℕ}

/-! ### Necklaces, discrete splittings and the continuous model (from the library) -/

export TopComb.Necklace (beadCount beadsBelow IsBeadCutSeq InPiece beadShare IsSplitting unitRamp
  beadCDF PieceNonempty beadsBelow_zero beadsBelow_of_le beadsBelow_mono card_window
  IsBeadCutSeq.exists_inPiece inPiece_unique card_inPiece beadShare_eq_sum le_beadShare
  sum_beadShare IsSplitting.mul_beadShare)

/-! ### Cyclic and binary splittings -/

/-- A distribution `T` of the pieces of `c` to four thieves is cyclic: no two adjacent pieces go
to opposite thieves `j` and `j + 2` (the pairs `{0, 2}` and `{1, 3}`). Adjacent pieces are
consecutive nonempty pieces. -/
def IsCyclic {α : Type*} [Preorder α] (c : Fin (s + 2) → α) (T : Fin (s + 1) → Fin 4) : Prop :=
  ∀ i : Fin s, PieceNonempty c i.castSucc → PieceNonempty c i.succ → T i.succ ≠ T i.castSucc + 2

/-- **Definition 2.6.** A distribution `T` of the pieces of `c` to `k` thieves is binary: the
thieves can be assigned distinct binary strings of length `Nat.clog 2 k` (the `t` with
`2^(t-1) < k ≤ 2^t`) such that any two distinct thieves that receive adjacent pieces have strings
differing in a single bit. Adjacent pieces are consecutive nonempty pieces. -/
def IsBinary {α : Type*} [Preorder α] (c : Fin (s + 2) → α) (T : Fin (s + 1) → Fin k) : Prop :=
  ∃ σ : Fin k → Fin (Nat.clog 2 k) → Bool, Function.Injective σ ∧
    ∀ i : Fin s, PieceNonempty c i.castSucc → PieceNonempty c i.succ →
      T i.castSucc ≠ T i.succ → hammingDist (σ (T i.castSucc)) (σ (T i.succ)) = 1

/-- The string length of Definition 2.6 is the `t` with `2^(t-1) < k ≤ 2^t`. -/
theorem clog_two_spec (hk : 2 ≤ k) :
    2 ^ (Nat.clog 2 k - 1) < k ∧ k ≤ 2 ^ Nat.clog 2 k :=
  ⟨Nat.pow_pred_clog_lt_self 2 hk, Nat.le_pow_clog (by norm_num) k⟩

end FairDivisionKKM
