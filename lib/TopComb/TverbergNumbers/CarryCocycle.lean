module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Labelings by residues modulo `p` and the carry cocycle

Let `p` be a prime. The vertices `1, …, n` of a simplex with the vertices `0, …, n` get labels
`c 0, …, c (n - 1)` modulo `p`, and the vertex `0` gets the label `0`.

* `carry u x y`: the value in `{0, 1}` that records whether the representatives of `u - x` and
  `x - y` in `{0, …, p - 1}` have a sum of at least `p`; this is the cocycle of the Bockstein
  homomorphism of the class of a cyclic cover;
* `carryProduct c`: the value of the cup power of this cocycle on the labels `0, c 0, …, c (n - 1)`;
* `IsLabelCycle z`: the functions of `c` whose sum over every single label is zero, and whose sum
  over all simultaneous translations of the labels is zero. The sums `∑ c, h c * z c` with such
  functions depend only on the cohomology class of `h`.

The definitions are from Section 3 of A. Lopez, P. Soberón, *Asymptotically sharp bounds for the
number of Tverberg partitions*, arXiv:2612.22686.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

variable {p n : ℕ}

/-- The carry cocycle: `(⌊u - x⌋ + ⌊x - y⌋ - ⌊u - y⌋) / p`, where `⌊z⌋` is the representative of `z`
in `{0, …, p - 1}`. The value is `0` or `1`. -/
def carry (u x y : ZMod p) : ZMod p :=
  (((u - x).val + (x - y).val - (u - y).val) / p : ℕ)

/-- The labels `0, c 0, …, c (n - 1)` as a function on all natural numbers, with the value `0`
from `n + 1` on. -/
def rootedLabel (c : Fin n → ZMod p) : ℕ → ZMod p
  | 0 => 0
  | k + 1 => if h : k < n then c ⟨k, h⟩ else 0

/-- The value of the cup power of the carry cocycle on the labels `x_0 = 0, x_1, …, x_n`: the
product of `carry x_{2j} x_{2j+1} x_{2j+2}` for `j < n / 2`. -/
def carryProduct (c : Fin n → ZMod p) : ZMod p :=
  ∏ j ∈ Finset.range (n / 2),
    carry (rootedLabel c (2 * j)) (rootedLabel c (2 * j + 1)) (rootedLabel c (2 * j + 2))

/-- A function of the labels `c` is a *cycle* if its sum over every single label is zero, for fixed
other labels, and its sum over all simultaneous translations of the labels is zero. -/
structure IsLabelCycle [NeZero p] (z : (Fin n → ZMod p) → ZMod p) : Prop where
  sum_update : ∀ (c : Fin n → ZMod p) (i : Fin n), ∑ x, z (Function.update c i x) = 0
  sum_translate : ∀ c : Fin n → ZMod p, ∑ j, z (fun i => c i + j) = 0

end TopComb.TverbergNumbers
