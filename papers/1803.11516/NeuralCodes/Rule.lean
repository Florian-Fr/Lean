module

public import Mathlib.GroupTheory.PresentedGroup

/-!
# Affine transition rules and their group relations

A rule identifies the configurations at `m * x + r` and `n * x + s` in its two
states, for every integer `x`. In a group model this infinite family follows
by conjugating two relations, one for translation and one for the initial pair.
The marker commutes with all rule letters and the halting states at position zero.
-/

@[expose] public section

namespace NeuralCodes.Counter

structure Rule (Q : Type) where
  src : Q
  dst : Q
  m : ℕ
  n : ℕ
  r : ℤ
  s : ℤ
  hm : 0 < m
  hn : 0 < n

variable {Q E : Type}

def lamp {G : Type} [Group G] (a b : G) (x : ℤ) := (a ^ x)⁻¹ * b * a ^ x

/-- Interpret the letters and defining relations in an arbitrary group. -/
structure Model (R : E → Rule Q) (H : Set Q) (G : Type) [Group G] where
  a : G
  z : G
  q : Q → G
  t : E → G
  shift : ∀ e, t e * a ^ (R e).m = a ^ (R e).n * t e
  state : ∀ e, t e * lamp a (q (R e).src) (R e).r = lamp a (q (R e).dst) (R e).s * t e
  mark : ∀ e, t e * z = z * t e
  stop : ∀ i ∈ H, q i * z = z * q i

/-- A predicate constant along each rule and true at the marked configurations. -/
def Invariant (R : E → Rule Q) (H : Set Q) (P : Q → ℤ → Prop) : Prop :=
  (∀ i ∈ H, P i 0) ∧ ∀ e x,
    P (R e).src ((R e).m * x + (R e).r) ↔ P (R e).dst ((R e).n * x + (R e).s)

end NeuralCodes.Counter
