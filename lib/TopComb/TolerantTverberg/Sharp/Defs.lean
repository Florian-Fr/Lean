module

public import TopComb.Discrepancy.Defs
public import TopComb.TolerantTverberg.ColorDeletion

/-!
# Definitions for the sharp bound

Witnesses and clean words (Section 4.3 of the paper), the constants of Section 5, the exponent
`1 / 2 - 1 / (2 d)` of Theorem 1.3 and the number of color classes in Theorem 6.2.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset TopComb.Discrepancy

namespace TopComb.TolerantTverberg

variable {V : Type} [Fintype V] {r d : ℕ}

/-- The word `g` avoids the partial labeling `w`. -/
def Avoids (g : V → Fin r) (w : V → Option (Fin r)) : Prop := ∀ v, w v ≠ some (g v)

/-- A good labeling that `g` avoids, with a support in `W` of size at most `K`. -/
def IsWitness (f : (V → ℝ) → Fin d → ℝ) (K : ℕ) (g : V → Fin r) (W : Finset V)
    (w : V → Option (Fin r)) : Prop :=
  w ∉ badLabelings r f ∧ Avoids g w ∧ assigned w ⊆ W ∧ #(assigned w) ≤ K

/-- The word `g` is clean on `W`: it avoids no good labeling of size at most `K` in `W`. -/
def IsClean (f : (V → ℝ) → Fin d → ℝ) (K : ℕ) (g : V → Fin r) (W : Finset V) : Prop :=
  ∀ w, ¬ IsWitness f K g W w

/-- The packet size `J = (2 d + 1) (q - 1) + 1`. -/
def Jq (d q : ℕ) : ℕ := (2 * d + 1) * (q - 1) + 1

/-- The bound for the supports of the good labelings in Section 5. -/
def Kq (d q : ℕ) : ℕ := max (max ((d + 2) * Jq d q) (2 ^ (d + 1) * Jq d q)) ((2 * q - 1) ^ d)

/-- The exponent `1 / 2 - 1 / (2 d)`. -/
noncomputable def alpha (d : ℕ) : ℝ := 1 / 2 - 1 / (2 * d)

/-- The least number of color classes of `r` vertices that suffices for the deletion of `t`
vertices. -/
noncomputable def colorNumber (r d t : ℕ) : ℕ :=
  sInf {N | ∀ f : (Fin N × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (Fin N × Fin r)) →
    ∃ σ : Fin N → Equiv.Perm (Fin r), IsTolerant f (fun x => σ x.1 x.2) t}

end TopComb.TolerantTverberg
