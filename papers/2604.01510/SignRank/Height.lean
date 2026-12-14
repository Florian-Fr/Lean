module

public import SignRank.Defs

@[expose] public section

/-!
# The chain height of a partial sign matrix

Section 6.1 of arXiv:2604.01510: the shore parts `R_i^+ = {j | A_{ij} = 1}` and
`R_i^- = {j | A_{ij} = -1}` of the rows (`shores`), the family `𝓘(A)` of nonempty intersections of
shore parts (`interFamily`), and the height `h(A)`, the largest length of a strict chain in `𝓘(A)`
(`height`).
-/

noncomputable section
open Set

namespace SignRank

variable {I J : Type*}

/-- The shore parts `R_i^+` and `R_i^-` of the rows of `A`. -/
def shores (A : I → J → ℝ) : Set (Set J) :=
  {S | ∃ i, S = {j | A i j = 1} ∨ S = {j | A i j = -1}}

/-- The intersection family `𝓘(A)`: the nonempty intersections of finitely many, and at least one,
shore parts. -/
def interFamily (A : I → J → ℝ) : Set (Set J) :=
  {S | S.Nonempty ∧ ∃ F : Finset (Set J), F.Nonempty ∧ (↑F : Set (Set J)) ⊆ shores A ∧
    S = ⋂ T ∈ F, T}

/-- A strict chain `S_1 ⊊ ⋯ ⊊ S_k` of length `k` in `𝓘(A)`. -/
def HasChain (A : I → J → ℝ) (k : ℕ) : Prop :=
  ∃ c : Fin k → Set J, StrictMono c ∧ ∀ i, c i ∈ interFamily A

/-- The height `h(A)`: the largest length of a strict chain in `𝓘(A)`. -/
def height (A : I → J → ℝ) : ℕ := sSup {k | HasChain A k}

theorem height_le {A : I → J → ℝ} {m : ℕ} (h : ∀ k, HasChain A k → k ≤ m) : height A ≤ m :=
  csSup_le' h

theorem le_height {A : I → J → ℝ} {m k : ℕ} (hb : ∀ k, HasChain A k → k ≤ m)
    (h : HasChain A k) : k ≤ height A :=
  le_csSup ⟨m, hb⟩ h

end SignRank
