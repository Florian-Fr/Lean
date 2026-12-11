module

public import TopComb.MW.LinearFrame.SurgeryData

@[expose] public section

/-!
# The model swap `P₀′ ≅ P*` (the surgery-step bridge; interface)

(A1) of `TopComb.MW.LinearFrame.Model`: in the truncated model box `V₀′`,
`P* = (P₀ − cup × E) ∪ H*`, and the identity of `∂(cup × E) = ∂H*` extends to a PL homeomorphism
`cup × E ≅ H*`. Together with the identity outside `cup × E`, this is a PL homeomorphism
`P₀ ∩ V₀′ ≅ P* ∩ V₀′`.

The two balls `cup × E` and `H*` are complementary halves of the boundary of the convex box
`X = {|x| ≤ 1, |w| ≤ 1, s₀ ≤ s ≤ 2}`, but not hemispheres for any linear functional, and an
explicit PL formula needs radial rescalings that are not PL. The natural proof is from the PL-ball
library (both halves are PL balls with the same PL boundary; extend the boundary identity conewise,
Alexander trick). It is pure PL topology of a fixed model, independent of the linear-frame
construction, so it is stated here as an **interface** (`SwapStmt`). It is proved in
`TopComb.MW.LinearFrame.Bridge.SwapModel` (`swapStmt`).
-/

namespace TopComb.MW.LinearFrame

open Set Model

/-- **The model swap** ((A1), truncated, swap bottom `s₀ = −¼`): a PL injection of
`P₀ ∩ V₀′` onto `P* ∩ V₀′` that is the identity off `cup × E`. -/
def SwapStmt (k q ca β : ℕ) : Prop :=
  ∃ φ : Pt k q ca β → Pt k q ca β,
    TauCeti.IsPiecewiseAffineOn φ (P0 k q ca β ∩ modelBox k q ca β) ∧
    InjOn φ (P0 k q ca β ∩ modelBox k q ca β) ∧
    φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β ∧
    ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z

end TopComb.MW.LinearFrame
