module

public import TopComb.Cech.NerveMaps.HopfDegrees
public import TopComb.CechBorel.DualityInvolution

@[expose] public section

/-!
# The degrees in the classification of involutions on `Sⁿ × Sᵐ`

Let `G = ℤ₂` act on a finitistic space `X ∼₂ Sⁿ × Sᵐ` with a fixed point. By
`TopComb.CechBorel.involution_sphereProduct` the fixed point set `F` has the cohomology ring of one
of six kinds of spaces. In three of them, `P²(q) # −P²(q)`, `P³(q)` and `point + P²(q)`, there is a
class of degree `q` with a nonzero square and no cohomology between the degrees `q` and `2q`.
`NerveMaps.involution_sphereProduct_of_hasSquare` restricts `q` in these cases to any set of numbers
that contains the degrees of all such classes (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.8.1, p. 410).
-/

noncomputable section

open MulAction TopComb.Cech TopComb.CechBorel

namespace TopComb.NerveMaps

universe u

/-- **Involutions on `Sⁿ × Sᵐ` and the degrees of classes with a nonzero square.** Let `G = ℤ₂` act
on the finitistic space `X ∼₂ Sⁿ × Sᵐ`, `n ≤ m`, with a fixed point, and let `Q` be a set of numbers
that contains every `q ≥ 1` for which some space has a class of degree `q` with a nonzero square and
no cohomology between the degrees `q` and `2q`. Then the fixed point set is of one of the six kinds
of `involution_sphereProduct`, and `q ∈ Q` in the cases `P²(q) # −P²(q)`, `P³(q)` and
`point + P²(q)`. -/
theorem involution_sphereProduct_of_hasSquare {G : Type} [Group G] (hG : Nat.card G = 2)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {n m : ℕ} (hnm : n ≤ m)
    (h : IsCohomologySphereProduct (ZMod 2) X n m) [Nonempty (fixedPoints G X)] {Q : Set ℕ}
    (hQ : ∀ (F : Type u) [TopologicalSpace F] (q : ℕ), 1 ≤ q → HasSquare F q → q ∈ Q) :
    (∃ q ≤ n, ∃ r ≤ m, IsCohomologySphereProduct (ZMod 2) (fixedPoints G X) q r) ∨
    (∃ q ∈ Q, q ≤ n ∧ IsCohomologyProjectiveSum (ZMod 2) (fixedPoints G X) q) ∨
    (∃ q ∈ Q, q < n ∧ IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) 3 q) ∨
    (∃ q ∈ Q, q < n ∧ ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk 2 ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod 2) D 2 q) ∨
    (∃ q ≤ m, ∃ r ≤ m, ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologySphere 2 D q ∧ IsModCohomologySphere 2 ↥Dᶜ r) ∨
    ∃ q, IsModCohomologySphere 2 (fixedPoints G X) q := by
  rcases involution_sphereProduct hG hX hnm h with h | ⟨q, h1, hq, h⟩ | ⟨q, h1, hq, h⟩ |
    ⟨q, h1, hq, D, hD, hp, h⟩ | h | h
  · exact .inl h
  · exact .inr (.inl ⟨q, hQ _ q h1 (.of_projectiveSum h), hq, h⟩)
  · exact .inr (.inr (.inl ⟨q, hQ _ q h1 (.of_projectiveSpace (by omega) h1 h), hq, h⟩))
  · exact .inr (.inr (.inr (.inl
      ⟨q, hQ _ q h1 (.of_projectiveSpace le_rfl h1 h), hq, D, hD, hp, h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

end TopComb.NerveMaps
