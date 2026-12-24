module

public import TopComb.Cech.NerveMaps.Main

/-!
# Chapter VII, Section 8: the degrees in the classification of involutions on `Sⁿ × Sᵐ`

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.8.1 (p. 410) with the values
`q = 1, 2, 4, 8`. The notation is that of
`CompactTransformationGroups/ChapterVII/DualitySpaces.lean`.

* `theorem_VII_8_1_degrees`: Theorem VII.8.1 with `q ∈ {1, 2, 4, 8}` in the cases 2, 3 and 4;
* `degree_of_square_ne_zero`: the property of the degree on which this rests.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech TopComb.CechBorel

namespace CompactTransformationGroups

universe u

/-- **The degrees of classes with a nonzero square** (Section VII.8, p. 410). Let `F` be a space,
`q ≥ 1`, and suppose that `Ȟⁱ(F; ℤ₂) = 0` for `q < i < 2q`. If `x² ≠ 0` for some
`x ∈ Ȟ^q(F; ℤ₂)`, then `q` is `1`, `2`, `4` or `8`. This is the property that the
book takes from the theorem of Adams on maps of Hopf invariant one. -/
theorem degree_of_square_ne_zero {F : Type u} [TopologicalSpace F] {q : ℕ} (h1 : 1 ≤ q)
    (hF : ∀ i, q < i → i < 2 * q → Subsingleton (CohomologyGroup (ZMod 2) F i))
    (x : CohomologyGroup (ZMod 2) F q) (hx : ringCup (rfl : q + q = q + q) x x ≠ 0) :
    q ∈ ({1, 2, 4, 8} : Set ℕ) :=
  NerveMaps.mem_of_hasSquare F q h1 ⟨⟨x, hx⟩, hF⟩

/-- **Theorem VII.8.1 with the values of `q`** (p. 410). Let `G = ℤ₂` act on the finitistic space
`X ∼₂ Sⁿ × Sᵐ`, `n ≤ m`, with `F ≠ ∅`. Then one of the following possibilities holds:

1. `F ∼₂ S^q × S^r`, `0 ≤ q ≤ n`, `0 ≤ r ≤ m`;
2. `F ∼₂ P²(q) # −P²(q)`, `n ≥ q`, `q = 1, 2, 4, 8`;
3. `F ∼₂ P³(q)`, `n > q`, `q = 1, 2, 4, 8`;
4. `F ∼₂ point + P²(q)`, `n > q`, `q = 1, 2, 4, 8`;
5. `F ∼₂ S^q + S^r`, `0 ≤ q ≤ m`, `0 ≤ r ≤ m`;
6. `F ∼₂ S^q`.

In the cases 4 and 5 the summands are open and closed subsets of `F`. -/
theorem theorem_VII_8_1_degrees {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : Finitistic X) {n m : ℕ} (hnm : n ≤ m) (h : IsCohomologySphereProduct (ZMod 2) X n m)
    (hF : (fixedPoints G X).Nonempty) :
    (∃ q ≤ n, ∃ r ≤ m, IsCohomologySphereProduct (ZMod 2) (fixedPoints G X) q r) ∨
    (∃ q ∈ ({1, 2, 4, 8} : Set ℕ), q ≤ n ∧
      IsCohomologyProjectiveSum (ZMod 2) (fixedPoints G X) q) ∨
    (∃ q ∈ ({1, 2, 4, 8} : Set ℕ), q < n ∧
      IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) 3 q) ∨
    (∃ q ∈ ({1, 2, 4, 8} : Set ℕ), q < n ∧ ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk 2 ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod 2) D 2 q) ∨
    (∃ q ≤ m, ∃ r ≤ m, ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologySphere 2 D q ∧ IsModCohomologySphere 2 ↥Dᶜ r) ∨
    ∃ q, IsModCohomologySphere 2 (fixedPoints G X) q :=
  have : Nonempty (fixedPoints G X) := hF.to_subtype
  NerveMaps.involution_sphereProduct_of_hasSquare hG hX hnm h NerveMaps.mem_of_hasSquare

end CompactTransformationGroups
