module

public import TopComb.ColorfulIntersections.IteratedJoin

/-!
# Free actions, equivariant maps and the coindex of a join

For spaces `X`, `Y` with an action of `G`, the join `X ∗ Y` has the diagonal action
`g • [x, y, t] = [g • x, g • y, t]` (`Index/QuotientJoinIndex.lean`).

* `QuotientJoin.isCancelSMul`: the diagonal action is free if both actions are free.
* `QuotientJoin.map_smul`: the join of two equivariant maps is equivariant.
* `Z2.coindexGE_quotientJoin`: if `coind X ≥ a` and `coind Y ≥ b`, then
  `coind (X ∗ Y) ≥ a + b + 1`. This is the companion of `Z2.indexLE_quotientJoin`; it is
  Proposition 3.1(3) of arXiv:2012.15372 for `p = 2`.
-/

@[expose] public section

noncomputable section

open unitInterval

namespace TopComb

namespace QuotientJoin

variable {G X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-- The diagonal action on the join of two free `G`-spaces is free. -/
instance isCancelSMul [Group G] [MulAction G X] [MulAction G Y] [IsCancelSMul G X]
    [IsCancelSMul G Y] : IsCancelSMul G (QuotientJoin X Y) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g z hz => by
    obtain ⟨p, rfl⟩ := exists_mk z
    rw [smul_mk] at hz
    rcases mk_eq_mk_iff.mp hz with h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact IsCancelSMul.eq_one_of_smul (congrArg Prod.fst h)
    · exact IsCancelSMul.eq_one_of_smul h
    · exact IsCancelSMul.eq_one_of_smul h

/-- The join of two equivariant maps is equivariant. -/
theorem map_smul [Monoid G] [MulAction G X] [MulAction G Y] [MulAction G X'] [MulAction G Y']
    {f : C(X, X')} {h : C(Y, Y')} {g : G} (hf : ∀ x, f (g • x) = g • f x)
    (hh : ∀ y, h (g • y) = g • h y) (z : QuotientJoin X Y) :
    map f h (g • z) = g • map f h z := by
  obtain ⟨p, rfl⟩ := exists_mk z
  rw [smul_mk, map_mk, map_mk, smul_mk, hf, hh]

end QuotientJoin

namespace Z2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction ℤˣ X]
  [MulAction ℤˣ Y]

/-- **Coindex bound for the join of two `ℤ₂`-spaces.** If `coind X ≥ a` and `coind Y ≥ b`, then
`coind (X ∗ Y) ≥ a + b + 1`. -/
theorem coindexGE_quotientJoin {a b : ℕ} (hX : CoindexGE X a) (hY : CoindexGE Y b) :
    CoindexGE (QuotientJoin X Y) (a + b + 1) := by
  refine coindexGE_of_joinMap QuotientJoin.reversedMk (fun _ => rfl) ?_ ?_ hX hY
  · intro x y y' t ht
    obtain rfl : t = 0 := Subtype.ext ht
    change QuotientJoin.mk (x, y, σ 0) = QuotientJoin.mk (x, y', σ 0)
    rw [symm_zero, QuotientJoin.mk_one]
  · intro x x' y t ht
    obtain rfl : t = 1 := Subtype.ext ht
    change QuotientJoin.mk (x, y, σ 1) = QuotientJoin.mk (x', y, σ 1)
    rw [symm_one, QuotientJoin.mk_zero]

end Z2

end TopComb
