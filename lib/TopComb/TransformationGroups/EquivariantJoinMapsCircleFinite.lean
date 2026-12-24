module

public import TopComb.TransformationGroups.EquivariantJoinMapsCircle
public import TopComb.TransformationGroups.EquivariantJoinMapsPower
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange

@[expose] public section

/-!
# Joining two fixed points of a circle action: finite homotopy groups

Let the circle act on a path connected space `M` with fixed points `x` and `y`. If the groups
`π_{2j}(M)`, `1 ≤ j < n`, are finite, then for some `q ≥ 1` the points `x` and `y` are joined over
the sphere `S(n)` for the action `(c, z) ↦ cᵠ z`
(`TopComb.exists_joinedOverSphere_pow_of_finite`). This is the topological part of the first half
of G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.8 (p. 366).
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

/-- The elements of a finite homotopy group of a path connected space have a common exponent, at all
base points. -/
theorem exists_pow_eq_one_of_finite {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x : M}
    {N : ℕ} (h : Finite (HomotopyGroup (Fin (N + 1)) M x)) :
    ∃ q : ℕ, 0 < q ∧ ∀ z : M, ∀ b : HomotopyGroup (Fin (N + 1)) M z, b ^ q = 1 := by
  refine ⟨Nat.card (HomotopyGroup (Fin (N + 1)) M x), Nat.card_pos, fun z b => ?_⟩
  let e : HomotopyGroup (Fin (N + 1)) M z ≃* HomotopyGroup (Fin (N + 1)) M x :=
    TauCeti.homotopyGroupMulEquivOfPath (PathConnectedSpace.somePath z x)
  exact e.injective (by rw [map_pow, pow_card_eq_one', map_one])

/-- **Joining two fixed points of a circle action with finite homotopy groups**: if `M` is path
connected and `π_{2j}(M)` is finite for `1 ≤ j < n`, then there are `q ≥ 1` and an equivariant map
of the suspension of the unit sphere of `ℂⁿ` to `M` with the action `(c, z) ↦ cᵠ z`, which sends the
vertices to `x` and `y` (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 365). -/
theorem exists_joinedOverSphere_pow_of_finite {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] [MulAction UnitC M] [ContinuousSMul UnitC M] {x y : M}
    (hx : ∀ c : UnitC, c • x = x) (hy : ∀ c : UnitC, c • y = y) {n : ℕ} (hn : 1 ≤ n)
    (hM : ∀ j, 1 ≤ j → j < n → Finite (HomotopyGroup (Fin (2 * j)) M x)) :
    ∃ q : ℕ, 0 < q ∧ JoinedOverSphere (fun c : UnitC => c) (fun c z => c ^ q • z) n x y := by
  have step : ∀ (q n : ℕ), JoinedOverDisk (fun c : UnitC => c) (fun c z => c ^ q • z) n x y →
      JoinedOverSphere (fun c : UnitC => c) (fun c z => c ^ q • z) (n + 1) x y := fun q n h =>
    h.joinedOverSphere (w := powMonoidHom q) (continuous_pow q) (fun c => hx _) fun c => hy _
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, one_pos, step 1 0 (.of_path _ _ (PathConnectedSpace.somePath x y))⟩
  | succ n hn ih =>
    obtain ⟨q, hq, h⟩ := ih fun j h1 h2 => hM j h1 (h2.trans n.lt_succ_self)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨r, hr, h'⟩ := h.exists_joinedOverDisk_pow
      (exists_pow_eq_one_of_finite (hM (m + 1) hn (m + 1).lt_succ_self))
    refine ⟨r * q, Nat.mul_pos hr hq, step _ _ ?_⟩
    simpa only [← pow_mul] using h'

end TopComb
