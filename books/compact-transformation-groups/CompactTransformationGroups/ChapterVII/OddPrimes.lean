module

public import TopComb.CechBorel.OddPrimeProducts
public import TopComb.CechBorel.OddPrimeTrivialAction

/-!
# Chapter VII, Sections 2 and 9: actions that are trivial on integral cohomology, and actions of
`ℤ_p`, `p` odd, on `Sⁿ × Sᵐ`

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.2.2 (p. 376) and Theorem
VII.9.1 (p. 416). The group `G` has prime order `p` (`Nat.card G = p`) and acts by homeomorphisms on
a paracompact Hausdorff space `X`; `F` is `MulAction.fixedPoints G X` with the subspace topology,
and "finitistic" is `TopComb.Cech.Finitistic X`.

* `Ȟⁿ(X, A; ℤ)` is the Čech cohomology group with the coefficients `Cech.intCoeff`, and the action
  of `g ∈ G` on it is the map `smulCohomologyMap` induced by `x ↦ g x`.
* `rk` is `rankENat`, with values in `ℕ ∪ {∞}`.
* `X ∼_p Y` says that the mod `p` Čech cohomology rings are isomorphic as graded rings. It is
  expressed by generators and bases of the ring: `IsCohomologySphereProduct` for `Sⁿ × Sᵐ`,
  `IsCohomologyProjectiveSpace` for `Pʰ(q)`, `IsModCohomologySphere` for `S^q` and
  `IsModCohomologyDisk p Y ∅ 0` for a point; a disjoint union is a decomposition into two open and
  closed subsets.

The results: `theorem_VII_2_2`, and `theorem_VII_9_1` without the last assertion of the theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel
open scoped Pointwise

namespace CompactTransformationGroups

universe u

/-- **Theorem VII.2.2** (p. 376). Let `p` be a prime and let `G = ℤ_p` act on the finitistic space
`X` with `A ⊆ X` closed and invariant. Suppose that `G` acts trivially on `Ȟ^*(X, A; ℤ)`. Then, for
each `k`, `∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`.

In the book `X` is finite-dimensional; the statement for finitistic spaces is mentioned on p. 378.
The sums may be infinite. -/
theorem theorem_VII_2_2 {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {A : Set X} (hA : IsClosed A)
    (hA' : ∀ g : G, g • A ⊆ A)
    (hT : ∀ (g : G) (n : ℕ), smulCohomologyMap intCoeff.{u} n hA' g = 𝟙 _) (k : ℕ) :
    ∑' i, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) (k + 2 * i)) ≤
      ∑' i, rankENat (ZMod p)
        (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) (k + 2 * i)) :=
  tsum_rank_fixed_le_of_trivial_int hG hA hA' hX hT k

/-- **Theorem VII.9.1** (p. 416), without its last assertion. Let `p` be an odd prime and let
`G = ℤ_p` act on the finitistic space `X ∼_p Sⁿ × Sᵐ`, `n ≤ m`, `0 < m`. If `F ≠ ∅`, then one of the
following holds:

1. `F ∼_p S^q × S^r` with `n − q ≥ 0` even and `m − r ≥ 0` even;
2. `F ∼_p P³(q)` with `n`, `m`, `q` even and `q < n`;
3. `F ∼_p (point + P²(q))` with `n`, `m`, `q` even and `q < n`;
4. `F ∼_p S^q + S^r`, where either `n`, `m`, `q`, `r` are even and `m ≥ q`, `m ≥ r`, or `n` is even,
   `m`, `q`, `r` are odd and `m ≥ q`, `m ≥ r`, or `m` is even, `n`, `q`, `r` are odd and `n ≥ q`,
   `n ≥ r`;
5. `F ∼_p S^q` with `n` even, `m` odd and `q` odd;
6. `F ∼_p (point + S^q)` with `n = m` odd, `q` even, `q < n` and `p = 3`;
7. `F ∼_p P²(q)` with `n = m` odd, `q` even, `q < n` and `p = 3`.

The book assumes that `Ȟ^*(X; ℤ)` is finitely generated and says that this is for convenience only;
the assumption is not used here. The hypothesis `0 < m` excludes only `n = m = 0`: the space
`S⁰ × S⁰` has four points, and `ℤ₃` can permute three of them, so that `F` is one point. The last
assertion, that `n = m = 1, 3, 7` in the cases (6) and (7) for `X = Sⁿ × Sᵐ`, is not treated
here. -/
theorem theorem_VII_9_1 {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    (hp : p ≠ 2) {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)
    (h : IsCohomologySphereProduct (ZMod p) X n m) (hF : (fixedPoints G X).Nonempty) :
    (∃ q ≤ n, ∃ r ≤ m, Even (n - q) ∧ Even (m - r) ∧
      IsCohomologySphereProduct (ZMod p) (fixedPoints G X) q r) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) (fixedPoints G X) 3 q) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧ ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧ IsCohomologyProjectiveSpace (ZMod p) D 2 q) ∨
    (∃ q r, ((Even n ∧ Even m ∧ Even q ∧ Even r ∧ q ≤ m ∧ r ≤ m) ∨
        (Even n ∧ Odd m ∧ Odd q ∧ Odd r ∧ q ≤ m ∧ r ≤ m) ∨
        (Odd n ∧ Even m ∧ Odd q ∧ Odd r ∧ q ≤ n ∧ r ≤ n)) ∧
      ∃ D : Set (fixedPoints G X), IsClopen D ∧ IsModCohomologySphere p D q ∧
        IsModCohomologySphere p ↥Dᶜ r) ∨
    (Even n ∧ Odd m ∧ ∃ q, Odd q ∧ IsModCohomologySphere p (fixedPoints G X) q) ∨
    (p = 3 ∧ n = m ∧ Odd n ∧ ∃ q < n, Even q ∧ ∃ D : Set (fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧ IsModCohomologySphere p D q) ∨
    (p = 3 ∧ n = m ∧ Odd n ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) (fixedPoints G X) 2 q) :=
  haveI : Nonempty (fixedPoints G X) := hF.to_subtype
  fixedPoints_sphereProduct hG hp hX hnm hm h

end CompactTransformationGroups
