module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Connected.TotallyDisconnected
import TopComb.LieGroups.Finiteness.Jordan

/-!
# Chapter IV, Section 6: Jordan's theorem on finite subgroups

T. tom Dieck, *Transformation Groups*, IV (6.4), pp. 261–262: for the compact Lie groups of given
dimension and number of components there is a number `j` such that every finite subgroup `H` has a
normal abelian subgroup `A_H` with `|H/A_H| < j`, where `H ⊆ K` implies `A_H ⊆ A_K`.

A Lie group is Mathlib's `LieGroup I ∞ G` for a model with corners `I` on a finite-dimensional real
space `E`; its dimension is `Module.finrank ℝ E`. The set `Fin(G)` consists of the subgroups `H` with
`Finite H`, and `|H/A|` is `A.relIndex H`.

The book deduces the theorem for all groups from the one for a single orthogonal group, by the
finiteness theorem (6.5). The proof here applies the commutator argument to the adjoint
representation instead, and does not use (6.5); see `TopComb.LieGroups.Finiteness.Jordan`.
-/

@[expose] public section

open Module Manifold TopComb
open scoped ContDiff

namespace TomDieck

/-- **Theorem IV.(6.4)** (p. 261), Jordan's theorem. There is an integer `j`, depending only on the
dimension `d` and the number `c` of components of the compact Lie group `G`, such that every finite
subgroup `H` of `G` has a normal abelian subgroup `A_H` with `|H/A_H| < j`. Moreover, the `A_H` can
be chosen in such a way that `H ≤ K` implies `A_H ≤ A_K`. (The statement covers the groups with at
most `c` components.) -/
theorem theorem_IV_6_4 (d c : ℕ) :
    ∃ j : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {MG : Type*} [TopologicalSpace MG] (I : ModelWithCorners ℝ E MG)
      (G : Type*) [TopologicalSpace G] [ChartedSpace MG G] [Group G]
      [LieGroup I ∞ G] [CompactSpace G], finrank ℝ E = d → Nat.card (ConnectedComponents G) ≤ c →
        ∃ A : Subgroup G → Subgroup G,
          (∀ H : Subgroup G, Finite H → A H ≤ H ∧ ((A H).subgroupOf H).Normal ∧
            (∀ a ∈ A H, ∀ b ∈ A H, a * b = b * a) ∧ (A H).relIndex H < j) ∧
          ∀ H K : Subgroup G, Finite H → Finite K → H ≤ K → A H ≤ A K := by
  obtain ⟨m, hm⟩ := exists_forall_isJordanFamily_lieGroup d
  refine ⟨c * m, fun {E} _ _ _ {MG} _ I G _ _ _ _ _ hd hc => ?_⟩
  obtain ⟨A, hA⟩ := hm I G hd
  exact ⟨A, fun H hH => ⟨hA.le H, hA.normal H, hA.comm H hH,
    (hA.relIndex_lt H hH).trans_le (Nat.mul_le_mul_right m hc)⟩, fun H K _ _ h => hA.mono h⟩

/-- **Theorem IV.(6.4)** (p. 261) for a unitary (`𝕜 = ℂ`) or orthogonal (`𝕜 = ℝ`) group: the case to
which the book reduces the theorem. For a finite-dimensional inner product space `F` there is `j`
such that every finite subgroup `H` of the group of isometries of `F` has a normal abelian subgroup
`A_H` with `|H/A_H| < j`, where `H ≤ K` implies `A_H ≤ A_K`. -/
theorem theorem_IV_6_4_unitary (𝕜 : Type*) [RCLike 𝕜] (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F] :
    ∃ (j : ℕ) (A : Subgroup (unitary (F →L[𝕜] F)) → Subgroup (unitary (F →L[𝕜] F))),
      (∀ H : Subgroup _, Finite H → A H ≤ H ∧ ((A H).subgroupOf H).Normal ∧
        (∀ a ∈ A H, ∀ b ∈ A H, a * b = b * a) ∧ (A H).relIndex H < j) ∧
      ∀ H K : Subgroup _, Finite H → Finite K → H ≤ K → A H ≤ A K := by
  obtain ⟨j, A, hA⟩ := exists_isJordanFamily_unitary 𝕜 F
  exact ⟨j, A, fun H hH => ⟨hA.le H, hA.normal H, hA.comm H hH, hA.relIndex_lt H hH⟩,
    fun H K _ _ h => hA.mono h⟩

end TomDieck
