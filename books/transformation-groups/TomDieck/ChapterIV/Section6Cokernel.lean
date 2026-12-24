module

public import TopComb.BurnsideRingLie.CokernelExponent

/-!
# Chapter IV, Section 6: the exponent of the cokernel of `A(G) → C(G)`

T. tom Dieck, *Transformation Groups*, Proposition IV.(6.15), p. 266, for a compact Lie group `G`, and
the remark on p. 255 that the torsion group `C(G)/A(G)` has bounded exponent.

`A(G)` is `TopComb.LieBurnsideRing G`, `φ(G)` is the space `finiteWeylClasses G` of the conjugacy
classes `(H)` of closed subgroups with finite `WH = NH/H`, `C(G)` is the ring of locally constant functions
`φ(G) → ℤ`, and `φ : A(G) → C(G)` is `LieBurnsideRing.ghost G`.
-/

@[expose] public section

open TopComb TopologicalSpace

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Proposition IV.(6.15)** (p. 266). Let `G` be a compact Lie group. The numbers `|NH/H|`,
`(H) ∈ φ(G)`, have a least common multiple `n ≠ 0`, and the cokernel of `φ : A(G) → C(G)` has
exponent `n`: an integer `k` satisfies `k C(G) ⊆ φ(A(G))` if and only if `n` divides `k`. -/
theorem proposition_IV_6_15_lie :
    ∃ n : ℕ, n ≠ 0 ∧
      (∀ m : ℕ, n ∣ m ↔
        ∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) →
          Nat.card (NormalizerQuotient H.toSubgroup) ∣ m) ∧
      ∀ k : ℤ, (∀ z : LocallyConstant (finiteWeylClasses G) ℤ,
        ∃ x : LieBurnsideRing G, LieBurnsideRing.ghost G x = k • z) ↔ (n : ℤ) ∣ k :=
  ⟨LieBurnsideRing.weylExponent G, LieBurnsideRing.weylExponent_ne_zero G,
    fun _ => LieBurnsideRing.weylExponent_dvd_iff_subgroup,
    fun k => LieBurnsideRing.forall_smul_mem_range_ghost_iff k⟩

end TomDieck
