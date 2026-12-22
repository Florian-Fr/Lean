module

public import TopComb.Cech.CyclicSquare
public import TopComb.Cech.FreePGroup
public import TopComb.Cech.SemifreePGroup

/-!
# Chapter III, Section 4. Semifree and free p-group actions

Propositions (4.31), (4.41) and (4.43) of tom Dieck, *Transformation Groups*, pp. 204 and 207.
As in Section4Smith, the topological statements use Čech cohomology of finitistic
paracompact Hausdorff spaces.
-/

@[expose] public section

namespace TomDieck

open TopComb TopComb.Cech MulAction

variable {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **Proposition (4.31)**. When a cyclic group of order four acts on a mod two
cohomology n-sphere, the fixed set of its order two subgroup has even codimension.
The empty set has dimension `-1`. -/
theorem proposition_III_4_31 {C : Type*} [Group C] [Finite C] [IsCyclic C]
    [MulAction C X] [ContinuousConstSMul C X] (hC : Nat.card C = 4)
    (A : Subgroup C) (hA : Nat.card A = 2) (hX : Finitistic X) {n : ℕ}
    (hsph : IsModCohomologySphere 2 X n) :
    (IsEmpty (fixedPoints A X) ∧ Odd n) ∨
      ∃ r ≤ n, IsModCohomologySphere 2 (fixedPoints A X) r ∧ Even (n - r) :=
  fixed_sphere_of_cyclic_four A hC hA hX hsph

/-- **Proposition (4.41)**. If `ℤ/p × ℤ/p` acts semifreely on a mod p cohomology
n-sphere, the fixed set is a cohomology n-sphere. This excludes both a fixed sphere
of strictly smaller dimension and the empty fixed set. -/
theorem proposition_III_4_41 [MulAction (Multiplicative (ZMod p × ZMod p)) X]
    [ContinuousConstSMul (Multiplicative (ZMod p × ZMod p)) X]
    (hX : Finitistic X) {n : ℕ} (hsph : IsModCohomologySphere p X n)
    (hsemi : ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : X), g ≠ 1 → g • x = x →
      x ∈ fixedPoints (Multiplicative (ZMod p × ZMod p)) X) :
    IsModCohomologySphere p (fixedPoints (Multiplicative (ZMod p × ZMod p)) X) n :=
  fixed_sphere_of_semifree_of_card_eq_prime_sq hsemi hX Smith.card_zmod_prod
    Smith.not_isCyclic_zmod_prod hsph

variable {G : Type*} [Group G] [Finite G]

/-- **Proposition (4.43)**. A finite p-group whose abelian subgroups are all cyclic
is cyclic or, for `p = 2`, generalized quaternion. The parameter in Mathlib's
`QuaternionGroup m` gives order `4m`, so the quaternion case starts at order eight. -/
theorem proposition_III_4_43 (hG : IsPGroup p G)
    (hab : ∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → IsCyclic H) :
    IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, Nonempty (QuaternionGroup (2 ^ (k + 1)) ≃* G)) :=
  cyclic_or_quaternion_of_abelian_subgroups_cyclic hG hab

/-- **Application of (4.43)**. For free actions of a finite p-group it suffices that
the space be a mod p cohomology sphere. -/
theorem cyclic_or_quaternion_III_4_43_of_free [MulAction G X] [ContinuousConstSMul G X]
    (hG : IsPGroup p G) (hX : Finitistic X) {n : ℕ} (hsph : IsModCohomologySphere p X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, Nonempty (QuaternionGroup (2 ^ (k + 1)) ≃* G)) :=
  cyclic_or_quaternion_of_free hG hX hsph hfree

end TomDieck
