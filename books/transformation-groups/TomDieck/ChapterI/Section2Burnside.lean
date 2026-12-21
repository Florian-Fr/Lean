module

public import TopComb.BurnsideRing.Basic
public import TopComb.BurnsideRing.DoubleCoset

/-!
# Chapter I, Section 2: the Burnside ring of a finite group, I(2.18)

T. tom Dieck, *Transformation Groups*, I(2.18), pp. 18–19. For a finite group `G`, `A⁺(G)` is
the semiring of isomorphism classes of finite `G`-sets and `A(G)` its Grothendieck ring, the
Burnside ring. The ring `A(G)` is `TopComb.BurnsideRing G` (the free abelian group on the
conjugacy classes of subgroups, with the ring structure detected by the marks); the class of a
finite `G`-set `S` is `TopComb.BurnsideRing.classOf S`.
-/

@[expose] public section

open MulAction TopComb TopComb.BurnsideRing

namespace TomDieck

universe u

variable {G : Type u} [Group G] [Finite G]

/-- **I(2.18)**, the definition of `A(G)`: disjoint union and cartesian product of finite
`G`-sets induce the addition and multiplication of `A(G)`, two finite `G`-sets have the same
class if and only if they are isomorphic, and every element is a difference of two classes; so
`A(G)` is the Grothendieck ring of the semiring `A⁺(G)` of isomorphism classes. -/
theorem definition_I_2_18 :
    (∀ (S T : Type u) [MulAction G S] [MulAction G T] [Finite S] [Finite T],
      classOf (S ⊕ T) = (classOf S + classOf T : BurnsideRing G)) ∧
    (∀ (S T : Type u) [MulAction G S] [MulAction G T] [Finite S] [Finite T],
      classOf (S × T) = (classOf S * classOf T : BurnsideRing G)) ∧
    (∀ (S T : Type u) [MulAction G S] [MulAction G T] [Finite S] [Finite T],
      classOf S = (classOf T : BurnsideRing G) ↔ Nonempty (GSetEquiv G S T)) ∧
    (∀ x : BurnsideRing G, ∃ (S T : Type u) (_ : MulAction G S) (_ : MulAction G T)
      (_ : Finite S) (_ : Finite T), x = classOf S - classOf T) :=
  ⟨fun S T _ _ _ _ => classOf_sum S T, fun S T _ _ _ _ => classOf_prod S T,
    fun _ _ _ _ _ _ => classOf_eq_classOf_iff,
    fun x => ⟨_, _, _, _, _, _, eq_classOf_sub_classOf x⟩⟩

/-- **I(2.18)**: additively, `A(G)` is the free abelian group on the classes `[G/H]`, `(H)` the
conjugacy classes of subgroups, and a finite `G`-set is the sum of its orbits. -/
theorem definition_I_2_18_basis :
    ∃ b : Module.Basis (OrbitType G) ℤ (BurnsideRing G),
      ∀ H : Subgroup G, b (OrbitType.mk H) = classOf (G ⧸ H) :=
  ⟨basis, basis_apply_mk⟩

/-- **I(2.18)**, the marks: `S ↦ |S^H|` extends to a ring homomorphism `φ_H : A(G) → ℤ` which
depends only on the conjugacy class of `H`. -/
theorem display_I_2_18 (H : Subgroup G) :
    (∀ (S : Type u) [MulAction G S] [Finite S],
      mark H (classOf S) = Nat.card (fixedPointsSet H S)) ∧
    ∀ K : Subgroup G, Subgroup.IsConjugate H K → mark H = (mark K : BurnsideRing G →+* ℤ) :=
  ⟨fun S _ _ => mark_classOf H S, fun _ h => mark_eq_of_isConjugate h⟩

/-- **I(2.18), Proposition 2**: `φ = (φ_H) : A(G) → ∏_{(H) ∈ Φ(G)} ℤ` is an injective ring
homomorphism. -/
theorem proposition_I_2_18_2 :
    Function.Injective (ghostHom : BurnsideRing G →+* (OrbitType G → ℤ)) :=
  ghostHom_injective

end TomDieck
