module

public import TopComb.AcyclicCat.FixedCategory
public import TopComb.AcyclicCat.QuotientBooleanLattice

/-!
# Chapter 14, Section 3: The Boolean lattice, and fixed points

D. N. Kozlov, *Combinatorial Algebraic Topology*, Example 14.17, p. 254, and Proposition 14.19,
pp. 255–256.

In Example 14.17 the Boolean lattice is the category with an arrow from `A` to `B` for `B ⊆ A`, as
in the book; here it is given by the poset `(Finset (Fin n))ᵒᵈ` with the opposite order. The group
`S_A` of the permutations that fix all elements outside `A` is the group
`fixingSubgroup (Equiv.Perm (Fin n)) Aᶜ`.

In Proposition 14.19 the subcategory of `C` fixed by a functor `T` is `FixedCat T`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial Topology
open TopComb TopComb.AcyclicCat TopComb.AcyclicCat.FixedCat

universe v u

namespace CombinatorialAlgebraicTopology

/-- **Example 14.17** (p. 254), the stabilizers: `Stab(A) = S_A × S_{[n] ∖ A}`. A permutation maps
`A` to itself if and only if it is a product of an element of `S_A` and an element of `S_{[n] ∖ A}`,
and the factors are unique. -/
theorem example_14_17_stabilizer (n : ℕ) (g : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    A.map g.toEmbedding = A ↔
      ∃! p : fixingSubgroup (Equiv.Perm (Fin n)) (A : Set (Fin n))ᶜ ×
          fixingSubgroup (Equiv.Perm (Fin n)) (A : Set (Fin n)),
        (p.1 : Equiv.Perm (Fin n)) * p.2 = g :=
  permFinsetAction_eq_self_iff_existsUnique

/-- **Example 14.17** (p. 254). The action of the symmetric group on the Boolean lattice satisfies
Condition (St) for the sets `S_A`; for an arrow from `A` to `B`, with `B ⊆ A`, one takes the
set `S_B`. -/
theorem example_14_17 (n : ℕ) :
    IsStFamily (orderAction (dualOrderAction (permFinsetAction (Fin n)))) (fun m =>
        (fixingSubgroup (Equiv.Perm (Fin n)) ((OrderDual.ofDual m.right : Finset (Fin n)) :
          Set (Fin n))ᶜ : Set (Equiv.Perm (Fin n)))) ∧
      ConditionSt (orderAction (dualOrderAction (permFinsetAction (Fin n)))) :=
  ⟨isStFamily_permFinset_orderDual (Fin n), _, isStFamily_permFinset_orderDual (Fin n)⟩

/-- **Example 14.17** (p. 254), the strong Condition (St). It holds for the action of the symmetric
group on the Boolean lattice if and only if `n ≤ 1`. -/
theorem example_14_17_strong (n : ℕ) :
    StrongConditionSt (orderAction (dualOrderAction (permFinsetAction (Fin n)))) ↔ n ≤ 1 :=
  (strongConditionSt_permFinset_orderDual_iff (Fin n)).trans Fin.subsingleton_iff_le_one

/-- **Example 14.17** (p. 254), the comparison of the stabilizers. For `B ⊆ A` the stabilizer of `B`
is contained in the stabilizer of `A` if and only if `A = B` or `A = [n]`. -/
theorem example_14_17_inclusion (n : ℕ) {A B : Finset (Fin n)} (h : B ⊆ A) :
    (∀ g : Equiv.Perm (Fin n), B.map g.toEmbedding = B → A.map g.toEmbedding = A) ↔
      A = B ∨ A = Finset.univ :=
  (forall_permFinsetAction_eq_self_iff h).trans (or_congr_right Finset.eq_univ_iff_forall.symm)

variable {C : Type u} [Category.{v} C] (T : C ⥤ C)

/-- **Proposition 14.19** (p. 255). The complex `Δ(C_T)` of the subcategory of `C` that is fixed by
the functor `T` is the subcomplex of `Δ(C)` that consists of the simplices fixed by `Δ(T)`. The
category and the functor are arbitrary. -/
theorem proposition_14_19 :
    SSet.Subcomplex.range (nerveMap (inclusion T)) = fixedSubcomplex (nerveMap T) ∧
      Nonempty (nerve (FixedCat T) ≅
        ((fixedSubcomplex (nerveMap T) : (nerve C).Subcomplex) : SSet)) :=
  ⟨range_nerveMap_fixedInclusion T, ⟨fixedNerveIso T⟩⟩

/-- **Proposition 14.19** (p. 255), the spaces. The inclusion of the fixed subcategory induces a
homeomorphism of the realization of `Δ(C_T)` with the closed subspace of the points of the
realization of `Δ(C)` that are fixed by `Δ(T)`. -/
theorem proposition_14_19_space :
    IsClosedEmbedding (SSet.toTop.map (nerveMap (inclusion T))) ∧
      Set.range (SSet.toTop.map (nerveMap (inclusion T))) =
        Function.fixedPoints (SSet.toTop.map (nerveMap T)) :=
  ⟨isClosedEmbedding_nerveMap_fixedInclusion T, range_toTop_nerveMap_fixedInclusion T⟩

variable {T} in
/-- **Section 14.3.4** (p. 255), the sentence before Proposition 14.19. Let `C` be an acyclic
category with finitely many objects and let `T` be a functor from `C` to itself that is injective on
objects. If `x ≠ T(x)`, then there is no morphism from `x` to `T(x)` and no morphism from `T(x)` to
`x`. -/
theorem section_14_3_4 [IsAcyclicCat C] [Finite C] (hT : Function.Injective T.obj) (x : C)
    (hx : x ≠ T.obj x) : IsEmpty (x ⟶ T.obj x) ∧ IsEmpty (T.obj x ⟶ x) :=
  ⟨⟨fun f => hx (obj_eq_of_hom_of_injective hT (.inl ⟨f⟩)).symm⟩,
    ⟨fun f => hx (obj_eq_of_hom_of_injective hT (.inr ⟨f⟩)).symm⟩⟩

/-- **Section 14.3.4** (p. 255), the role of the injectivity. For the constant functor on the chain
with two elements there are an object `x` with `T(x) ≠ x` and a morphism from `T(x)` to `x`. -/
theorem section_14_3_4_constant :
    ∃ (T : Fin 2 ⥤ Fin 2) (x : Fin 2), T.obj x ≠ x ∧ Nonempty (T.obj x ⟶ x) :=
  exists_hom_obj_ne

end CombinatorialAlgebraicTopology
