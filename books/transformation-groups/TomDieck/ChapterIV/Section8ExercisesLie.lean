module

public import TopComb.BurnsideRingLie.Restriction.GlobalCategoryLie

/-!
# Chapter IV, Section 8, Exercises 4 to 6 for compact Lie groups

T. tom Dieck, *Transformation Groups*, IV (8.14), p. 278.

A `(G, H)`-space, with a left action of `G` and a commuting right action of `H`, is a
`(G × H)`-space where `(g, h)` acts by `x ↦ g x h⁻¹`; `TopComb.GlobalMackey.RightFree G H X` says
that `H` acts freely. The group `U(G, H)` is `TopComb.LieMackey.rightFreeClasses G H`. It consists
of the classes of the compact `(G × H)`-ENRs with free action of `H` in the group `U'(G × H)` of all
compact `(G × H)`-ENRs of IV, Section 1. The category `Ω` is `TopComb.CompactLieGroup`, the space `X
×_H Y` is `TopComb.CompactGENR.balanced X Y`, and `E ×_H X` is `TopComb.CompactGENR.tensor E X`.

For finite groups see `TomDieck.exercise_IV_8_14_4_universal` and the following theorems in
`Section8Exercises`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.GlobalMackey TopComb.LieMackey TopComb.EulerClassGroup

namespace TomDieck

universe u v

section Groups

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [hH : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]

/-- **IV(8.14), Exercise 4** for compact Lie groups: `X ↦ [X] ∈ U(G, H)` is the universal additive
invariant for the finite `(G, H)`-complexes with free right action of `H`. An additive invariant
satisfies the conditions of IV(1.19): homotopy invariance, additivity for pushouts along
cofibrations, and the value `0` on the empty complex. -/
theorem exercise_IV_8_14_4_universal_lie {A : Type v} [AddCommGroup A]
    (b : RightFreeInvariant G H A) :
    ∃! f : rightFreeClasses G H →+ A, ∀ (X : FiniteGComplex (G × H))
      (hX : RightFree G H X.space), f ⟨ofComplex X, of_mem_rightFreeClasses hX⟩ = b.toFun X hX :=
  existsUnique_rightFreeInvariant b

variable (G H) in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H] in
/-- **IV(8.14), Exercise 4** for compact Lie groups: `U(G, H)` has a `ℤ`-basis which consists of the
classes of the `(G, H)`-bundles over homogeneous spaces. The bundles over `G/K` are the spaces
`(G × H)/L = G ×_K H` for the graphs `L` of the continuous homomorphisms `K → H`, for `K` a closed
subgroup of `G`, and two of them give the same basis element exactly when the subgroups `L` are
conjugate. -/
theorem exercise_IV_8_14_4_basis_lie :
    (∃ b : Module.Basis (closedFreeTypes G H) ℤ (rightFreeClasses G H),
      ∀ o, (b o : EulerClassGroup (G × H)) =
        of (.orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) o.1.1.out o.1.2)) ∧
    (∀ L : Subgroup (G × H), IsClosed (L : Set (G × H)) → (OrbitType.mk L ∈ freeTypes G H ↔
      ∃ (K : Subgroup G) (φ : K →* H), IsClosed (K : Set G) ∧ Continuous φ ∧
        L = graphSubgroup K φ)) ∧
    ∀ L L' : Subgroup (G × H), OrbitType.mk L = OrbitType.mk L' ↔ Subgroup.IsConjugate L L' :=
  ⟨⟨rightFreeClassBasis G H, coe_rightFreeClassBasis⟩,
    fun _ hL => mk_mem_freeTypes_iff.trans (rightFree_quotient_iff_continuous hL),
    fun _ _ => OrbitType.mk_eq_mk_iff⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H] in
/-- **IV(8.14), Exercise 4** for compact Lie groups: `U(G, H)` can be defined by compact
`(G, H)`-ENRs. Every compact `(G × H)`-ENR with free action of `H` has a class in `U(G, H)`, every
element is the class of such an ENR and also the class of a finite `(G, H)`-complex with free action
of `H`, and two ENRs have the same class if and only if the Euler characteristics of `X^L/NL` and
`Y^L/NL` agree for all closed subgroups `L` of `G × H`. -/
theorem exercise_IV_8_14_4_retracts_lie :
    (∀ x : EulerClassGroup (G × H), x ∈ rightFreeClasses G H ↔
      ∃ X : CompactGENR (G × H), RightFree G H X ∧ of X = x) ∧
    (∀ x : rightFreeClasses G H, ∃ Z : FiniteGComplex (G × H), RightFree G H Z.space ∧
      ofComplex Z = x.1) ∧
    ∀ X Y : CompactGENR (G × H), of X = of Y ↔ ∀ L : Subgroup (G × H),
      IsClosed (L : Set (G × H)) → fixedOrbitEulerChar L X = fixedOrbitEulerChar L Y :=
  ⟨fun _ => Iff.rfl, exists_rightFree_complex, fun _ _ => of_eq_of_iff⟩

end Groups

/-- **IV(8.14), Exercise 5** for compact Lie groups: there is a category `Ω` with objects the
compact Lie groups and with morphism groups `U(G, H)`. The composition is biadditive and given by
`(X, Y) ↦ X ×_H Y`, for all compact `(G, H)`-ENRs `X` and compact `(H, K)`-ENRs `Y` with free right
actions, and the identity of `G` is the class of `G` with left and right translation. -/
theorem exercise_IV_8_14_5_lie :
    (∀ (G H K : CompactLieGroup.{u}) (X : CompactGENR (G.carrier × H.carrier))
      (Y : CompactGENR (H.carrier × K.carrier)) (hX : RightFree G.carrier H.carrier X)
      (hY : RightFree H.carrier K.carrier Y),
      ((⟨of X, of_mem_rightFreeClasses hX⟩ : G ⟶ H) ≫
        (⟨of Y, of_mem_rightFreeClasses hY⟩ : H ⟶ K) : G ⟶ K) =
          ⟨of (X.balanced Y), of_mem_rightFreeClasses (hX.balanced hY)⟩) ∧
    (∀ (G H K : CompactLieGroup.{u}) (x x' : G ⟶ H) (y y' : H ⟶ K),
      (x + x') ≫ y = x ≫ y + x' ≫ y ∧ x ≫ (y + y') = x ≫ y + x ≫ y') ∧
    ∀ G : CompactLieGroup.{u},
      𝟙 G = ⟨of (.translation G.carrier), CompactLieGroup.of_translation_mem G⟩ :=
  ⟨fun _ _ _ X Y _ _ => Subtype.ext (balancedHom_of X Y),
    fun _ _ _ _ _ _ _ => ⟨Preadditive.add_comp _ _ _ _ _ _, Preadditive.comp_add _ _ _ _ _ _⟩,
    fun _ => rfl⟩

/-- **IV(8.14), Exercise 5** for compact Lie groups, the name global Mackey functor: every basis
element of `U(G, H)`, the bundle over `G/K` of a continuous homomorphism `φ : K → H`, is the
composite of the induction morphism of the closed subgroup `K` of `G` and the restriction morphism
of `φ`. Therefore a contravariant additive functor on `Ω` is determined by its values on compact Lie
groups, by restrictions along continuous homomorphisms and by inductions from closed subgroups. -/
theorem exercise_IV_8_14_5_factorization_lie {G H : CompactLieGroup.{u}} {K : Subgroup G.carrier}
    (hK : IsClosed (K : Set G.carrier)) {φ : K →* H.carrier} (hφ : Continuous φ) :
    CompactLieGroup.bundleHom hK hφ = G.inductionHom hK ≫
      CompactLieGroup.restrictionHom (G := G.ofSubgroup K hK) (φ := φ) hφ :=
  CompactLieGroup.bundleHom_eq_comp hK hφ

/-- **IV(8.14), Exercise 6** for compact Lie groups: there is a contravariant additive functor `M`
from `Ω` to abelian groups with `M(G) = U(G)`, the group of compact `G`-ENRs, and with
`M([E]) : [X] ↦ [E ×_H X]`, for all compact `(G, H)`-ENRs `E` with free right action and all compact
`H`-ENRs `X`. -/
theorem exercise_IV_8_14_6_lie :
    CompactLieGroup.globalClasses.{u}.Additive ∧
    (∀ G : CompactLieGroup.{u},
      (CompactLieGroup.globalClasses.obj (.op G) : Type (u + 1)) = EulerClassGroup G.carrier) ∧
    ∀ (G H : CompactLieGroup.{u}) (E : CompactGENR (G.carrier × H.carrier))
      (X : CompactGENR H.carrier) (hE : RightFree G.carrier H.carrier E),
      (CompactLieGroup.globalClasses.map (Quiver.Hom.op
        (⟨of E, of_mem_rightFreeClasses hE⟩ : G ⟶ H))).hom
          (of X : EulerClassGroup H.carrier) = (of (E.tensor X) : EulerClassGroup G.carrier) :=
  ⟨inferInstance, fun _ => rfl, fun _ _ E X _ => LieMackey.tensorHom_of E X⟩

/-- **IV(8.14), Exercise 6** for compact Lie groups, the explicit description of `M([E])` for the
bundle `E = G ×_K H` over `G/K` which belongs to `φ : K → H`: it is `[X] ↦ [G ×_K φ^*X]`, the
restriction along `φ` followed by the induction from `K` to `G`. For the restriction morphism of a
continuous homomorphism `φ : G → H` it is `[X] ↦ [φ^*X]`. -/
theorem exercise_IV_8_14_6_bundle_lie {G H : CompactLieGroup.{u}} :
    (∀ (K : Subgroup G.carrier) (hK : IsClosed (K : Set G.carrier)) (φ : K →* H.carrier)
      (hφ : Continuous φ) (X : CompactGENR H.carrier),
      (CompactLieGroup.globalClasses.map (Quiver.Hom.op (CompactLieGroup.bundleHom hK hφ))).hom
        (of X : EulerClassGroup H.carrier) =
          (of ((X.restrictAlong φ hφ).induced hK) : EulerClassGroup G.carrier)) ∧
    ∀ (φ : G.carrier →* H.carrier) (hφ : Continuous φ) (X : CompactGENR H.carrier),
      (CompactLieGroup.globalClasses.map (Quiver.Hom.op (CompactLieGroup.restrictionHom hφ))).hom
        (of X : EulerClassGroup H.carrier) =
          (of (X.restrictAlong φ hφ) : EulerClassGroup G.carrier) :=
  ⟨fun _ hK _ hφ X => tensorHom_bundleClass hK hφ X, fun _ hφ X => tensorHom_graphClass hφ X⟩

end TomDieck
