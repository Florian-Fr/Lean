module

public import TopComb.EquivariantRetracts.Pullback
public import TopComb.Mackey.GlobalCategory

/-!
# Chapter IV, Section 8, Exercises

T. tom Dieck, *Transformation Groups*, IV (8.14), pp. 278–279: Exercise 2 for compact Lie groups,
and Exercises 4, 5 and 6 for finite groups.

In Exercises 4, 5 and 6 a finite `(G, H)`-complex with free right action of `H` is a finite
`(G, H)`-set, that is, a finite set with an action of `G × H` where `(g, h)` acts by
`x ↦ g x h⁻¹`. The group
`U(G, H)` is `TopComb.GlobalMackey.rightFreePart G H`, the category `Ω` is
`TopComb.GlobalMackey.GlobalGroup`, and `X ×_H Y` is `TopComb.GlobalMackey.Balanced H X Y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.BurnsideRing TopComb.GlobalMackey

namespace TomDieck

universe u v

/-- **IV(8.14), Exercise 2**: the space `C` of diagram (8.2) is a compact `G`-ENR. Let `H₂` be a
closed subgroup of the compact Lie group `G`, let `A` and `B` be compact `G`-ENRs, and let
`β₁ : A → G/H₂` and `β₂ : B → G/H₂` be `G`-maps. Then the pullback `C` of `β₁` and `β₂` is a compact
`G`-ENR. -/
theorem exercise_IV_8_14_2 {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H₂ : Subgroup G)
    (hH₂ : IsClosed (H₂ : Set G)) {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MulAction G A] [MulAction G B] [CompactSpace A] [CompactSpace B] (hA : IsGENR G A)
    (hB : IsGENR G B) {β₁ : A → G ⧸ H₂} {β₂ : B → G ⧸ H₂} (h₁ : Continuous β₁)
    (h₂ : Continuous β₂) (h₁' : ∀ (g : G) a, β₁ (g • a) = g • β₁ a)
    (h₂' : ∀ (g : G) b, β₂ (g • b) = g • β₂ b) :
    CompactSpace (equivariantPullback β₁ β₂ h₁' h₂') ∧
      IsGENR G (equivariantPullback β₁ β₂ h₁' h₂') := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := hH₂
  have : T2Space (G ⧸ H₂) := inferInstance
  exact ⟨compactSpace_equivariantPullback h₁ h₂ h₁' h₂', hA.pullback hG hB h₁ h₂ h₁' h₂'⟩

section Groups

variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

/-- **IV(8.14), Exercise 4**: `X ↦ [X] ∈ U(G, H)` is the universal additive invariant for the finite
`(G, H)`-sets with free right action of `H`. -/
theorem exercise_IV_8_14_4_universal {A : Type v} [AddCommGroup A]
    (Φ : ∀ (X : Type u) [MulAction (G × H) X] [Finite X], RightFree G H X → A)
    (hcongr : ∀ (X Y : Type u) [MulAction (G × H) X] [Finite X] [MulAction (G × H) Y] [Finite Y]
      (hX : RightFree G H X) (hY : RightFree G H Y), GSetEquiv (G × H) X Y → Φ X hX = Φ Y hY)
    (hadd : ∀ (X Y : Type u) [MulAction (G × H) X] [Finite X] [MulAction (G × H) Y] [Finite Y]
      (hX : RightFree G H X) (hY : RightFree G H Y) (hXY : RightFree G H (X ⊕ Y)),
      Φ (X ⊕ Y) hXY = Φ X hX + Φ Y hY) :
    ∃! f : rightFreePart G H →+ A, ∀ (X : Type u) [MulAction (G × H) X] [Finite X]
      (hX : RightFree G H X), f ⟨classOf X, classOf_mem_rightFreePart hX⟩ = Φ X hX :=
  existsUnique_additive Φ hcongr hadd

variable (G H) in
/-- **IV(8.14), Exercise 4**: `U(G, H)` has a `ℤ`-basis which consists of the classes of the
`(G, H)`-bundles over homogeneous spaces. The bundles over `G/K` are the sets
`(G × H)/L = G ×_K H` for the graphs `L` of the homomorphisms `K → H`, and two of them give the same
basis element exactly when the subgroups `L` are conjugate. -/
theorem exercise_IV_8_14_4_basis :
    (∃ b : Module.Basis (freeTypes G H) ℤ (rightFreePart G H),
      ∀ o, (b o : BurnsideRing (G × H)) = classOf ((G × H) ⧸ o.1.out)) ∧
    (∀ L : Subgroup (G × H), OrbitType.mk L ∈ freeTypes G H ↔
      ∃ (K : Subgroup G) (φ : K →* H), L = graphSubgroup K φ) ∧
    ∀ L L' : Subgroup (G × H), OrbitType.mk L = OrbitType.mk L' ↔ Subgroup.IsConjugate L L' :=
  ⟨⟨rightFreeBasis G H, fun o => by
      rw [coe_rightFreeBasis, classOf_quotient, OrbitType.mk_out]⟩,
    fun _ => mk_mem_freeTypes_iff.trans rightFree_quotient_iff, fun _ _ => OrbitType.mk_eq_mk_iff⟩

end Groups

/-- **IV(8.14), Exercise 5**: there is a category `Ω` with objects the finite groups and with
morphism groups `U(G, H)`. The composition is biadditive and given by `(X, Y) ↦ X ×_H Y`, and the
identity of `G` is the class of `G` with left and right translation. -/
theorem exercise_IV_8_14_5 :
    (∀ (G H K : GlobalGroup.{u}) (X Y : Type u) [MulAction (G.carrier × H.carrier) X] [Finite X]
      [MulAction (H.carrier × K.carrier) Y] [Finite Y] (hX : RightFree G.carrier H.carrier X)
      (hY : RightFree H.carrier K.carrier Y),
      ((⟨classOf X, classOf_mem_rightFreePart hX⟩ : G ⟶ H) ≫
        (⟨classOf Y, classOf_mem_rightFreePart hY⟩ : H ⟶ K) : G ⟶ K) =
          ⟨classOf (Balanced H.carrier X Y), classOf_mem_rightFreePart (hX.balanced hY)⟩) ∧
    (∀ (G H K : GlobalGroup.{u}) (x x' : G ⟶ H) (y y' : H ⟶ K),
      (x + x') ≫ y = x ≫ y + x' ≫ y ∧ x ≫ (y + y') = x ≫ y + x ≫ y') ∧
    ∀ G : GlobalGroup.{u},
      𝟙 G = ⟨classOf (Translation G.carrier), classOf_mem_rightFreePart rightFree_translation⟩ :=
  ⟨fun _ _ _ X Y _ _ _ _ _ _ => Subtype.ext (bisetComp_classOf X Y),
    fun _ _ _ _ _ _ _ => ⟨Preadditive.add_comp _ _ _ _ _ _, Preadditive.comp_add _ _ _ _ _ _⟩,
    fun _ => rfl⟩

/-- **IV(8.14), Exercise 5**, the name global Mackey functor: every basis element of `U(G, H)`, the
bundle over `G/K` of a homomorphism `φ : K → H`, is the composite of the induction morphism of the
subgroup `K` of `G` and the restriction morphism of `φ`. Therefore a contravariant additive functor
on `Ω` is determined by its values on finite groups, by restrictions along homomorphisms and by
inductions from subgroups. -/
theorem exercise_IV_8_14_5_factorization {G H : GlobalGroup.{u}} (K : Subgroup G.carrier)
    (φ : K →* H.carrier) :
    bundleHom K φ = inductionHom G K ≫ restrictionHom (G := ⟨K⟩) φ :=
  bundleHom_eq_comp K φ

/-- **IV(8.14), Exercise 6**: there is a contravariant additive functor `M` from `Ω` to abelian
groups with `M(G) = A(G)` and `M([E]) : [X] ↦ [E ×_H X]`. -/
theorem exercise_IV_8_14_6 :
    globalBurnside.{u}.Additive ∧
    (∀ G : GlobalGroup.{u}, (globalBurnside.obj (.op G) : Type u) = BurnsideRing G.carrier) ∧
    ∀ (G H : GlobalGroup.{u}) (E X : Type u) [MulAction (G.carrier × H.carrier) E] [Finite E]
      [MulAction H.carrier X] [Finite X] (hE : RightFree G.carrier H.carrier E),
      (globalBurnside.map (Quiver.Hom.op
        (⟨classOf E, classOf_mem_rightFreePart hE⟩ : G ⟶ H))).hom
          (classOf X : BurnsideRing H.carrier) =
        (classOf (Tensor G.carrier H.carrier E X) : BurnsideRing G.carrier) :=
  ⟨inferInstance, fun _ => rfl, fun _ _ E X _ _ _ _ _ => tensorHom_classOf E X⟩

/-- **IV(8.14), Exercise 6**, the explicit description of `M([E])` for the bundle `E = G ×_K H` over
`G/K` which belongs to `φ : K → H`: it is the restriction along `φ` followed by the induction from
`K` to `G`. -/
theorem exercise_IV_8_14_6_bundle {G H : GlobalGroup.{u}} (K : Subgroup G.carrier)
    (φ : K →* H.carrier) (x : BurnsideRing H.carrier) :
    (globalBurnside.map (Quiver.Hom.op (bundleHom K φ))).hom x = ind K (res φ x) :=
  tensorHom_graph K φ x

end TomDieck
