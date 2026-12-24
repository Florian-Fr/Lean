module

public import TomDieck.ChapterI.Section10Fundamental
public import TopComb.TransformationGroups.OrbitCategoryOrder.EndomorphismsIso
public import TopComb.TransformationGroups.OrbitCategoryOrder.SubgroupInduction

/-!
# Chapter I, Section 10: exercises

Exercises of (10.14) of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 76–77), on the orbit
categories and the fundamental categories of a `G`-space `X`, for a compact group `G`.

* `exercise_I_10_14_1`, `exercise_I_10_14_2`: composition in `π₁(G, X)` and in `π₁ᵈ(G, X)`;
* `exercise_I_10_14_3`: exactness of (10.10);
* `exercise_I_10_14_5`: the topology on `Aut₁(x)`;
* `exercise_I_10_14_6`, `exercise_I_10_14_6_order`, `exercise_I_10_14_6_components`: endomorphisms
  are isomorphisms, and the partial order on the isomorphism classes of objects;
* `exercise_I_10_14_7`: automorphism groups in `Tr(G, X)`, `Tr₀(G, X)` and `Q₀(G, X)`;
* `exercise_I_10_14_8`: induction from a closed subgroup.
-/

public section

noncomputable section

open TopComb CategoryTheory TauCeti MulAction
open TopComb.FundamentalOrbit TopComb.OrbitLoops

universe u

namespace TomDieck

section Fundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X]

/-- **Exercise I.(10.14) 1** (p. 76). The axioms of a category for `π₁(G, X)`, on the pairs
`(σ, [φ])` of a `G`-map of orbits and a homotopy class of paths: the pairs with constant paths are
left and right units for the composition of (10.7), and this composition is associative. -/
theorem exercise_I_10_14_1 {x y z w : FundamentalOrbit G X} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    (f ≫ g = mkHom ((data g).base.comp (data f).base)
      ((data f).path.trans ((data g).path.map (eqPre (data f).base)))) ∧
    mkHom (EquivariantMap.id G _) (Path.Homotopic.Quotient.refl x.point.map) ≫ f = f ∧
    f ≫ mkHom (EquivariantMap.id G _) (Path.Homotopic.Quotient.refl y.point.map) = f ∧
    (f ≫ g) ≫ h = f ≫ g ≫ h :=
  ⟨mkHom_comp f g, Category.id_comp f, Category.comp_id f, Category.assoc f g h⟩

open DiscreteFundamental in
/-- **Exercise I.(10.14) 2** (p. 76). Composition of morphisms in `π₁ᵈ(G, X)` is well defined: the
relation of (10.9) between representatives is preserved by the composition of (10.7). -/
theorem exercise_I_10_14_2 {x y z : DiscreteFundamental G X} {f f' : Arrow x y} {g g' : Arrow y z}
    (hf : f.Rel f') (hg : g.Rel g') : (f.comp g).Rel (f'.comp g') :=
  Arrow.rel_trans (Arrow.rel_comp_left hf g) (Arrow.rel_comp_right f' hg)

/-- **Exercise I.(10.14) 3** (p. 76). The sequence (10.10) is exact. -/
theorem exercise_I_10_14_3 [ContinuousSMul G X] (x : FundamentalOrbit G X) :
    Function.MulExact x.evaluateHom x.discreteLoopHom ∧
    Function.MulExact x.discreteLoopHom x.discreteProject ∧
    Function.Surjective x.discreteProject :=
  display_I_10_10 x

/-- **Exercise I.(10.14) 5** (p. 77). For a space of `G`-maps `G/H → X` which is locally path
connected and semilocally simply connected, `Aut₁(x)` is a topological group, and in the exact
sequence (10.8) the map onto the group of automorphisms of the component is a covering map with
discrete kernel, the image of the fundamental group. -/
theorem exercise_I_10_14_5 [ContinuousSMul G X] (x : FundamentalOrbit G X)
    [LocallyPathConnectedSpace x.Space] [SemilocallySimplyConnectedSpace x.Space] :
    (Function.Injective x.loopHom ∧ Function.MulExact x.loopHom x.componentHom ∧
      Function.Surjective x.componentHom) ∧
    IsTopologicalGroup (Aut x) ∧ IsTopologicalGroup x.ComponentAut ∧
    IsCoveringMap x.componentHom ∧ DiscreteTopology x.componentHom.ker :=
  ⟨display_I_10_8 x, display_I_10_8_topology x⟩

variable (G X) in
/-- **Exercise I.(10.14) 6** (p. 77), first part. In each of the categories `Or(G)`, `Or(G, 𝔉)`,
`Or(G, X)`, `π₀(G, X)`, `Tr(G, X)`, `Tr₀(G, X)`, `Q₀(G, X)`, `π₁(G, X)` and `π₁ᵈ(G, X)` of a compact
group `G`, endomorphisms are isomorphisms. -/
theorem exercise_I_10_14_6 [ContinuousSMul G X] (𝔉 : Set (Subgroup G)) :
    IsEICategory (OrbitCat G) ∧ IsEICategory (OrbitCat.restrict 𝔉) ∧
    IsEICategory (OrbitOver G X) ∧ IsEICategory (OrbitComponent G X) ∧
    IsEICategory (Transport G X) ∧ IsEICategory (ComponentTransport G X) ∧
    IsEICategory (ComponentQuotient G X) ∧ IsEICategory (FundamentalOrbit G X) ∧
    IsEICategory (DiscreteFundamental G X) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

/-- **Exercise I.(10.14) 8** (p. 77). Let `H` be a closed subgroup of `G`. There is a functor
`π₁ᵈ(H, res_H X) → π₁ᵈ(G, X)` which maps an object `α : H/K → X` to the adjoint map
`G ×_H H/K ≅ G/K → X`, `g K ↦ g α(eK)`. On the morphism represented by `σ : H/K → H/L` and a path
`φ` it is represented by the `G`-map `G/K → G/L` which extends `σ`. -/
theorem exercise_I_10_14_8 [ContinuousSMul G X] (H : Subgroup G) [IsClosed (H : Set G)]
    [CompactSpace H] :
    ∃ F : DiscreteFundamental H X ⥤ DiscreteFundamental G X,
      (∀ x, (F.obj x).sub = x.sub.map H.subtype ∧ ∀ g : G,
        (F.obj x).map (g : G ⧸ (F.obj x).sub) = g • x.map ((1 : H) : H ⧸ x.sub)) ∧
      ∀ (x y : DiscreteFundamental H X) (f : DiscreteFundamental.Arrow x y),
        ∃ f' : DiscreteFundamental.Arrow (F.obj x) (F.obj y),
          F.map (DiscreteFundamental.arrow f) = DiscreteFundamental.arrow f' ∧
          ∀ h h' : H, f.base (h : H ⧸ x.sub) = (h' : H ⧸ y.sub) →
            f'.base ((h : G) : G ⧸ (F.obj x).sub) = ((h' : G) : G ⧸ (F.obj y).sub) := by
  refine ⟨DiscreteFundamental.subgroupInduction X H, fun x =>
    ⟨rfl, DiscreteFundamental.subgroupInduction_obj_map x⟩, fun x y f =>
    ⟨DiscreteSubgroup.indArrow f, rfl, fun h h' e => ?_⟩⟩
  have h1 := DiscreteSubgroup.baseExpand_embed x y f.base (h : H ⧸ x.sub)
  rw [e, DiscreteSubgroup.embedOrbit_mk, DiscreteSubgroup.embedOrbit_mk] at h1
  exact h1

end Fundamental

/-- **Exercise I.(10.14) 6** (p. 77), second part. In a category in which endomorphisms are
isomorphisms, `[x] ≤ [y]` if there is a morphism `x → y` defines a partial order on the set of
isomorphism classes of objects. -/
theorem exercise_I_10_14_6_order (C : Type*) [Category* C] [IsEICategory C] :
    ∃ P : PartialOrder (Quotient (isIsomorphicSetoid C)),
      ∀ x y : C, P.le (Quotient.mk _ x) (Quotient.mk _ y) ↔ Nonempty (x ⟶ y) :=
  ⟨isoClassPartialOrder C, isoClassPartialOrder_le_iff C⟩

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X]

/-- **Exercise I.(10.14) 6** (p. 77), third part. The order for `π₀(G, X)`: let `x : G/H → X` and
`y : G/K → X` be `G`-maps, `c` the component of `x(eH)` in `X^H` and `d` the component of `y(eK)` in
`X^K`. Then `[x] ≤ [y]` if and only if there is `g ∈ G` with `g H g⁻¹ ⊆ K` and `g⁻¹ d ⊆ c`. -/
theorem exercise_I_10_14_6_components [ContinuousSMul G X] {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (x : EquivariantMap G (G ⧸ H) X)
    (y : EquivariantMap G (G ⧸ K) X) :
    Nonempty ((⟨H, hH, EquivariantHomotopyClasses.mk x⟩ : OrbitComponent G X) ⟶
      ⟨K, hK, EquivariantHomotopyClasses.mk y⟩) ↔
    ∃ g : G, (∀ h ∈ H, g * h * g⁻¹ ∈ K) ∧ ∀ b : {a : X // ∀ k ∈ K, k • a = a},
      Joined b (fixedPointEquiv K y) →
        ∃ a : {a : X // ∀ h ∈ H, h • a = a}, (a : X) = g⁻¹ • (b : X) ∧
          Joined a (fixedPointEquiv H x) :=
  OrbitComponent.nonempty_hom_mk_iff hH hK x y

/-- **Exercise I.(10.14) 7** (p. 77). Let `x : G/H → X` be a `G`-map, `c` the component of `x(eH)`
in `X^H`, and `N_c` the subgroup of the `g ∈ N(H)` with `g x(eH) ∈ c`.

* The automorphism group of `x` in `Tr(G, X)` is the isotropy group of `x(eH)` in `N(H)`.
* The automorphism group of `[x]` in `Tr₀(G, X)` is `N_c`.
* The automorphism group of `[x]` in `Q₀(G, X)` is the quotient of `N_c` by the subgroup
  `N_c ∩ C(H)` of the elements which centralize `H`. -/
theorem exercise_I_10_14_7 [ContinuousSMul G X] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (x : EquivariantMap G (G ⧸ H) X) :
    let x₀ : OrbitComponent G X := ⟨H, hH, EquivariantHomotopyClasses.mk x⟩
    (∃ e : Aut (show Transport G X from (⟨H, hH, x⟩ : OrbitOver G X)) ≃*
        (Subgroup.normalizer (H : Set G) ⊓ stabilizer G (x ((1 : G) : G ⧸ H)) : Subgroup G),
      ∀ a, (e a : G) = a.asIso.hom.1) ∧
    ∃ N : Subgroup G,
      (∀ g, g ∈ N ↔ g ∈ Subgroup.normalizer (H : Set G) ∧
        ∃ a : {a : X // ∀ h ∈ H, h • a = a}, (a : X) = g • x ((1 : G) : G ⧸ H) ∧
          Joined a (fixedPointEquiv H x)) ∧
      (∃ e : Aut (show ComponentTransport G X from x₀) ≃* N, ∀ a, (e a : G) = a.asIso.hom.1) ∧
      ∃ _ : ((Subgroup.centralizer (H : Set G)).subgroupOf N).Normal,
        Nonempty (N ⧸ (Subgroup.centralizer (H : Set G)).subgroupOf N ≃*
          Aut (show ComponentQuotient G X from x₀)) := by
  intro x₀
  exact ⟨⟨Transport.autEquiv (G := G) (X := X) (⟨H, hH, x⟩ : OrbitOver G X), fun _ => rfl⟩,
    ComponentTransport.componentStabilizer (show ComponentTransport G X from x₀),
    ComponentTransport.mem_componentStabilizer_iff hH x,
    ⟨ComponentTransport.autEquiv (show ComponentTransport G X from x₀), fun _ => rfl⟩,
    ComponentQuotient.normal_centralizer (show ComponentTransport G X from x₀),
    ⟨ComponentQuotient.autEquiv (show ComponentTransport G X from x₀)⟩⟩

end TomDieck
