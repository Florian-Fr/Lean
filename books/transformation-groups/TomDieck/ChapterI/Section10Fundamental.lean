module

public import TopComb.TransformationGroups.FundamentalOrbitSequence
public import TopComb.TransformationGroups.FundamentalOrbitUnderlying

/-!
# Chapter I, Section 10. The equivariant fundamental categories

T. tom Dieck, *Transformation Groups*, (10.7)–(10.13), pp. 74–76. Equivariant
homotopies are paths in the compact-open space of equivariant maps. The two
automorphism sequences are compared using actual loops in Milnor's Borel
construction. The universal covering functor uses endpoint-relative path
classes with the quotient topology on based paths.
-/

@[expose] public section

open TopComb CategoryTheory Opposite TauCeti
open TopComb.FundamentalOrbit TopComb.OrbitLoops

universe u

namespace TomDieck

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X]

/-- **Definition I.(10.7)** (p. 74). Composition concatenates the first path
and the pullback of the second. Isomorphisms are detected on the orbit map. -/
theorem definition_I_10_7 {x y z : FundamentalOrbit G X} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g = mkHom ((data g).base.comp (data f).base)
      ((data f).path.trans ((data g).path.map (eqPre (data f).base)))) ∧
    (IsIso f ↔ IsIso (toOrbit.map f)) :=
  ⟨mkHom_comp f g, FundamentalOrbit.isIso_iff f⟩

variable (G X) in
/-- **Definition I.(10.7)** (p. 74). At a fixed orbit the fundamental groupoid
of the equivariant mapping space identifies with the arrows over the identity. -/
theorem definition_I_10_7_groupoid (K : OrbitCat G) :
    (ofGroupoid G X K).Faithful ∧
    ∀ (a b : FundamentalGroupoid (EquivariantMap G (G ⧸ K.sub) X))
      (f : (ofGroupoid G X K).obj a ⟶ (ofGroupoid G X K).obj b),
      (∃ p, (ofGroupoid G X K).map p = f) ↔ (data f).base = EquivariantMap.id G _ :=
  ⟨inferInstance, fun _ _ => ofGroupoid_range K⟩

variable (G X) in
/-- **Definition I.(10.7)** (p. 74). Projection to the component category
is full, surjective on objects, and reflects isomorphisms. -/
theorem definition_I_10_7_components [ContinuousSMul G X] :
    (toComponent (G := G) (X := X)).Full ∧
    Function.Surjective (component (G := G) (X := X)) ∧
    ∀ (x y : FundamentalOrbit G X) (f : x ⟶ y), IsIso f ↔ IsIso (toComponent.map f) :=
  ⟨inferInstance, component_surjective, fun _ _ => isIso_iff_component⟩

variable (G X) in
/-- **Definition I.(10.7)** (p. 74). The underlying fundamental groupoid
embeds faithfully over the free orbit. For the trivial group this is an equivalence. -/
theorem definition_I_10_7_underlying [T1Space G] [ContinuousSMul G X] :
    (ofSpace G X).Faithful ∧ (Subsingleton G → (ofSpace G X).IsEquivalence) :=
  ⟨inferInstance, fun _ => inferInstance⟩

variable (x : FundamentalOrbit G X)

section Automorphisms

variable [ContinuousSMul G X]

/-- **Display I.(10.8)** (pp. 74–75). The short exact sequence of fundamental
automorphisms, with loop kernel and quotient the component automorphisms. -/
theorem display_I_10_8 :
    Function.Injective x.loopHom ∧ Function.MulExact x.loopHom x.componentHom ∧
      Function.Surjective x.componentHom :=
  x.exact

/-- **Display I.(10.8)** (p. 75), topological refinement under the usual local
hypotheses for the path-class covering. -/
theorem display_I_10_8_topology [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] :
    IsTopologicalGroup (Aut x) ∧ IsTopologicalGroup x.ComponentAut ∧
    IsCoveringMap x.componentHom ∧ DiscreteTopology x.componentHom.ker :=
  ⟨inferInstance, inferInstance, x.componentHom_covering, x.kernel_discrete⟩

/-- **Display I.(10.10)** (p. 75). Passing to the discrete category kills
the loops traced by a moving orbit map. The last term is the group of path
components of the component automorphism group. -/
theorem display_I_10_10 :
    Function.MulExact x.evaluateHom x.discreteLoopHom ∧
    Function.MulExact x.discreteLoopHom x.discreteProject ∧
    Function.Surjective x.discreteProject :=
  x.discrete_exact

omit [ContinuousSMul G X] in
/-- **Display I.(10.11)** (p. 75). The projection in the Borel sequence is
a Hurewicz fibration, with the given mapping space as its fibre. -/
theorem display_I_10_11 :
    IsHurewiczFibration.{u} (bundle x.W x.Space) ∧
    Nonempty (x.Space ≃ₜ bundle x.W x.Space ⁻¹' {proj x.W (vertex x.W)}) :=
  ⟨bundle_fibration x.W x.Space, ⟨fibreHomeomorph x.W x.Space⟩⟩

/-- **Proposition I.(10.12)** (pp. 75–76). Closing a path with a path of
the contractible join identifies discrete automorphisms with Borel loops.
The two squares use the homomorphisms induced by fibre inclusion and projection. -/
theorem proposition_I_10_12 :
    ∃ (e : Aut x.point ≃* FundamentalGroup x.Borel x.borelPoint)
      (b : x.Components ≃* x.BaseLoops),
      (∀ p : x.Loops, FundamentalGroup.map (includeFibre x.W x.Space) x.point.map p =
        e (x.discreteLoopHom p)) ∧
      ∀ a : Aut x.point, FundamentalGroup.map (bundle x.W x.Space) x.borelPoint (e a) =
        b (x.discreteProject a) :=
  ⟨x.borelEquiv, x.baseEquiv, x.compare_inclusion, x.compare_projection⟩

end Automorphisms

/-- **Definition I.(10.13)** (p. 76). On the universal covering functor,
a morphism pulls back the endpoint and prepends its own path class. -/
theorem definition_I_10_13 {y : FundamentalOrbit G X} (f : x ⟶ y) (u : y.Cover) :
    (universalCover G X).map f.op u =
      (⟨u.proj.comp (data f).base,
        (data f).path.trans (u.path.map (eqPre (data f).base))⟩ : x.Cover) ∧
    (projection G X).app (op x) ((universalCover G X).map f.op u) =
      (spaces G X).map f.op ((projection G X).app (op y) u) :=
  ⟨coverMap_apply f u, rfl⟩

/-- **Definition I.(10.13)** (p. 76). The endpoint map covers the path
component through the given point, with simply connected total space. -/
theorem definition_I_10_13_covering [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] :
    IsCoveringMap ((projection G X).app (op x)) ∧ SimplyConnectedSpace x.Cover ∧
    Set.range ((projection G X).app (op x)) = pathComponent x.point.map :=
  ⟨x.projection_covering, x.cover_simply_connected, x.projection_range⟩

end TomDieck
