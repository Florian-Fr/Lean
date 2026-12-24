module

public import TopComb.BurnsideRing.FamilyHomology.MackeyTorsion
public import TopComb.BurnsideRing.FamilyHomology.SlabFactorization
public import TopComb.EquivariantHomotopy.StableTheories.MackeyStructure

/-!
# Torsion of stable equivariant homology theories over the Burnside ring

Let `h` be a stable equivariant homology theory for the finite group `G`. For a pointed `G`-space
`X` the groups `h_a(S⁺ ∧ X)`, `S` a finite `G`-set, form a Mackey functor
(`TopComb.StableHomologyTheory.mackeyFunctor`), in particular they are modules over the Burnside
ring `A(G)`. For a multiplicative subset `D` of `A(G)` we study the pointed `G`-spaces `X` for which
these groups are `D`-torsion, that is, for which `D⁻¹h_a(S⁺ ∧ X) = 0`
(`TopComb.StableHomologyTheory.IsBurnsideTorsion`).

* `mackeyMap`, `mackeyLine`: the induced maps and the suspension isomorphisms are morphisms of
  Mackey functors.
* `IsBurnsideTorsion.of_exact`, `IsBurnsideTorsion.cone`, `IsBurnsideTorsion.of_retract`: the
  property passes to extensions, mapping cones and retracts.

Disjoint unions and numerable `G`-spaces are treated in
`TopComb.BurnsideRing.FamilyHomology.TorsionDescent`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  (T : StableHomologyTheory.{u, u, u} C A)

section Mackey

variable (hC : IsTransferStable C) (a : A) {X Y : C.FullSubcategory}

/-- The morphism of Mackey functors induced by a morphism `X → Y`. -/
def mackeyMap (f : X ⟶ Y) : Hom (T.mackeyFunctor hC a X) (T.mackeyFunctor hC a Y) where
  app S := ((T.h a).map (hC.mapRightHom S.V f)).hom
  app_pull g x := (ConcreteCategory.congr_hom
    ((T.extension hC.suspension a).transfer_naturality hC (toHom g) f) x)
  app_push g x := (ConcreteCategory.congr_hom (map_comp_map_eq (T.h a) _ _ _ _
    (SetSmash.map_naturality (toHom g) f.hom)) x)

variable (X) in
/-- The suspension isomorphisms form a morphism of Mackey functors. -/
def mackeyLine (hX : C ((suspension (TrivialRep G 1)).obj X.obj)) :
    Hom (T.mackeyFunctor hC a X) (T.mackeyFunctor hC (a + T.ι 1) ⟨_, hX⟩) where
  app S := (T.σ a (hC.obj S.V X) (hC.line _ (hC.obj S.V X).property) ≫
    (T.h _).map (hC.lineExchange S.V X hX)).hom
  app_pull g x := (ConcreteCategory.congr_hom (T.σ_comp_transfer hC (toHom g) a X hX) x).symm
  app_push {S S'} g x := by
    have h1 := T.σ_naturality a (hC.mapHom (toHom g) X) (hC.line _ (hC.obj S.V X).property)
      (hC.line _ (hC.obj S'.V X).property)
    have h2 : (T.h a).map (hC.mapHom (toHom g) X) ≫ T.σ a (hC.obj S'.V X)
        (hC.line _ (hC.obj S'.V X).property) ≫ (T.h _).map (hC.lineExchange S'.V X hX) =
      (T.σ a (hC.obj S.V X) (hC.line _ (hC.obj S.V X).property) ≫
        (T.h _).map (hC.lineExchange S.V X hX)) ≫ (T.h _).map (hC.mapHom (toHom g) ⟨_, hX⟩) := by
      rw [reassoc_of% h1, Category.assoc]
      refine congrArg (_ ≫ ·) (map_comp_map_eq _ _ _ _ _ ?_)
      refine SetSuspension.hom_ext (TrivialRep G 1) fun v s x ↦ ?_
      exact (SetSmash.exchange_mk (TrivialRep G 1) S'.V X.obj v (toHom g s) x).trans
        (congrArg (PointedGSpace.map (SetSmash.map (toHom g)
          ((suspension (TrivialRep G 1)).obj X.obj))).1
          (SetSmash.exchange_mk (TrivialRep G 1) S.V X.obj v s x)).symm
    exact ConcreteCategory.congr_hom h2 x

theorem bijective_mackeyLine (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (S : Action FintypeCat.{u} G) : Function.Bijective ((T.mackeyLine hC a X hX).app S) := by
  have := (T.smashSet hC S.V).isIso_σ a X hX
  exact ConcreteCategory.bijective_of_isIso ((T.smashSet hC S.V).σ a X hX)

end Mackey

variable (hC : IsFamilyStable C) (D : Submonoid (BurnsideRing G))

/-- The groups `h_a(S⁺ ∧ X)` are `D`-torsion for all `a` and all finite `G`-sets `S`. -/
def IsBurnsideTorsion (X : C.FullSubcategory) : Prop :=
  ∀ (a : A) (S : Action FintypeCat.{u} G),
    (T.mackeyFunctor hC.isTransferStable a X).IsTorsionAt D S

variable {T D} {X Y Z : C.FullSubcategory}

/-- The middle term of an exact sequence. -/
theorem mem_torsionPart_of_exact {a : A} {S : Action FintypeCat.{u} G}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : Function.Exact ((T.mackeyMap hC.isTransferStable a f).app S)
      ((T.mackeyMap hC.isTransferStable a g).app S))
    (hX : (T.mackeyFunctor hC.isTransferStable a X).IsTorsionAt D S)
    {y : (T.mackeyFunctor hC.isTransferStable a Y).obj S}
    (hy : (T.mackeyMap hC.isTransferStable a g).app S y ∈
      (T.mackeyFunctor hC.isTransferStable a Z).torsionPart D S) :
    y ∈ (T.mackeyFunctor hC.isTransferStable a Y).torsionPart D S := by
  obtain ⟨d, hd, h⟩ := mem_torsionPart.1 hy
  refine mem_torsionPart_of_smul hd ?_
  obtain ⟨x, hx⟩ := (hfg (d • y)).1 ((((T.mackeyMap hC.isTransferStable a g).linear S).map_smul
    d y).trans h)
  exact hx ▸ Hom.map_mem_torsionPart _ (hX x)

/-- **Exactness of `h_a(S⁺ ∧ X) → h_a(S⁺ ∧ Y) → h_a(S⁺ ∧ C(f))`.** -/
theorem exact_mackeyMap_coneIncl (f : X ⟶ Y) (a : A) (S : Action FintypeCat.{u} G) :
    Function.Exact ((T.mackeyMap hC.isTransferStable a f).app S)
      ((T.mackeyMap hC.isTransferStable a (coneInclHom hC f)).app S) :=
  (T.smashSet hC.isTransferStable S.V).exact_map_coneIncl hC a f

/-- **Exactness of `h_a(S⁺ ∧ Y) → h_a(S⁺ ∧ C(f)) → h_a(S⁺ ∧ S¹ ∧ X)`.** -/
theorem exact_mackeyMap_coneToLine (f : X ⟶ Y) (a : A) (S : Action FintypeCat.{u} G) :
    Function.Exact ((T.mackeyMap hC.isTransferStable a (coneInclHom hC f)).app S)
      ((T.mackeyMap hC.isTransferStable a (coneToLineHom hC f)).app S) :=
  (T.smashSet hC.isTransferStable S.V).exact_coneIncl_collapse hC a f

theorem IsBurnsideTorsion.of_exact (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : ∀ a S, Function.Exact ((T.mackeyMap hC.isTransferStable a f).app S)
      ((T.mackeyMap hC.isTransferStable a g).app S))
    (hX : T.IsBurnsideTorsion hC D X) (hZ : T.IsBurnsideTorsion hC D Z) :
    T.IsBurnsideTorsion hC D Y := fun a S _ ↦
  mem_torsionPart_of_exact hC f g (hfg a S) (hX a S) (hZ a S _)

/-- Homotopic maps induce the same morphism of Mackey functors. -/
theorem mackeyMap_congr {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) (a : A)
    (S : Action FintypeCat.{u} G) (x : (T.mackeyFunctor hC.isTransferStable a X).obj S) :
    (T.mackeyMap hC.isTransferStable a f).app S x = (T.mackeyMap hC.isTransferStable a g).app S x :=
  map_apply_congr (T := T.smashSet hC.isTransferStable S.V) a h x

theorem mackeyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : A) (S : Action FintypeCat.{u} G)
    (x : (T.mackeyFunctor hC.isTransferStable a X).obj S) :
    (T.mackeyMap hC.isTransferStable a (f ≫ g)).app S x =
      (T.mackeyMap hC.isTransferStable a g).app S
        ((T.mackeyMap hC.isTransferStable a f).app S x) :=
  map_comp_apply (T := T.smashSet hC.isTransferStable S.V) a f g x

theorem mackeyMap_id (a : A) (S : Action FintypeCat.{u} G)
    (x : (T.mackeyFunctor hC.isTransferStable a X).obj S) :
    (T.mackeyMap hC.isTransferStable a (𝟙 X)).app S x = x :=
  map_id_apply (T := T.smashSet hC.isTransferStable S.V) a X x

theorem IsBurnsideTorsion.of_retract (h : T.IsBurnsideTorsion hC D Y) (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : Homotopic (i ≫ r).hom (𝟙 X.obj)) : T.IsBurnsideTorsion hC D X := fun a S x ↦ by
  have h1 := (mackeyMap_comp (T := T) hC i r a S x).symm.trans
    ((mackeyMap_congr (g := 𝟙 X) hC hir a S x).trans (mackeyMap_id hC a S x))
  exact h1 ▸ Hom.map_mem_torsionPart _ (h a S _)

theorem IsBurnsideTorsion.line (h : T.IsBurnsideTorsion hC D X) :
    T.IsBurnsideTorsion hC D (hC.lineObj X) := fun b S y ↦ by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + T.ι 1 := ⟨b - T.ι 1, (sub_add_cancel _ _).symm⟩
  obtain ⟨x, rfl⟩ := (T.bijective_mackeyLine hC.isTransferStable a (hC.lineObj X).property S).2 y
  exact Hom.map_mem_torsionPart _ (h a S x)

/-- The property passes to mapping cones. -/
theorem IsBurnsideTorsion.cone (f : X ⟶ Y) (hX : T.IsBurnsideTorsion hC D X)
    (hY : T.IsBurnsideTorsion hC D Y) : T.IsBurnsideTorsion hC D (hC.coneObj f) :=
  .of_exact hC (coneInclHom hC f) (coneToLineHom hC f)
    (fun a S ↦ exact_mackeyMap_coneToLine hC f a S) hY (hX.line hC)

end StableHomologyTheory

end TopComb
